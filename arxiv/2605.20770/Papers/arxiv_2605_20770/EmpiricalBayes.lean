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

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2605_20770.KrylovSpectral
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.MetricEquivalence

/-!
# Empirical Bayes Marginal Likelihood, Q-GKB SVD Reduction, and Hybrid Posterior Equivalence

This module formalizes Section 4.1 of `arXiv:2605.20770v1`:
1. The exact Gaussian marginalization integral over `x ∈ ℝ^n` relating the parameter-space
   MAP objective `paramObjective` and the Gaussian prior-likelihood product to the marginal
   Gaussian density `N(0, Γ + λ⁻¹ M)`.
2. The exact negative log-marginal likelihood `L(λ)` (`negLogMarginalLik`), the Q-GKB
   data-space Gram compression `M_k = M V_k V_kᵀ M = U_{k+1} B_k B_kᵀ U_{k+1}ᵀ`
   (`qgkbDataGramApprox`) realized as `𝒯 ∘ Π_k`, and the approximate negative log-marginal
   likelihood `L^{(k)}(λ)` (`approxNegLogMarginalLik`).
3. The SVD reduction of `L^{(k)}(λ)` (Proposition 4.1, `approxNegLogMarginalLik_eq_compactSVD`),
   proved unconditionally for all `k ≤ k_b` (including `k = 0` and `k = k_b` when `β_{k_b} = 0`)
   via `U_{k+1}ᵀ Γ⁻¹ U_{k+1} B_k = B_k`, Weinstein--Aronszajn, and Woodbury.
4. The projected Tikhonov least-squares problem (`projLeastSquaresObj`), its unique minimizer
   `ξ_λ^{(k)}` (`hybridCoeff`), the iteratively regularized solution `x_λ^{(k)}`
   (`hybridPosteriorMean`), the Woodbury representation of `Ĉ_λ^{(k)}`
   (`approxPosteriorCov_eq_woodbury`), the equivalence `x̂_λ^{(k)} = x_λ^{(k)}` for `1 ≤ k ≤ k_b`
   (Proposition 4.2, `approxPosteriorMean_eq_hybridPosteriorMean`), and sharpness at `k = 0`
   (`exists_approxPosteriorMean_zero_ne_hybridPosteriorMean_zero`; see
   `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2605_20770.paramObjective_eq_posteriorMean_add`,
  `Papers.arxiv_2605_20770.integral_exp_neg_half_paramObjective`,
  `Papers.arxiv_2605_20770.integral_multivariateGaussianPDFReal_likelihood_mul_prior`: exact
  marginalization of the parameter-space Gaussian posterior density.
* `Papers.arxiv_2605_20770.negLogMarginalLik`, `Papers.arxiv_2605_20770.qgkbDataGramApprox`,
  `Papers.arxiv_2605_20770.qgkbDataGramApprox_zero`,
  `Papers.arxiv_2605_20770.posSemidef_qgkbDataGramApprox`,
  `Papers.arxiv_2605_20770.qgkbDataGramApprox_eq`,
  `Papers.arxiv_2605_20770.dataForward_orthoProj_eq_qgkbDataGramApprox`,
  `Papers.arxiv_2605_20770.approxNegLogMarginalLik`,
  `Papers.arxiv_2605_20770.approxNegLogMarginalLik_zero`,
  `Papers.arxiv_2605_20770.posDef_noise_add_inv_smul_qgkbDataGramApprox`: negative log-marginal
  likelihood and Q-GKB data-space compression `M_k`.
* `Papers.arxiv_2605_20770.exists_compactSVD_qgkbBidiag`,
  `Papers.arxiv_2605_20770.pos_singularValues_of_isCompactSVD_qgkbBidiag`,
  `Papers.arxiv_2605_20770.approxNegLogMarginalLik_eq_compactSVD`: `O(k^3)` SVD formula for
  `L^{(k)}(λ)`.
* `Papers.arxiv_2605_20770.projLeastSquaresObj`,
  `Papers.arxiv_2605_20770.quotientObjective_mkQuot_qgkbMatV`,
  `Papers.arxiv_2605_20770.hybridCoeff`,
  `Papers.arxiv_2605_20770.isMinOn_projLeastSquaresObj_iff`,
  `Papers.arxiv_2605_20770.hybridPosteriorMean`,
  `Papers.arxiv_2605_20770.approxPosteriorCov_eq_woodbury`,
  `Papers.arxiv_2605_20770.approxPosteriorMean_eq_hybridPosteriorMean`,
  `Papers.arxiv_2605_20770.approxPosteriorMean_zero_eq`,
  `Papers.arxiv_2605_20770.hybridPosteriorMean_zero_eq_zero`,
  `Papers.arxiv_2605_20770.approxPosteriorMean_zero_ne_hybridPosteriorMean_zero`,
  `Papers.arxiv_2605_20770.exists_approxPosteriorMean_zero_ne_hybridPosteriorMean_zero`: projected
  least-squares equivalence, Woodbury covariance representation, and `k = 0` sharpness.

## Source correspondence

Corresponds to `arXiv:2605.20770v1`, Section 4.1:
* Marginalization & negative log-marginal likelihood:
  `Papers.arxiv_2605_20770.paramObjective_eq_posteriorMean_add`,
  `Papers.arxiv_2605_20770.integral_exp_neg_half_paramObjective`,
  `Papers.arxiv_2605_20770.integral_multivariateGaussianPDFReal_likelihood_mul_prior`,
  `Papers.arxiv_2605_20770.negLogMarginalLik`, `Papers.arxiv_2605_20770.qgkbDataGramApprox`,
  `Papers.arxiv_2605_20770.dataForward_orthoProj_eq_qgkbDataGramApprox`,
  `Papers.arxiv_2605_20770.approxNegLogMarginalLik`.
* Proposition 4.1:
  `Papers.arxiv_2605_20770.exists_compactSVD_qgkbBidiag`,
  `Papers.arxiv_2605_20770.pos_singularValues_of_isCompactSVD_qgkbBidiag`,
  `Papers.arxiv_2605_20770.approxNegLogMarginalLik_eq_compactSVD`.
* Projected least squares and hybrid solution:
  `Papers.arxiv_2605_20770.projLeastSquaresObj`,
  `Papers.arxiv_2605_20770.quotientObjective_mkQuot_qgkbMatV`,
  `Papers.arxiv_2605_20770.hybridCoeff`,
  `Papers.arxiv_2605_20770.isMinOn_projLeastSquaresObj_iff`,
  `Papers.arxiv_2605_20770.hybridPosteriorMean`.
* Proposition 4.2 and Algorithm 2:
  `Papers.arxiv_2605_20770.approxPosteriorCov_eq_woodbury`,
  `Papers.arxiv_2605_20770.approxPosteriorMean_eq_hybridPosteriorMean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_20770

section ExactMarginalIntegral

variable {m n : ℕ}

private lemma inv_smul_eq_smul_inv_mat {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin p) (Fin p) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  · have hca : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
      intro ⟨_, hdet⟩
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hca,
      Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

private lemma paramObjective_at_posteriorMean (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    paramObjective G S Γ l y (posteriorMean G S Γ l y) =
      ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ := by
  set z0 := dataVar G S Γ l y
  set M := dataGram G S
  have hM : M.PosSemidef := posSemidef_dataGram G hS.posSemidef
  have hA : (M + l • Γ).PosDef := posDef_dataGram_add_smul G hS.posSemidef hΓ hl
  have hAdet : IsUnit (M + l • Γ).det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hid : (M + l • Γ).toEuclideanLin z0 = y := by
    dsimp only [z0]
    rw [dataVar_def, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hAdet]
    simp [Matrix.toEuclideanLin]
  have hres : G.toEuclideanLin (posteriorMean G S Γ l y) - y =
      -(l • Γ.toEuclideanLin z0) := by
    rw [posteriorMean_eq_dataVar G hS hΓ hl y, ← Matrix.mul_toEuclideanLin_apply]
    have hMmul : G * (S * Gᵀ) = M := by
      rw [← Matrix.mul_assoc, ← dataGram_def]
    rw [hMmul]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hid
    conv_lhs => rhs; rw [← hid]
    abel
  have hterm1 :
      Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin (posteriorMean G S Γ l y) - y) ^ 2 =
        l ^ 2 * ⟪z0, Γ.toEuclideanLin z0⟫_ℝ := by
    rw [hres, Matrix.weightedNorm_neg, Matrix.weightedNorm_smul, abs_of_pos hl, mul_pow,
      Matrix.weightedNorm_sq_of_posSemidef hΓ.inv.posSemidef,
      Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hΓeq : Γᴴ * Γ⁻¹ * Γ = Γ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.isHermitian_iff_isSymm.mp hΓ.isHermitian).eq, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Γ hΓdet, Matrix.mul_one]
    rw [hΓeq]
  have hterm2 :
      l * Matrix.weightedNorm S⁻¹ (posteriorMean G S Γ l y) ^ 2 =
        l * ⟪z0, M.toEuclideanLin z0⟫_ℝ := by
    rw [posteriorMean_eq_dataVar G hS hΓ hl y,
      Matrix.weightedNorm_sq_of_posSemidef hS.inv.posSemidef,
      Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hMeq : (S * Gᵀ)ᴴ * S⁻¹ * (S * Gᵀ) = M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul,
        ← Matrix.mul_assoc, ← dataGram_def]
    rw [hMeq]
  have hscale : Γ + l⁻¹ • M = l⁻¹ • (M + l • Γ) := by
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_comm]
  have hinv_scale : (Γ + l⁻¹ • M)⁻¹ = l • (M + l • Γ)⁻¹ := by
    rw [hscale, inv_smul_eq_smul_inv_mat (inv_ne_zero hl.ne'), inv_inv]
  have hquad :
      l ^ 2 * ⟪z0, Γ.toEuclideanLin z0⟫_ℝ + l * ⟪z0, M.toEuclideanLin z0⟫_ℝ =
        l * ⟪z0, (M + l • Γ).toEuclideanLin z0⟫_ℝ := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right]
    ring
  rw [paramObjective_def, hterm1, hterm2, hquad, hid, hinv_scale, map_smul, LinearMap.smul_apply,
    inner_smul_right, real_inner_comm y z0]
  dsimp only [z0]
  rw [dataVar_def]

/-- **Completing the square for the parameter-space MAP objective**: for `S ≻ 0`, `Γ ≻ 0`, and
`l > 0`, `paramObjective G S Γ l y x` splits into the quadratic form around `posteriorMean`
with precision `(posteriorCov G S Γ l)⁻¹` plus the marginal quadratic term in `y`. -/
theorem paramObjective_eq_posteriorMean_add (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    paramObjective G S Γ l y x =
      Matrix.weightedNorm (posteriorCov G S Γ l)⁻¹ (x - posteriorMean G S Γ l y) ^ 2 +
        ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ := by
  have hdiff := paramObjective_sub_posteriorMean G hS hΓ hl y x
  have hP := posDef_posteriorPrecision G hS hΓ hl
  have hPdet : IsUnit (hessianMatrix G Γ + l • S⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hCinv : (posteriorCov G S Γ l)⁻¹ = hessianMatrix G Γ + l • S⁻¹ := by
    rw [posteriorCov_def, Matrix.nonsing_inv_nonsing_inv _ hPdet]
  set v := x - posteriorMean G S Γ l y
  have hnorm :
      Matrix.weightedNorm (posteriorCov G S Γ l)⁻¹ v ^ 2 =
        Matrix.weightedNorm Γ⁻¹ (G.toEuclideanLin v) ^ 2 +
          l * Matrix.weightedNorm S⁻¹ v ^ 2 := by
    rw [hCinv, Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, inner_add_right, inner_smul_right,
      hessianMatrix_def, Matrix.weightedNorm_sq_of_posSemidef hΓ.inv.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hS.inv.posSemidef,
      Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [paramObjective_at_posteriorMean G hS hΓ hl y, ← hnorm] at hdiff
  linarith

private lemma integral_multivariateGaussianPDFReal_eq_one {d : ℕ}
    (m0 : EuclideanSpace ℝ (Fin d)) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d), TauCeti.Probability.multivariateGaussianPDFReal m0 C x = 1 := by
  have hmeas : AEMeasurable (TauCeti.Probability.multivariateGaussianPDFReal m0 C) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m0 C).aemeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.multivariateGaussianPDFReal m0 C :=
    ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m0 C)
  have h1 :
      ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(multivariateGaussian m0 C) = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hC m0] at h1
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at h1
  rw [TauCeti.Probability.integral_withDensity_ofReal hmeas hnn] at h1
  simpa only [smul_eq_mul, mul_one] using h1

private lemma det_posteriorCov (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (posteriorCov G S Γ l).det =
      (l ^ n)⁻¹ * S.det * Γ.det * (Γ + l⁻¹ • dataGram G S).det⁻¹ := by
  have hP := hS.inv.smul hl
  have hPinv : (l • S⁻¹)⁻¹ = l⁻¹ • S := by
    rw [inv_smul_eq_smul_inv_mat hl.ne',
      Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  have hΓinv : (Γ⁻¹)⁻¹ = Γ :=
    Matrix.nonsing_inv_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit)
  have hdet_prec :
      (hessianMatrix G Γ + l • S⁻¹).det =
        l ^ n * S.det⁻¹ * Γ.det⁻¹ * (Γ + l⁻¹ • dataGram G S).det := by
    rw [hessianMatrix_def, add_comm,
      Matrix.det_add_mul_mul_eq_mul_det Gᵀ G hP.isUnit hΓ.inv.isUnit,
      Matrix.det_smul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Fintype.card_fin, hPinv, hΓinv, dataGram_def, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  rw [posteriorCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet_prec]
  simp only [mul_inv_rev, inv_inv]
  ring

private lemma rpow_half_det_posteriorCov (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) :
    (posteriorCov G S Γ l).det ^ ((1 : ℝ) / 2) =
      (l ^ ((n : ℝ) / 2))⁻¹ * Real.sqrt S.det * Real.sqrt Γ.det *
        (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) := by
  have hM := posDef_noise_add_inv_smul_dataGram G hS.posSemidef hΓ hl
  have hl_pos : 0 < l ^ n := pow_pos hl n
  have hS_pos : 0 < S.det := hS.det_pos
  have hΓ_pos : 0 < Γ.det := hΓ.det_pos
  have hM_pos : 0 < (Γ + l⁻¹ • dataGram G S).det := hM.det_pos
  have hr1 : ((l ^ n)⁻¹) ^ ((1 : ℝ) / 2) = (l ^ ((n : ℝ) / 2))⁻¹ := by
    rw [Real.inv_rpow hl_pos.le, ← Real.rpow_natCast l n, ← Real.rpow_mul hl.le]
    congr 1; congr 1; ring
  have hr2 : (Γ + l⁻¹ • dataGram G S).det⁻¹ ^ ((1 : ℝ) / 2) =
      (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) := by
    rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    congr 1; ring
  rw [det_posteriorCov G hS hΓ hl,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    hr1, hr2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- **Exact Gaussian marginal integral** of `exp (-2⁻¹ * paramObjective)`: integrating out `x`
produces `(2 * π)^(n / 2) * det(Γ + λ⁻¹ M)^(-1 / 2) * exp (-2⁻¹ * yᵀ (Γ + λ⁻¹ M)⁻¹ y)`. -/
theorem integral_exp_neg_half_paramObjective (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) :
    (l ^ ((n : ℝ) / 2) / (Real.sqrt Γ.det * Real.sqrt S.det)) *
        ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-2⁻¹ * paramObjective G S Γ l y x) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-2⁻¹ * ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ) := by
  set C := posteriorCov G S Γ l
  set xm := posteriorMean G S Γ l y
  set Q := ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ
  have hC : C.PosDef := posDef_posteriorCov G hS hΓ hl
  have hpdf :
      ∫ x : EuclideanSpace ℝ (Fin n), TauCeti.Probability.multivariateGaussianPDFReal xm C x = 1 :=
    integral_multivariateGaussianPDFReal_eq_one xm hC
  have hexp_norm :
      ∫ x : EuclideanSpace ℝ (Fin n),
          Real.exp (-2⁻¹ * Matrix.weightedNorm C⁻¹ (x - xm) ^ 2) =
        (2 * Real.pi) ^ ((n : ℝ) / 2) * C.det ^ ((1 : ℝ) / 2) := by
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin n) ↦
            TauCeti.Probability.multivariateGaussianPDFReal xm C x) =
          fun x ↦
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)) *
              Real.exp (-2⁻¹ * Matrix.weightedNorm C⁻¹ (x - xm) ^ 2) := by
      ext x
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
        Matrix.weightedNorm_sq_of_posSemidef hC.inv.posSemidef]
      dsimp only
      rw [show (-⟪x - xm, C⁻¹.toEuclideanLin (x - xm)⟫_ℝ / 2) =
          -2⁻¹ * ⟪x - xm, C⁻¹.toEuclideanLin (x - xm)⟫_ℝ by ring,
        show (-(n : ℝ) / 2) = -(n : ℝ) / 2 by rfl]
    rw [hfun, integral_const_mul] at hpdf
    have h2pi_ne : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hCdet_ne : C.det ^ (-(1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hC.det_pos _).ne'
    have hinv_2pi : ((2 * Real.pi) ^ (-(n : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_neg (by positivity)]
      congr 1; ring
    have hinv_Cdet : (C.det ^ (-(1 : ℝ) / 2))⁻¹ = C.det ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_neg hC.det_pos.le]
      congr 1; ring
    have hmul := congrArg (((2 * Real.pi) ^ (-(n : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2))⁻¹ * ·) hpdf
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero h2pi_ne hCdet_ne), one_mul, mul_one,
      mul_inv_rev, mul_comm (C.det ^ (-(1 : ℝ) / 2))⁻¹, hinv_2pi, hinv_Cdet] at hmul
    exact hmul
  have hsplit :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-2⁻¹ * paramObjective G S Γ l y x)) =
        fun x ↦ Real.exp (-2⁻¹ * Matrix.weightedNorm C⁻¹ (x - xm) ^ 2) *
          Real.exp (-2⁻¹ * Q) := by
    ext x
    rw [paramObjective_eq_posteriorMean_add G hS hΓ hl y x, mul_add, Real.exp_add]
  rw [hsplit, integral_mul_const, hexp_norm, rpow_half_det_posteriorCov G hS hΓ hl]
  have hl_ne : l ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
  have hS_ne : Real.sqrt S.det ≠ 0 := (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hΓ_ne : Real.sqrt Γ.det ≠ 0 := (Real.sqrt_pos.mpr hΓ.det_pos).ne'
  field_simp [hl_ne, hS_ne, hΓ_ne]

/-- **Gaussian Bayes' rule marginal likelihood identity**: integrating out `x ∈ ℝ^n` from the
product of the Gaussian likelihood density `N(Gx, Γ)` at `y` and the Gaussian prior density
`N(0, λ⁻¹ S)` at `x` yields the exact marginal Gaussian density `N(0, Γ + λ⁻¹ M)` at `y`. -/
theorem integral_multivariateGaussianPDFReal_likelihood_mul_prior
    (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal (G.toEuclideanLin x) Γ y *
          TauCeti.Probability.multivariateGaussianPDFReal 0 (l⁻¹ • S) x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (Γ + l⁻¹ • dataGram G S) y := by
  have hdet_S : (l⁻¹ • S).det ^ (-(1 : ℝ) / 2) =
      l ^ ((n : ℝ) / 2) * (Real.sqrt S.det)⁻¹ := by
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hl.le) n) hS.det_pos.le,
      ← Real.rpow_natCast l⁻¹ n, ← Real.rpow_mul (inv_nonneg.mpr hl.le),
      Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hS.det_pos.le]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hdet_Γ : Γ.det ^ (-(1 : ℝ) / 2) = (Real.sqrt Γ.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hΓ.det_pos.le]
    congr 1; ring
  have hinv_S : (l⁻¹ • S)⁻¹ = l • S⁻¹ := by
    rw [inv_smul_eq_smul_inv_mat (inv_ne_zero hl.ne'), inv_inv]
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          TauCeti.Probability.multivariateGaussianPDFReal (G.toEuclideanLin x) Γ y *
            TauCeti.Probability.multivariateGaussianPDFReal 0 (l⁻¹ • S) x) =
        fun x ↦
          ((2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
              (l ^ ((n : ℝ) / 2) / (Real.sqrt Γ.det * Real.sqrt S.det))) *
            Real.exp (-2⁻¹ * paramObjective G S Γ l y x) := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Fintype.card_fin, Fintype.card_fin,
      hdet_S, hdet_Γ, hinv_S, sub_zero, map_smul, LinearMap.smul_apply, inner_smul_right,
      ← Matrix.weightedNorm_sq_of_posSemidef hS.inv.posSemidef,
      ← neg_sub (G.toEuclideanLin x) y, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      ← Matrix.weightedNorm_sq_of_posSemidef hΓ.inv.posSemidef, paramObjective_def, mul_add,
      Real.exp_add]
    ring_nf
  rw [hfun, integral_const_mul, mul_assoc, integral_exp_neg_half_paramObjective G hS hΓ hl y]
  have h2pi : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    have h0 : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, sub_zero]
  calc
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ))
        = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2)) *
            (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-2⁻¹ * ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ) := by ring
    _ = (2 * Real.pi) ^ (-(m : ℝ) / 2) * (Γ + l⁻¹ • dataGram G S).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ / 2) := by
        rw [h2pi, mul_one, show (-2⁻¹ * ⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ) =
          -⟪y, (Γ + l⁻¹ • dataGram G S)⁻¹.toEuclideanLin y⟫_ℝ / 2 by ring]

end ExactMarginalIntegral

section DataSpaceCompression

variable {m n : ℕ}

/-- Exact negative log-marginal likelihood
`L(λ) = log det(Γ + λ⁻¹ M) + yᵀ (Γ + λ⁻¹ M)⁻¹ y`. -/
noncomputable def negLogMarginalLik (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (l : ℝ) : ℝ :=
  Real.log (Γ + l⁻¹ • dataGram G S).det + y ⬝ᵥ (Γ + l⁻¹ • dataGram G S)⁻¹ *ᵥ y

/-- Definitional equation for `Papers.arxiv_2605_20770.negLogMarginalLik`. -/
theorem negLogMarginalLik_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (l : ℝ) :
    negLogMarginalLik G S Γ y l =
      Real.log (Γ + l⁻¹ • dataGram G S).det + y ⬝ᵥ (Γ + l⁻¹ • dataGram G S)⁻¹ *ᵥ y := rfl

/-- Q-GKB rank-at-most-`k` data-space Gram approximation `M_k = M * V_k * V_kᵀ * M`. -/
noncomputable def qgkbDataGramApprox (M Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  M * qgkbMatV M Γ y k * (qgkbMatV M Γ y k)ᵀ * M

/-- Definitional equation for `Papers.arxiv_2605_20770.qgkbDataGramApprox`. -/
theorem qgkbDataGramApprox_def (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    qgkbDataGramApprox M Γ y k = M * qgkbMatV M Γ y k * (qgkbMatV M Γ y k)ᵀ * M := rfl

/-- At `k = 0`, `qgkbDataGramApprox M Γ y 0 = 0`. -/
@[simp]
theorem qgkbDataGramApprox_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    qgkbDataGramApprox M Γ y 0 = 0 := by
  ext i j
  simp [qgkbDataGramApprox_def, Matrix.mul_apply]

/-- For symmetric `M`, `M_k = M V_k V_kᵀ M` is positive semidefinite for every `k : ℕ`. -/
theorem posSemidef_qgkbDataGramApprox {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    (qgkbDataGramApprox M Γ y k).PosSemidef := by
  have hMsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  rw [qgkbDataGramApprox_def]
  have hfac :
      M * qgkbMatV M Γ y k * (qgkbMatV M Γ y k)ᵀ * M =
        (M * qgkbMatV M Γ y k) * (M * qgkbMatV M Γ y k)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hMsym,
      Matrix.mul_assoc]
  rw [hfac]
  simpa only [Matrix.mul_one] using
    (Matrix.PosSemidef.one (n := Fin k) (R := ℝ)).mul_mul_conjTranspose_same
      (M * qgkbMatV M Γ y k)

/-- Bidiagonal-basis factorization `M_k = U_{k+1} B_k B_kᵀ U_{k+1}ᵀ` for symmetric `M` and
positive-definite `Γ`. -/
theorem qgkbDataGramApprox_eq {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : Fin m → ℝ) (k : ℕ) :
    qgkbDataGramApprox M Γ y k =
      qgkbMatU M Γ y k * qgkbBidiag M Γ y k * (qgkbBidiag M Γ y k)ᵀ * (qgkbMatU M Γ y k)ᵀ := by
  have hMsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  have hMV := mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y k
  have hVM : (qgkbMatV M Γ y k)ᵀ * M = (qgkbBidiag M Γ y k)ᵀ * (qgkbMatU M Γ y k)ᵀ := by
    have ht := congrArg Matrix.transpose hMV
    rwa [Matrix.transpose_mul, hMsym, Matrix.transpose_mul] at ht
  calc
    qgkbDataGramApprox M Γ y k
        = (M * qgkbMatV M Γ y k) * ((qgkbMatV M Γ y k)ᵀ * M) := by
            rw [qgkbDataGramApprox_def, Matrix.mul_assoc]
    _ = (qgkbMatU M Γ y k * qgkbBidiag M Γ y k) *
          ((qgkbBidiag M Γ y k)ᵀ * (qgkbMatU M Γ y k)ᵀ) := by
          rw [hMV, hVM]
    _ = qgkbMatU M Γ y k * qgkbBidiag M Γ y k * (qgkbBidiag M Γ y k)ᵀ * (qgkbMatU M Γ y k)ᵀ := by
          simp only [Matrix.mul_assoc]

/-- Compression identity `𝒯(Π_k [z]) = M_k z` for `k ≤ k_b`: applying `dataForward` to the
`M`-orthogonal projection of `[z]` onto `𝒮_k` produces `M_k z`. -/
theorem dataForward_orthoProj_eq_qgkbDataGramApprox (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) (z : EuclideanSpace ℝ (Fin m)) :
    (dataForward G hS hΓ
        ((dataKrylovSubspace G hS Γ y.ofLp k).starProjection
          (DataQuotientSpace.mkQuot G S hS z))).toEuclidean =
      (qgkbDataGramApprox (dataGram G S) Γ y.ofLp k).toEuclideanLin z := by
  let M := dataGram G S
  let vQuot : Fin k → DataQuotientSpace G S hS := fun j ↦
    DataQuotientSpace.mkQuot G S hS (WithLp.toLp 2 (qgkbV M Γ y.ofLp j.1))
  let p : DataQuotientSpace G S hS :=
    ∑ j : Fin k, ⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ • vQuot j
  have hp_mem : p ∈ dataKrylovSubspace G hS Γ y.ofLp k := by
    rw [dataKrylovSubspace_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : Orthonormal ℝ vQuot := orthonormal_mkQuot_qgkbV G hS hΓ y.ofLp hk
  have hp_orth : ∀ w ∈ dataKrylovSubspace G hS Γ y.ofLp k,
      ⟪DataQuotientSpace.mkQuot G S hS z - p, w⟫_ℝ = 0 := by
    intro w hw
    rw [dataKrylovSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      dsimp only [p]
      rw [inner_sub_left, sum_inner]
      have hterm : ∀ j : Fin k,
          ⟪⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ • vQuot j, vQuot i⟫_ℝ =
            if j = i then ⟪vQuot i, DataQuotientSpace.mkQuot G S hS z⟫_ℝ else 0 := by
        intro j
        rw [inner_smul_left, starRingEnd_apply, star_trivial, (orthonormal_iff_ite.mp horth) j i]
        split_ifs with hji
        · subst hji; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [real_inner_comm, sub_self]
    | zero => rw [inner_zero_right]
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  have hproj :
      (dataKrylovSubspace G hS Γ y.ofLp k).starProjection (DataQuotientSpace.mkQuot G S hS z) =
        p :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth
  rw [hproj]
  change (dataForward G hS hΓ
      (∑ j : Fin k, ⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ • vQuot j)).toEuclidean = _
  rw [map_sum]
  have hsum_euc :
      (∑ j : Fin k, dataForward G hS hΓ
          (⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ • vQuot j)).toEuclidean =
        ∑ j : Fin k, ⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ •
          (M.toEuclideanLin (WithLp.toLp 2 (qgkbV M Γ y.ofLp j.1))) := by
    have hfold : ∀ (s : Finset (Fin k))
        (f : Fin k → WeightedSpace Γ⁻¹ hΓ.inv),
        (∑ j ∈ s, f j).toEuclidean = ∑ j ∈ s, (f j).toEuclidean := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, WeightedSpace.toEuclidean_add, ih]
    rw [hfold]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, WeightedSpace.toEuclidean_smul, dataForward_mkQuot]
  rw [hsum_euc]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sum]
  ext r
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hinner_val : ∀ j : Fin k,
      ⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ =
        qgkbV M Γ y.ofLp j.1 ⬝ᵥ M *ᵥ z.ofLp := by
    intro j
    rw [DataQuotientSpace.inner_mkQuot]
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM M (WithLp.toLp 2 (qgkbV M Γ y.ofLp j.1)) z
  have hLHS :
      ∑ j : Fin k, ⟪vQuot j, DataQuotientSpace.mkQuot G S hS z⟫_ℝ *
          (M.toEuclideanLin (WithLp.toLp 2 (qgkbV M Γ y.ofLp j.1))) r =
        ∑ j : Fin k, (qgkbV M Γ y.ofLp j.1 ⬝ᵥ M *ᵥ z.ofLp) * (M *ᵥ qgkbV M Γ y.ofLp j.1) r := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner_val j]
    rfl
  rw [hLHS]
  have hR_assoc : qgkbDataGramApprox M Γ y.ofLp k =
      (M * qgkbMatV M Γ y.ofLp k) * ((qgkbMatV M Γ y.ofLp k)ᵀ * M) := by
    rw [qgkbDataGramApprox_def, Matrix.mul_assoc]
  rw [hR_assoc]
  change _ = ((M * qgkbMatV M Γ y.ofLp k * ((qgkbMatV M Γ y.ofLp k)ᵀ * M)) *ᵥ z.ofLp) r
  rw [← Matrix.mulVec_mulVec _ (M * qgkbMatV M Γ y.ofLp k),
    ← Matrix.mulVec_mulVec _ (qgkbMatV M Γ y.ofLp k)ᵀ M]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, qgkbMatV_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Q-GKB approximate negative log-marginal likelihood
`L^{(k)}(λ) = log det(Γ + λ⁻¹ M_k) + yᵀ (Γ + λ⁻¹ M_k)⁻¹ y`. -/
noncomputable def approxNegLogMarginalLik (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) (l : ℝ) : ℝ :=
  Real.log (Γ + l⁻¹ • qgkbDataGramApprox (dataGram G S) Γ y k).det +
    y ⬝ᵥ (Γ + l⁻¹ • qgkbDataGramApprox (dataGram G S) Γ y k)⁻¹ *ᵥ y

/-- Definitional equation for `Papers.arxiv_2605_20770.approxNegLogMarginalLik`. -/
theorem approxNegLogMarginalLik_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) (l : ℝ) :
    approxNegLogMarginalLik G S Γ y k l =
      Real.log (Γ + l⁻¹ • qgkbDataGramApprox (dataGram G S) Γ y k).det +
        y ⬝ᵥ (Γ + l⁻¹ • qgkbDataGramApprox (dataGram G S) Γ y k)⁻¹ *ᵥ y := rfl

/-- At `k = 0`, `approxNegLogMarginalLik` equals `log det(Γ) + yᵀ Γ⁻¹ y`. -/
@[simp]
theorem approxNegLogMarginalLik_zero (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (l : ℝ) :
    approxNegLogMarginalLik G S Γ y 0 l = Real.log Γ.det + y ⬝ᵥ Γ⁻¹ *ᵥ y := by
  rw [approxNegLogMarginalLik_def, qgkbDataGramApprox_zero, smul_zero, add_zero]

/-- For `S ≽ 0`, `Γ ≻ 0`, and `l > 0`, the approximate marginal covariance `Γ + λ⁻¹ M_k` is
positive definite for every `k : ℕ`. -/
theorem posDef_noise_add_inv_smul_qgkbDataGramApprox (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) (k : ℕ) :
    (Γ + l⁻¹ • qgkbDataGramApprox (dataGram G S) Γ y k).PosDef :=
  hΓ.add_posSemidef
    ((posSemidef_qgkbDataGramApprox (posSemidef_dataGram G hS).isHermitian Γ y k).smul
      (inv_nonneg.mpr hl.le))

end DataSpaceCompression

section SVDReduction

variable {m n : ℕ}

/-- Every Q-GKB bidiagonal matrix `B_k ∈ ℝ^{(k+1) × k}` admits a compact SVD
`D : Matrix.CompactSVD (k + 1) k k`. -/
theorem exists_compactSVD_qgkbBidiag (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (k : ℕ) :
    ∃ D : Matrix.CompactSVD (k + 1) k k, D.IsCompactSVD (qgkbBidiag M Γ y k) := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD (qgkbBidiag M Γ y k)
  exact ⟨D.castRank (Nat.min_eq_right (Nat.le_succ k)), hD.1.castRank _⟩

/-- Every singular value of a compact SVD `D : Matrix.CompactSVD (k + 1) k k` of `B_k` is
strictly positive for `k ≤ k_b`. -/
theorem pos_singularValues_of_isCompactSVD_qgkbBidiag {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) {D : Matrix.CompactSVD (k + 1) k k}
    (hD : D.IsCompactSVD (qgkbBidiag M Γ y k)) (i : Fin k) : 0 < D.s i := by
  have hT : ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k).PosDef :=
    posDef_transpose_mul_self_qgkbBidiag hM hΓ y hk
  let vi : Fin k → ℝ := fun j ↦ D.V j i
  have hvi_ne : vi ≠ 0 := fun h0 ↦ by
    have hdot := hD.dotProduct_col_V i i
    rw [ite_eq_left rfl] at hdot
    have hzero : dotProduct vi vi = 0 := by rw [h0, zero_dotProduct]
    linarith
  have hpos : 0 < vi ⬝ᵥ ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k) *ᵥ vi := by
    simpa only [star_trivial] using hT.dotProduct_mulVec_pos hvi_ne
  rw [hD.transpose_mul_self_mulVec_col_V i, dotProduct_smul, smul_eq_mul] at hpos
  have hvdot : vi ⬝ᵥ vi = 1 := by simpa only [↓reduceIte] using hD.dotProduct_col_V i i
  rw [hvdot, mul_one] at hpos
  exact lt_of_le_of_ne (hD.2.2.1 i) fun h0 ↦ by rw [← h0] at hpos; norm_num at hpos

private lemma compactSVD_transpose_mul_self {p q r : ℕ} {D : Matrix.CompactSVD p q r}
    {A : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsCompactSVD A) :
    Aᵀ * A = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc
    D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          exact (sq (D.s i)).symm

private lemma transpose_qgkbMatU_inv_qgkbMatU_mul_qgkbBidiag {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    (qgkbBidiag M Γ y k)ᵀ * (qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k =
      (qgkbBidiag M Γ y k)ᵀ := by
  have hΓisym : Γ⁻¹ᵀ = Γ⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian).eq
  have hsym : ((qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k)ᵀ =
      (qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΓisym,
      Matrix.mul_assoc]
  have hid := congrArg Matrix.transpose (qgkbMatU_transpose_mul_inv_mul_qgkbBidiag hM hΓ y hk)
  rwa [Matrix.transpose_mul, hsym, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hid

private lemma det_noise_add_inv_smul_qgkbDataGramApprox {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (l : ℝ) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) {D : Matrix.CompactSVD (k + 1) k k}
    (hD : D.IsCompactSVD (qgkbBidiag M Γ y k)) :
    (Γ + l⁻¹ • qgkbDataGramApprox M Γ y k).det =
      Γ.det * ∏ i : Fin k, (1 + D.s i ^ 2 / l) := by
  let U := qgkbMatU M Γ y k
  let B := qgkbBidiag M Γ y k
  have hΓdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hMk : qgkbDataGramApprox M Γ y k = U * B * (U * B)ᵀ := by
    dsimp only [U, B]
    rw [qgkbDataGramApprox_eq hM.isHermitian hΓ y k, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hdet1 :
      (Γ + l⁻¹ • qgkbDataGramApprox M Γ y k).det =
        Γ.det * (1 + l⁻¹ • (Bᵀ * (Uᵀ * Γ⁻¹ * U * B))).det := by
    rw [hMk, ← Matrix.smul_mul, Matrix.det_add_mul (l⁻¹ • (U * B)) (U * B)ᵀ hΓdet,
      Matrix.transpose_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hBB : Bᵀ * (Uᵀ * Γ⁻¹ * U * B) = Bᵀ * B := by
    dsimp only [U, B]
    rw [qgkbMatU_transpose_mul_inv_mul_qgkbBidiag hM hΓ y hk]
  have hV : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hdet2 :
      (1 + l⁻¹ • (Bᵀ * B)).det =
        (1 + l⁻¹ • Matrix.diagonal (fun i ↦ D.s i ^ 2)).det := by
    rw [compactSVD_transpose_mul_self hD, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm,
      Matrix.mul_smul, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hdiag :
      (1 : Matrix (Fin k) (Fin k) ℝ) + l⁻¹ • Matrix.diagonal (fun i ↦ D.s i ^ 2) =
        Matrix.diagonal (fun i ↦ 1 + D.s i ^ 2 / l) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hdet1, hBB, hdet2, hdiag, Matrix.det_diagonal]

private lemma quad_noise_add_inv_smul_qgkbDataGramApprox {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) {l : ℝ} (hl : 0 < l) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    let B := qgkbBidiag M Γ y k
    y ⬝ᵥ (Γ + l⁻¹ • qgkbDataGramApprox M Γ y k)⁻¹ *ᵥ y =
      qgkbBeta M Γ y 0 ^ 2 - qgkbBeta M Γ y 0 ^ 2 *
        ((Bᵀ *ᵥ Pi.single 0 1) ⬝ᵥ
          (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ Pi.single 0 1)) := by
  intro B
  let U := qgkbMatU M Γ y k
  have hMk : qgkbDataGramApprox M Γ y k = (U * B) * (U * B)ᴴ := by
    dsimp only [U, B]
    rw [qgkbDataGramApprox_eq hM.isHermitian hΓ y k, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hW :
      (Γ + l⁻¹ • qgkbDataGramApprox M Γ y k)⁻¹ =
        Γ⁻¹ - Γ⁻¹ * (U * B) * (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Bᵀ * B)⁻¹ *
          (U * B)ᵀ * Γ⁻¹ := by
    have hwood := hΓ.woodbury_inv_add_div_smul_self_mul_conjTranspose hl zero_le_one (U * B)
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_smul] at hwood
    rw [one_div, ← hMk] at hwood
    have hinner : (U * B)ᴴ * Γ⁻¹ * (U * B) = Bᵀ * B := by
      dsimp only [U, B]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      calc
        Bᵀ * Uᵀ * Γ⁻¹ * (U * B) = Bᵀ * (Uᵀ * Γ⁻¹ * U * B) := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * B := by
            dsimp only [U, B]
            rw [qgkbMatU_transpose_mul_inv_mul_qgkbBidiag hM hΓ y hk]
    rw [hinner, Matrix.conjTranspose_eq_transpose_of_trivial] at hwood
    exact hwood
  have hy_sq : y ⬝ᵥ Γ⁻¹ *ᵥ y = qgkbBeta M Γ y 0 ^ 2 := by
    rw [qgkbBeta_sq M hΓ y 0, qgkbRawR_zero]
  have hBUy : (U * B)ᵀ *ᵥ (Γ⁻¹ *ᵥ y) = qgkbBeta M Γ y 0 • (Bᵀ *ᵥ Pi.single 0 1) := by
    have hy_e : y = qgkbBeta M Γ y 0 • (U *ᵥ Pi.single 0 1) :=
      (qgkbBeta_smul_qgkbMatU_mulVec_single M hΓ y k).symm
    conv_lhs => rw [hy_e]
    rw [Matrix.transpose_mul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    dsimp only [U, B]
    rw [transpose_qgkbMatU_inv_qgkbMatU_mul_qgkbBidiag hM hΓ y hk]
  have hΓisym : Γ⁻¹ᵀ = Γ⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian).eq
  rw [hW, Matrix.sub_mulVec, dotProduct_sub, hy_sq]
  congr 1
  have hmid :
      (Γ⁻¹ * (U * B) * (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Bᵀ * B)⁻¹ * (U * B)ᵀ * Γ⁻¹) *ᵥ y =
        Γ⁻¹ *ᵥ ((U * B) *ᵥ ((l • (1 : Matrix (Fin k) (Fin k) ℝ) + Bᵀ * B)⁻¹ *ᵥ
          ((U * B)ᵀ *ᵥ (Γ⁻¹ *ᵥ y)))) := by
    simp only [← Matrix.mulVec_mulVec]
  rw [hmid]
  nth_rw 1 [← hΓisym]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  nth_rw 1 [← Matrix.transpose_transpose (U * B)]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hBUy, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma compactSVD_quad_single {p q : ℕ} {B : Matrix (Fin (p + 1)) (Fin q) ℝ}
    {D : Matrix.CompactSVD (p + 1) q q} (hD : D.IsCompactSVD B) {l : ℝ} (hl : 0 < l) :
    (Bᵀ *ᵥ Pi.single 0 1) ⬝ᵥ
        (l • (1 : Matrix (Fin q) (Fin q) ℝ) + Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ Pi.single 0 1) =
      ∑ i : Fin q, (D.s i ^ 2 / (D.s i ^ 2 + l)) * D.U 0 i ^ 2 := by
  have hV_ortho : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hV_unit : IsUnit D.V := (Matrix.isUnit_iff_isUnit_det D.V).mpr <| by
    have hdetV := congrArg Matrix.det hV_ortho
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdetV
    exact IsUnit.of_mul_eq_one D.V.det hdetV
  have hV_mul_Vt : D.V * D.Vᵀ = 1 := by
    have hmul : D.V * D.Vᵀ * D.V = 1 * D.V := by
      rw [Matrix.mul_assoc, hV_ortho, Matrix.mul_one, Matrix.one_mul]
    have hinv := congrArg (· * D.V⁻¹) hmul
    simpa only [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv D.V ((Matrix.isUnit_iff_isUnit_det D.V).mp hV_unit),
      Matrix.mul_one] using hinv
  have hinv_diag :
      (l • (1 : Matrix (Fin q) (Fin q) ℝ) + Bᵀ * B)⁻¹ =
        D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2 + l)⁻¹) * D.Vᵀ := by
    have hfac :
        l • (1 : Matrix (Fin q) (Fin q) ℝ) + Bᵀ * B =
          D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 + l) * D.Vᵀ := by
      rw [compactSVD_transpose_mul_self hD, ← hV_mul_Vt]
      have h1 : l • (D.V * D.Vᵀ) = D.V * Matrix.diagonal (fun _ : Fin q ↦ l) * D.Vᵀ := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext a b
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hfac]
    refine Matrix.inv_eq_right_inv ?_
    calc
      D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2 + l) * D.Vᵀ *
          (D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2 + l)⁻¹) * D.Vᵀ)
          = D.V * (Matrix.diagonal (fun i ↦ D.s i ^ 2 + l) *
              Matrix.diagonal (fun i ↦ (D.s i ^ 2 + l)⁻¹)) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc D.Vᵀ D.V, hV_ortho, Matrix.one_mul]
      _ = D.V * 1 * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext a b
            have hpos : D.s a ^ 2 + l ≠ 0 := by positivity
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with hab
            · subst hab; exact mul_inv_cancel₀ hpos
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hV_mul_Vt]
  have hBe : Bᵀ *ᵥ Pi.single 0 1 = D.V *ᵥ (fun i ↦ D.s i * D.U 0 i) := by
    have hBt : Bᵀ = D.V * Matrix.diagonal D.s * D.Uᵀ := by
      rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hBt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [hBe, hinv_diag, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (D.V * Matrix.diagonal _) D.Vᵀ D.V, hV_ortho, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  nth_rw 2 [← Matrix.transpose_transpose D.V]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hV_ortho,
    Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Proposition 4.1**: for `S ≽ 0`, `Γ ≻ 0`, `l > 0`, `k ≤ k_b`, and any
compact SVD `D` of `B_k`, the approximate negative log-marginal likelihood reduces unconditionally
to the `k × k` spectral formula (holding for `k = 0` and at `k = k_b` even when `β_k = 0`). -/
theorem approxNegLogMarginalLik_eq_compactSVD (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosSemidef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y)
    {D : Matrix.CompactSVD (k + 1) k k}
    (hD : D.IsCompactSVD (qgkbBidiag (dataGram G S) Γ y k)) :
    approxNegLogMarginalLik G S Γ y k l =
      Real.log Γ.det + ∑ i : Fin k, Real.log (1 + D.s i ^ 2 / l) +
        qgkbBeta (dataGram G S) Γ y 0 ^ 2 *
          (1 - ∑ i : Fin k, (D.s i ^ 2 / (D.s i ^ 2 + l)) * D.U 0 i ^ 2) := by
  let M := dataGram G S
  have hM : M.PosSemidef := posSemidef_dataGram G hS
  have hdet_pos : ∀ i : Fin k, 0 < 1 + D.s i ^ 2 / l := fun i ↦ by positivity
  have hlog :
      Real.log (Γ + l⁻¹ • qgkbDataGramApprox M Γ y k).det =
        Real.log Γ.det + ∑ i : Fin k, Real.log (1 + D.s i ^ 2 / l) := by
    rw [det_noise_add_inv_smul_qgkbDataGramApprox hM hΓ l y hk hD,
      Real.log_mul hΓ.det_pos.ne' (Finset.prod_pos fun i _ ↦ hdet_pos i).ne',
      Real.log_prod fun i _ ↦ (hdet_pos i).ne']
  rw [approxNegLogMarginalLik_def, hlog,
    quad_noise_add_inv_smul_qgkbDataGramApprox hM hΓ hl y hk,
    compactSVD_quad_single hD hl]
  ring

end SVDReduction

section ProjectedLeastSquaresAndPosterior

variable {m n : ℕ}

/-- Projected Tikhonov least-squares objective on `ℝ^k` (Section 4.1):
`‖B_k ξ - β_0 e_0‖₂² + λ ‖ξ‖₂²`. -/
noncomputable def projLeastSquaresObj (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) (l : ℝ) (ξ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖(qgkbBidiag (dataGram G S) Γ y k).toEuclideanLin ξ -
      qgkbBeta (dataGram G S) Γ y 0 • EuclideanSpace.single 0 1‖ ^ 2 +
    l * ‖ξ‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2605_20770.projLeastSquaresObj`. -/
theorem projLeastSquaresObj_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) (l : ℝ)
    (ξ : EuclideanSpace ℝ (Fin k)) :
    projLeastSquaresObj G S Γ y k l ξ =
      ‖(qgkbBidiag (dataGram G S) Γ y k).toEuclideanLin ξ -
          qgkbBeta (dataGram G S) Γ y 0 • EuclideanSpace.single 0 1‖ ^ 2 +
        l * ‖ξ‖ ^ 2 := rfl

private lemma qgkbMatU_gram_mulVec_single {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) (hb0 : qgkbBeta M Γ y 0 ≠ 0) :
    ((qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, qgkbMatU_apply]
  change qgkbU M Γ y i.1 ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y 0 = (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) i
  by_cases h0 : k = 0
  · subst h0
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [Pi.single_eq_same, Fin.val_zero, qgkbU_dotProduct_inv_self M hΓ y hb0]
  · have hk1 : 0 < k := Nat.pos_of_ne_zero h0
    by_cases hik : i.1 < k
    · rw [qgkbU_dotProduct_inv_of_le hM hΓ y hk hik hk1]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        rw [ite_eq_right hne, Pi.single_eq_of_ne hi0]
    · have hik_eq : i.1 = k := by omega
      have hine0 : i ≠ 0 := fun h ↦ h0 (by rw [← hik_eq, h, Fin.val_zero])
      rw [Pi.single_eq_of_ne hine0]
      by_cases hbk : qgkbBeta M Γ y k = 0
      · have huk : qgkbU M Γ y k = 0 := by rw [qgkbU_eq_ite, ite_eq_left hbk]
        rw [hik_eq, huk, zero_dotProduct]
      · rw [qgkbU_dotProduct_inv_succ_of_le hM hΓ y hk hbk (Nat.lt_succ_iff.mp i.2)
          (Nat.zero_le k), ite_eq_right (by omega)]

/-- Reduction of the quotient-space Tikhonov objective on `𝒮_k` to `projLeastSquaresObj` for all
`k ≤ k_b` (including `k = 0` and `k = k_b` with `β_{k_b} = 0`). -/
theorem quotientObjective_mkQuot_qgkbMatV (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) (ξ : EuclideanSpace ℝ (Fin k)) :
    quotientObjective G hS hΓ l y
        (DataQuotientSpace.mkQuot G S hS
          ((qgkbMatV (dataGram G S) Γ y.ofLp k).toEuclideanLin ξ)) =
      projLeastSquaresObj G S Γ y.ofLp k l ξ := by
  let M := dataGram G S
  let Vk := qgkbMatV M Γ y.ofLp k
  let Uk1 := qgkbMatU M Γ y.ofLp k
  let Bk := qgkbBidiag M Γ y.ofLp k
  let e0 : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin (k + 1)) := Bk.toEuclideanLin ξ - qgkbBeta M Γ y.ofLp 0 • e0
  have hM : M.PosSemidef := posSemidef_dataGram G hS
  have hMV : M.toEuclideanLin (Vk.toEuclideanLin ξ) - y = Uk1.toEuclideanLin w := by
    have h1 :
        M.toEuclideanLin (Vk.toEuclideanLin ξ) = Uk1.toEuclideanLin (Bk.toEuclideanLin ξ) := by
      rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply,
        mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y.ofLp k]
    have h2 : y = Uk1.toEuclideanLin (qgkbBeta M Γ y.ofLp 0 • e0) := by
      apply WithLp.ofLp_injective 2
      rw [map_smul, WithLp.ofLp_smul]
      exact (qgkbBeta_smul_qgkbMatU_mulVec_single M hΓ y.ofLp k).symm
    rw [h1, h2, ← map_sub]
  have hG_w : (Uk1ᵀ * Γ⁻¹ * Uk1).toEuclideanLin w = w := by
    dsimp only [Uk1, Bk, w]
    rw [map_sub, map_smul, ← Matrix.mul_toEuclideanLin_apply,
      qgkbMatU_transpose_mul_inv_mul_qgkbBidiag hM hΓ y.ofLp hk]
    congr 1
    apply WithLp.ofLp_injective 2
    by_cases hb0 : qgkbBeta M Γ y.ofLp 0 = 0
    · simp [hb0]
    · rw [WithLp.ofLp_smul, WithLp.ofLp_smul]
      congr 1
      simpa only [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.ofLp_single,
        WithLp.ofLp_toLp, Matrix.mul_assoc] using
        qgkbMatU_gram_mulVec_single hM hΓ y.ofLp hk hb0
  have hterm1 :
      Matrix.weightedNorm Γ⁻¹ (M.toEuclideanLin (Vk.toEuclideanLin ξ) - y) ^ 2 = ‖w‖ ^ 2 := by
    rw [hMV, Matrix.weightedNorm_sq_of_posSemidef hΓ.inv.posSemidef,
      Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      hG_w, real_inner_self_eq_norm_sq]
  have hterm2 :
      ⟪Vk.toEuclideanLin ξ, M.toEuclideanLin (Vk.toEuclideanLin ξ)⟫_ℝ = ‖ξ‖ ^ 2 := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      qgkbMatV_transpose_mul_mul_qgkbMatV hM hΓ y.ofLp hk]
    simp
  rw [quotientObjective_mkQuot, dataObjective_def, projLeastSquaresObj_def, hterm1, hterm2]

/-- Minimizer coefficient vector `ξ_λ^{(k)} = (B_kᵀ B_k + λ I)⁻¹ B_kᵀ (β_0 e_0)`
(Section 4.1). -/
noncomputable def hybridCoeff (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) (l : ℝ) : EuclideanSpace ℝ (Fin k) :=
  (((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k + l • 1)⁻¹ *
      (qgkbBidiag (dataGram G S) Γ y k)ᵀ).toEuclideanLin
    (qgkbBeta (dataGram G S) Γ y 0 • EuclideanSpace.single 0 1)

/-- Definitional equation for `Papers.arxiv_2605_20770.hybridCoeff`. -/
theorem hybridCoeff_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) (l : ℝ) :
    hybridCoeff G S Γ y k l =
      (((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k + l • 1)⁻¹ *
          (qgkbBidiag (dataGram G S) Γ y k)ᵀ).toEuclideanLin
        (qgkbBeta (dataGram G S) Γ y 0 • EuclideanSpace.single 0 1) := rfl

private lemma posDef_bidiag_transpose_mul_self_add_smul {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    {l : ℝ} (hl : 0 < l) : (Bᵀ * B + l • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef := by
  rw [add_comm]
  have hpsd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  exact ((Matrix.PosDef.one (n := Fin q) (R := ℝ)).smul hl).add_posSemidef hpsd

private lemma projLeastSquaresObj_sub_hybridCoeff (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) {l : ℝ} (hl : 0 < l) (ξ : EuclideanSpace ℝ (Fin k)) :
    projLeastSquaresObj G S Γ y k l ξ -
        projLeastSquaresObj G S Γ y k l (hybridCoeff G S Γ y k l) =
      ‖(qgkbBidiag (dataGram G S) Γ y k).toEuclideanLin (ξ - hybridCoeff G S Γ y k l)‖ ^ 2 +
        l * ‖ξ - hybridCoeff G S Γ y k l‖ ^ 2 := by
  let B := qgkbBidiag (dataGram G S) Γ y k
  let b : EuclideanSpace ℝ (Fin (k + 1)) :=
    qgkbBeta (dataGram G S) Γ y 0 • EuclideanSpace.single 0 1
  let ξ0 := hybridCoeff G S Γ y k l
  have hA := posDef_bidiag_transpose_mul_self_add_smul B hl
  have hAdet : IsUnit (Bᵀ * B + l • (1 : Matrix (Fin k) (Fin k) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hid : (Bᵀ * B + l • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin ξ0 =
      Bᵀ.toEuclideanLin b := by
    dsimp only [ξ0, B, b]
    rw [hybridCoeff_def, ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul]
  have hnorm : Bᵀ.toEuclideanLin (B.toEuclideanLin ξ0 - b) = -(l • ξ0) := by
    rw [map_sub, ← Matrix.mul_toEuclideanLin_apply]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hid
    have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin ξ0 = ξ0 := by
      simp [Matrix.toEuclideanLin]
    rw [h1] at hid
    conv_lhs => rhs; rw [← hid]
    abel
  have hBxx : B.toEuclideanLin ξ - b = B.toEuclideanLin (ξ - ξ0) + (B.toEuclideanLin ξ0 - b) := by
    rw [map_sub]; abel
  have hquad1 :
      ‖B.toEuclideanLin ξ - b‖ ^ 2 =
        ‖B.toEuclideanLin (ξ - ξ0)‖ ^ 2 +
          2 * ⟪B.toEuclideanLin ξ0 - b, B.toEuclideanLin (ξ - ξ0)⟫_ℝ +
          ‖B.toEuclideanLin ξ0 - b‖ ^ 2 := by
    rw [hBxx, norm_add_sq_real,
      real_inner_comm (B.toEuclideanLin (ξ - ξ0)) (B.toEuclideanLin ξ0 - b)]
  have hcross :
      ⟪B.toEuclideanLin ξ0 - b, B.toEuclideanLin (ξ - ξ0)⟫_ℝ = -(l * ⟪ξ0, ξ - ξ0⟫_ℝ) := by
    have hadj : ⟪B.toEuclideanLin ξ0 - b, B.toEuclideanLin (ξ - ξ0)⟫_ℝ =
        ⟪Bᵀ.toEuclideanLin (B.toEuclideanLin ξ0 - b), ξ - ξ0⟫_ℝ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj, hnorm, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial]
  have hsplit : ξ = (ξ - ξ0) + ξ0 := by abel
  have hquad2 : ‖ξ‖ ^ 2 = ‖ξ - ξ0‖ ^ 2 + 2 * ⟪ξ0, ξ - ξ0⟫_ℝ + ‖ξ0‖ ^ 2 := by
    conv_lhs => rw [hsplit, norm_add_sq_real]
    rw [real_inner_comm (ξ - ξ0) ξ0]
  rw [projLeastSquaresObj_def, projLeastSquaresObj_def, hquad1, hcross, hquad2]
  ring

/-- Global optimality and uniqueness of `hybridCoeff` for `projLeastSquaresObj`. -/
theorem isMinOn_projLeastSquaresObj_iff (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (k : ℕ) {l : ℝ} (hl : 0 < l) (ξ : EuclideanSpace ℝ (Fin k)) :
    (∀ η : EuclideanSpace ℝ (Fin k),
        projLeastSquaresObj G S Γ y k l ξ ≤ projLeastSquaresObj G S Γ y k l η) ↔
      ξ = hybridCoeff G S Γ y k l := by
  refine ⟨fun hmin ↦ ?_, fun hξ η ↦ ?_⟩
  · have hle := hmin (hybridCoeff G S Γ y k l)
    have hdiff := projLeastSquaresObj_sub_hybridCoeff G S Γ y k hl ξ
    have h1 : 0 ≤
        ‖(qgkbBidiag (dataGram G S) Γ y k).toEuclideanLin (ξ - hybridCoeff G S Γ y k l)‖ ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ ‖ξ - hybridCoeff G S Γ y k l‖ ^ 2 := sq_nonneg _
    have hsq : ‖ξ - hybridCoeff G S Γ y k l‖ ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · have hdiff := projLeastSquaresObj_sub_hybridCoeff G S Γ y k hl η
    have h1 : 0 ≤
        ‖(qgkbBidiag (dataGram G S) Γ y k).toEuclideanLin (η - hybridCoeff G S Γ y k l)‖ ^ 2 :=
      sq_nonneg _
    have h2 : 0 ≤ l * ‖η - hybridCoeff G S Γ y k l‖ ^ 2 := mul_nonneg hl.le (sq_nonneg _)
    rw [hξ]
    linarith

/-- Iteratively regularized hybrid posterior mean `x_λ^{(k)} = S Gᵀ V_k ξ_λ^{(k)}`
(Section 4.1). -/
noncomputable def hybridPosteriorMean (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (S * Gᵀ * qgkbMatV (dataGram G S) Γ y.ofLp k).toEuclideanLin (hybridCoeff G S Γ y.ofLp k l)

/-- Definitional equation for `Papers.arxiv_2605_20770.hybridPosteriorMean`. -/
theorem hybridPosteriorMean_def (G : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    hybridPosteriorMean G S Γ l y k =
      (S * Gᵀ * qgkbMatV (dataGram G S) Γ y.ofLp k).toEuclideanLin
        (hybridCoeff G S Γ y.ofLp k l) := rfl

/-- **Woodbury representation of `Ĉ_λ^{(k)}`** (Proposition 4.2): for `S ≻ 0`, `Γ ≻ 0`,
`l > 0`, and `k ≤ k_b`, `approxPosteriorCov G S Γ y k l` equals the `k × k` update
`λ⁻¹ S - λ⁻¹ S Gᵀ V_k (λ I + B_kᵀ B_k)⁻¹ B_kᵀ B_k V_kᵀ G S`. -/
theorem approxPosteriorCov_eq_woodbury (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    approxPosteriorCov G S Γ y k l =
      l⁻¹ • S -
        l⁻¹ • (S * Gᵀ * qgkbMatV (dataGram G S) Γ y k *
          (l • (1 : Matrix (Fin k) (Fin k) ℝ) +
            (qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k)⁻¹ *
          ((qgkbBidiag (dataGram G S) Γ y k)ᵀ * qgkbBidiag (dataGram G S) Γ y k) *
          (qgkbMatV (dataGram G S) Γ y k)ᵀ * G * S) := by
  let M := dataGram G S
  let Vk := qgkbMatV M Γ y k
  let Bk := qgkbBidiag M Γ y k
  let Tk := Bkᵀ * Bk
  have hM : M.PosSemidef := posSemidef_dataGram G hS.posSemidef
  have hP : (l • S⁻¹).PosDef := hS.inv.smul hl
  have hQ : Tk.PosDef := posDef_transpose_mul_self_qgkbBidiag hM hΓ y hk
  have hPinv : (l • S⁻¹)⁻¹ = l⁻¹ • S := by
    rw [inv_smul_eq_smul_inv_mat hl.ne',
      Matrix.nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)]
  have hW := hP.woodbury_inv_eq_sub' hQ (Gᵀ * Vk)
  have hH : approxHessian G S Γ y k + l • S⁻¹ =
      l • S⁻¹ + (Gᵀ * Vk) * Tk * (Gᵀ * Vk)ᴴ := by
    dsimp only [Vk, Bk, Tk]
    dsimp only [M]
    rw [approxHessian_def, add_comm, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hV_gram : (Gᵀ * Vk)ᴴ * (l • S⁻¹)⁻¹ * (Gᵀ * Vk) = l⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [hPinv, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      Vkᵀ * G * S * (Gᵀ * Vk) = Vkᵀ * (G * S * Gᵀ) * Vk := by simp only [Matrix.mul_assoc]
      _ = Vkᵀ * M * Vk := by rw [← dataGram_def]
      _ = 1 := qgkbMatV_transpose_mul_mul_qgkbMatV hM hΓ y hk
  have hcap : (Tk⁻¹ + l⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = l • ((l • 1 + Tk)⁻¹ * Tk) := by
    have hL : (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk).PosDef :=
      add_comm (l • (1 : Matrix (Fin k) (Fin k) ℝ)) Tk ▸
        posDef_bidiag_transpose_mul_self_add_smul Bk hl
    have hL_det : IsUnit (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hL.isUnit
    have hTk_det : IsUnit Tk.det := (Matrix.isUnit_iff_isUnit_det Tk).mp hQ.isUnit
    have hmul_comm : Tk * (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk) =
        (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk) * Tk := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hcomm_inv : Tk * (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk)⁻¹ =
        (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk)⁻¹ * Tk := by
      calc
        Tk * (l • 1 + Tk)⁻¹
            = ((l • 1 + Tk)⁻¹ * (l • 1 + Tk)) * Tk * (l • 1 + Tk)⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hL_det, Matrix.one_mul]
        _ = (l • 1 + Tk)⁻¹ * ((l • 1 + Tk) * Tk) * (l • 1 + Tk)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (l • 1 + Tk)⁻¹ * (Tk * (l • 1 + Tk)) * (l • 1 + Tk)⁻¹ := by rw [hmul_comm]
        _ = (l • 1 + Tk)⁻¹ * Tk * ((l • 1 + Tk) * (l • 1 + Tk)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (l • 1 + Tk)⁻¹ * Tk := by rw [Matrix.mul_nonsing_inv _ hL_det, Matrix.mul_one]
    refine Matrix.inv_eq_right_inv ?_
    calc
      (Tk⁻¹ + l⁻¹ • 1) * (l • ((l • 1 + Tk)⁻¹ * Tk))
          = l • (Tk⁻¹ * (Tk * (l • 1 + Tk)⁻¹)) +
              (l⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) * (l • ((l • 1 + Tk)⁻¹ * Tk)) := by
              rw [Matrix.add_mul, Matrix.mul_smul, hcomm_inv]
      _ = l • (l • 1 + Tk)⁻¹ + (l • 1 + Tk)⁻¹ * Tk := by
            rw [← Matrix.mul_assoc Tk⁻¹, Matrix.nonsing_inv_mul Tk hTk_det, Matrix.one_mul,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hl.ne', one_smul,
              Matrix.one_mul]
      _ = (l • 1 + Tk)⁻¹ * (l • 1 + Tk) := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, add_comm]
      _ = 1 := Matrix.nonsing_inv_mul _ hL_det
  rw [approxPosteriorCov_def, hH, hW, hV_gram, hcap, hPinv,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  dsimp only [Vk, Bk, Tk]
  dsimp only [M]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have hscal : l⁻¹ * (l * l⁻¹) = l⁻¹ := by field_simp [hl.ne']
  rw [hscal]

/-- **Proposition 4.2**: for `S ≻ 0`, `Γ ≻ 0`, `l > 0`, and
`1 ≤ k ≤ k_b`, the approximate posterior mean coincides with the hybrid iteratively regularized
solution: `x̂_λ^{(k)} = x_λ^{(k)}`. -/
theorem approxPosteriorMean_eq_hybridPosteriorMean (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} {l : ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosDef) (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y.ofLp) :
    approxPosteriorMean G S Γ l y k = hybridPosteriorMean G S Γ l y k := by
  let M := dataGram G S
  let Vk := qgkbMatV M Γ y.ofLp k
  let Uk1 := qgkbMatU M Γ y.ofLp k
  let Bk := qgkbBidiag M Γ y.ofLp k
  let Tk := Bkᵀ * Bk
  let β0 := qgkbBeta M Γ y.ofLp 0
  have hM : M.PosSemidef := posSemidef_dataGram G hS.posSemidef
  have hMsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hL : (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk).PosDef :=
    add_comm (l • (1 : Matrix (Fin k) (Fin k) ℝ)) Tk ▸
      posDef_bidiag_transpose_mul_self_add_smul Bk hl
  have hL_det : IsUnit (l • (1 : Matrix (Fin k) (Fin k) ℝ) + Tk).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hL.isUnit
  have h1 : Gᵀ *ᵥ (Γ⁻¹ *ᵥ y.ofLp) = Gᵀ *ᵥ (Vk *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1))) := by
    have hy_e : y.ofLp = β0 • (Uk1 *ᵥ Pi.single 0 1) :=
      (qgkbBeta_smul_qgkbMatU_mulVec_single M hΓ y.ofLp k).symm
    have hterm_single :
        Matrix.vecMulVec (qgkbV M Γ y.ofLp k) (Pi.single (Fin.last k) 1) *ᵥ
            (Pi.single 0 1 : Fin (k + 1) → ℝ) = 0 := by
      ext r
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.vecMulVec_apply, Pi.single_eq_of_ne]
      · simp
      · intro heq
        have hv := congrArg Fin.val heq
        rw [Fin.val_zero, Fin.val_last] at hv
        omega
    calc
      Gᵀ *ᵥ (Γ⁻¹ *ᵥ y.ofLp)
          = β0 • ((Gᵀ * (Γ⁻¹ * Uk1)) *ᵥ Pi.single 0 1) := by
              conv_lhs => rw [hy_e]
              rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mul_assoc Gᵀ]
      _ = β0 • ((Gᵀ * (Vk * Bkᵀ + qgkbAlpha M Γ y.ofLp k •
            Matrix.vecMulVec (qgkbV M Γ y.ofLp k) (Pi.single (Fin.last k) 1))) *ᵥ
            Pi.single 0 1) := by
            dsimp only [Uk1, Vk, Bk]
            rw [transpose_mul_inv_mul_qgkbMatU_eq G hS hΓ y.ofLp hk]
      _ = Gᵀ *ᵥ (Vk *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1))) := by
            rw [Matrix.mul_add, Matrix.add_mulVec, Matrix.mul_smul, Matrix.smul_mulVec,
              ← Matrix.mulVec_mulVec _ Gᵀ (Matrix.vecMulVec _ _), hterm_single, Matrix.mulVec_zero,
              smul_zero, add_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.mulVec_smul, Matrix.mulVec_smul]
  have h2 : Vkᵀ *ᵥ (M *ᵥ (Γ⁻¹ *ᵥ y.ofLp)) = β0 • (Bkᵀ *ᵥ Pi.single 0 1) := by
    have hy_e : y.ofLp = β0 • (Uk1 *ᵥ Pi.single 0 1) :=
      (qgkbBeta_smul_qgkbMatU_mulVec_single M hΓ y.ofLp k).symm
    have hVM : Vkᵀ * M = Bkᵀ * Uk1ᵀ := by
      have ht := congrArg Matrix.transpose (mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y.ofLp k)
      rwa [Matrix.transpose_mul, hMsym, Matrix.transpose_mul] at ht
    conv_lhs => rw [hy_e]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVM,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    dsimp only [Uk1, Bk]
    rw [transpose_qgkbMatU_inv_qgkbMatU_mul_qgkbBidiag hM hΓ y.ofLp hk]
  have hmat_id :
      l⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) - l⁻¹ • ((l • 1 + Tk)⁻¹ * Tk) = (Tk + l • 1)⁻¹ := by
    have hdiff : (1 : Matrix (Fin k) (Fin k) ℝ) - (l • 1 + Tk)⁻¹ * Tk =
        l • (l • 1 + Tk)⁻¹ := by
      nth_rw 1 [← Matrix.nonsing_inv_mul (l • 1 + Tk) hL_det]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, add_sub_cancel_right]
    rw [← smul_sub, hdiff, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_comm]
  rw [approxPosteriorMean_def, hybridPosteriorMean_def, hybridCoeff_def,
    approxPosteriorCov_eq_woodbury G hS hΓ hl y.ofLp hk]
  apply WithLp.ofLp_injective 2
  change ((l⁻¹ • S - l⁻¹ • (S * Gᵀ * Vk * (l • 1 + Tk)⁻¹ * Tk * Vkᵀ * G * S)) * Gᵀ * Γ⁻¹) *ᵥ
      y.ofLp =
    (S * Gᵀ * Vk) *ᵥ (((Tk + l • 1)⁻¹ * Bkᵀ) *ᵥ (β0 • Pi.single 0 1))
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mulVec, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec]
  have hLHS1 : (S * Gᵀ * Γ⁻¹) *ᵥ y.ofLp =
      (S * Gᵀ * Vk) *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1)) := by
    rw [Matrix.mul_assoc S Gᵀ Γ⁻¹, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hLHS2 :
      (S * Gᵀ * Vk * (l • 1 + Tk)⁻¹ * Tk * Vkᵀ * G * S * Gᵀ * Γ⁻¹) *ᵥ y.ofLp =
        (S * Gᵀ * Vk) *ᵥ (((l • 1 + Tk)⁻¹ * Tk) *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1))) := by
    have hG_S_Gt :
        (S * Gᵀ * Vk * (l • 1 + Tk)⁻¹ * Tk * Vkᵀ * G * S * Gᵀ * Γ⁻¹) *ᵥ y.ofLp =
          (S * Gᵀ * Vk) *ᵥ (((l • 1 + Tk)⁻¹ * Tk) *ᵥ (Vkᵀ *ᵥ (M *ᵥ (Γ⁻¹ *ᵥ y.ofLp)))) := by
      simp only [M, dataGram_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hG_S_Gt, h2]
  rw [hLHS1, hLHS2, ← Matrix.mulVec_smul (S * Gᵀ * Vk) l⁻¹,
    ← Matrix.mulVec_smul (S * Gᵀ * Vk) l⁻¹, ← Matrix.mulVec_sub]
  congr 1
  calc
    l⁻¹ • (β0 • (Bkᵀ *ᵥ Pi.single 0 1)) -
        l⁻¹ • (((l • 1 + Tk)⁻¹ * Tk) *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1)))
        = (l⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1)) -
            (l⁻¹ • ((l • 1 + Tk)⁻¹ * Tk)) *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1)) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    _ = (Tk + l • 1)⁻¹ *ᵥ (β0 • (Bkᵀ *ᵥ Pi.single 0 1)) := by
          rw [← Matrix.sub_mulVec, hmat_id]
    _ = ((Tk + l • 1)⁻¹ * Bkᵀ) *ᵥ (β0 • Pi.single 0 1) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_smul]

/-- Explicit value of `approxPosteriorMean` at `k = 0` when `S ≻ 0` and `l ≠ 0`:
`x̂_λ^{(0)} = λ⁻¹ S Gᵀ Γ⁻¹ y`. -/
theorem approxPosteriorMean_zero_eq (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (Γ : Matrix (Fin m) (Fin m) ℝ)
    {l : ℝ} (hl : l ≠ 0) (y : EuclideanSpace ℝ (Fin m)) :
    approxPosteriorMean G S Γ l y 0 = l⁻¹ • (S * Gᵀ * Γ⁻¹).toEuclideanLin y := by
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hcov : approxPosteriorCov G S Γ y.ofLp 0 l = l⁻¹ • S := by
    rw [approxPosteriorCov_def, approxHessian_zero, zero_add,
      inv_smul_eq_smul_inv_mat hl S⁻¹, Matrix.nonsing_inv_nonsing_inv S hS_unit]
  rw [approxPosteriorMean_def, hcov, Matrix.smul_mul, Matrix.smul_mul,
    map_smul Matrix.toEuclideanLin, LinearMap.smul_apply]

/-- At `k = 0`, `hybridPosteriorMean` vanishes identically: `x_λ^{(0)} = 0`. -/
@[simp]
theorem hybridPosteriorMean_zero_eq_zero (G : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (l : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    hybridPosteriorMean G S Γ l y 0 = 0 := by
  rw [hybridPosteriorMean_def]
  have hzero : hybridCoeff G S Γ y.ofLp 0 l = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hzero, map_zero]

/-- Sharpness of `1 ≤ k` in `approxPosteriorMean_eq_hybridPosteriorMean`: whenever `S ≻ 0`,
`l ≠ 0`, and `(S * Gᵀ * Γ⁻¹) y ≠ 0`, `approxPosteriorMean` and `hybridPosteriorMean` differ at
`k = 0`. -/
theorem approxPosteriorMean_zero_ne_hybridPosteriorMean_zero (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (Γ : Matrix (Fin m) (Fin m) ℝ)
    {l : ℝ} (hl : l ≠ 0) {y : EuclideanSpace ℝ (Fin m)}
    (hy : (S * Gᵀ * Γ⁻¹).toEuclideanLin y ≠ 0) :
    approxPosteriorMean G S Γ l y 0 ≠ hybridPosteriorMean G S Γ l y 0 := by
  rw [approxPosteriorMean_zero_eq G hS Γ hl y, hybridPosteriorMean_zero_eq_zero,
    smul_ne_zero_iff]
  exact ⟨inv_ne_zero hl, hy⟩

/-- Concrete sharpness witness for `1 ≤ k` in `approxPosteriorMean_eq_hybridPosteriorMean`: on
`Fin 1` with `G = 1, S = 1, Γ = 1, l = 1, y = e₀`, `approxPosteriorMean` at `k = 0` equals `e₀`
whereas `hybridPosteriorMean` at `k = 0` equals `0`. -/
theorem exists_approxPosteriorMean_zero_ne_hybridPosteriorMean_zero :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
      (Γ : Matrix (Fin 1) (Fin 1) ℝ) (l : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      S.PosDef ∧ Γ.PosDef ∧ 0 < l ∧ (S * Gᵀ * Γ⁻¹).toEuclideanLin y ≠ 0 ∧
        approxPosteriorMean G S Γ l y 0 ≠ hybridPosteriorMean G S Γ l y 0 := by
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy : (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1⁻¹).toEuclideanLin y ≠ 0 := by
    intro h0
    have heval : y.ofLp 0 = 0 := by
      simpa only [Matrix.transpose_one, inv_one, Matrix.mul_one, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, WithLp.ofLp_zero, Pi.zero_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp [y] at heval
  exact ⟨1, 1, 1, 1, y, Matrix.PosDef.one, Matrix.PosDef.one, one_pos, hy,
    approxPosteriorMean_zero_ne_hybridPosteriorMean_zero 1 Matrix.PosDef.one 1 one_ne_zero hy⟩

end ProjectedLeastSquaresAndPosterior

end Papers.arxiv_2605_20770
