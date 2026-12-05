module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Probability.GaussianConvolution.Basic
public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Statistics.GaussianProcess.Kernel
public import Papers.arxiv_2605_09717.Framework
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Kernels, Competing Kernel CDEs, and Synthetic Models

Formalization of Section 3 (`paper_CDE.tex`, lines 836–1195) of Gilles Germain, *The general
regularisation scheme applied to conditional density estimation* (`arXiv:2605.09717v1`,
`paper_CDE.tex`), under standard Lean axioms:

1. **Product-kernel structure and operator/matrix factorizations (Section 3.1)**:
   * `productKernel`: product reproducing kernel `k((x, y), (x', y')) = kX x x' * kY y y'`, with
     PSD and strict-PD permanence (`productKernel_isPsdKernel`, `productKernel_isStrictPdKernel`).
   * `productGrid_gramMatrix_eq_kronecker`, `productKernel_mulVec_eq_matrixMul`: Kronecker
     decomposition and fast matrix multiplication identity `K *ᵥ fVec = K_X * F * K_U` on the
     Setting `(S2)` product grid.
   * `integral_prod_productKernel_eq`, `sum_productKernel_eq`: population Fubini factorization
     `L = L_X ∘ L_U` on independent `(X, U)` and discrete empirical factorization.
2. **Competing kernel CDEs and KMD limit (Section 3.2)**:
   * `cdoFirstWeights`, `cdoWeights`, `cdoEstimator`, `cdo_firstMatrix_posDef`,
     `cdo_secondBaseMatrix_posDef`, `cdo_secondMatrix_posDef`: the conditional density operator
     (CDO) estimator and strict positive definiteness / invertibility of its regularized Gram
     systems.
   * `kmdEstimator`, `gaussianOutputKernel`, `gaussianOutputKernel_eq_gaussianPDFReal`,
     `isStrictPdKernel_gaussianOutputKernel`, `tendsto_gaussianLU_zero`,
     `tendsto_gaussianLU_div_zero`, `tendsto_kmd_div_zero`: the kernel mean density (KMD)
     estimator and the Gaussian approximate-identity limit `L_U f(y) → f(y) q_U(y)` and
     `L_U⁻¹` limit as `h_Y → 0⁺`.
   * `nwConditionalDensity`, `nwConditionalDensity_nonneg`,
     `integral_nwConditionalDensity_eq_one`, `projDensity`, `projDensity_nonneg`,
     `integral_projDensity_eq_one`, `projDensity_eq_condPDF`,
     `projDensity_eq_regularizedCondDensity`: Nadaraya–Watson nonnegativity and unit integral,
     together with ReLU normalization.
3. **Gaussian input kernel and synthetic experiments (Section 3.3)**:
   * `gaussianInputKernel`, `gaussianInputKernel_eq_gaussianRBFKernel`,
     `isPsdKernel_gaussianInputKernel`, `isStrictPdKernel_gaussianInputKernel`.
   * Mixture of Gaussians (Sec. 3.3.1): `isoGaussianPDF`, `integral_isoGaussianPDF_eq_one`,
     `gaussianMixtureJointDensity`, `gaussianMixtureMarginalX`, `gaussianMixtureCondDensity`,
     `gaussianMixtureCondDensity_eq_div_marginal`, `gaussianMixtureCondDensity_pos`,
     `integral_gaussianMixtureCondDensity_eq_one`.
   * Cox–Ingersoll–Ross model (Sec. 3.3.2): `cirScale`, `cirNoncentrality`,
     `cirTransitionMeasure`, `isProbabilityMeasure_cirTransitionMeasure`,
     `ae_nonneg_cirTransitionMeasure`, `ae_pos_cirTransitionMeasure`.
   * Autoregressive `AR(d)` model (Sec. 3.3.3): `arCondDensity`, `arCondDensity_pos`,
     `integral_arCondDensity_eq_one`, `ar1_stationary_variance`, `ar1_stationary_law`,
     `exists_ar1_stationary_witness`.
   * Beta model (Sec. 3.3.4): `betaCondDensity`, `betaCondDensity_nonneg`, `betaCondDensity_pos`,
     `integral_betaCondDensity_eq_one`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Sections 3.1–3.3 (lines 836–1195).

## Formalization Notes

None for the results formalized here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Kronecker NNReal Topology

/-! ### 1. Product-Kernel Structure and Fast Factorizations (Section 3.1) -/

section ProductKernelFactorization

/-- Product kernel `k((x, y), (x', y')) = kX x x' * kY y y'` on `𝒳 × 𝒰` (Section 3.1). -/
def productKernel {𝒳 𝒰 : Type*} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ) :
    (𝒳 × 𝒰) → (𝒳 × 𝒰) → ℝ :=
  RKHS.prodKernel kX kY

/-- Unfolding formula for `productKernel`. -/
theorem productKernel_def {𝒳 𝒰 : Type*} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ) :
    productKernel kX kY = RKHS.prodKernel kX kY := by rfl

/-- Evaluation of `productKernel`. -/
@[simp, grind =]
theorem productKernel_apply {𝒳 𝒰 : Type*} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (p q : 𝒳 × 𝒰) : productKernel kX kY p q = kX p.1 q.1 * kY p.2 q.2 :=
  RKHS.prodKernel_apply kX kY p q

/-- If `kX` and `kY` are positive-semidefinite kernels, so is `productKernel kX kY`. -/
theorem productKernel_isPsdKernel {𝒳 𝒰 : Type*} {kX : 𝒳 → 𝒳 → ℝ} {kY : 𝒰 → 𝒰 → ℝ}
    (hkX : RKHS.IsPsdKernel kX) (hkY : RKHS.IsPsdKernel kY) :
    RKHS.IsPsdKernel (productKernel kX kY) :=
  hkX.prod hkY

/-- If `kX` and `kY` are strictly positive-definite kernels, so is `productKernel kX kY`. -/
theorem productKernel_isStrictPdKernel {𝒳 𝒰 : Type*} {kX : 𝒳 → 𝒳 → ℝ} {kY : 𝒰 → 𝒰 → ℝ}
    (hkX : RKHS.IsStrictPdKernel kX) (hkY : RKHS.IsStrictPdKernel kY) :
    RKHS.IsStrictPdKernel (productKernel kX kY) :=
  hkX.prod hkY

private lemma sum_fin_mul {M : Type*} [AddCommMonoid M] {n nU : ℕ}
    (φ : Fin n → Fin nU → M) :
    ∑ l : Fin (n * nU), φ (productGridRow l) (productGridCol l) =
      ∑ i : Fin n, ∑ j : Fin nU, φ i j := by
  by_cases hnU : nU = 0
  · subst hnU
    simp
  · have hnU_pos : 0 < nU := Nat.pos_of_ne_zero hnU
    let e : Fin n × Fin nU ≃ Fin (n * nU) :=
      { toFun := fun p ↦ ⟨p.1.1 * nU + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
        invFun := fun k ↦ (productGridRow k, productGridCol k)
        left_inv := fun ⟨a, b⟩ ↦ by
          ext
          · simp [mul_comm a.1 nU, Nat.mul_add_div hnU_pos, Nat.div_eq_of_lt b.2]
          · simp [mul_comm a.1 nU, Nat.mod_eq_of_lt b.2]
        right_inv := fun k ↦ by
          ext
          dsimp
          rw [coe_productGridRow, coe_productGridCol, mul_comm (k.1 / nU) nU]
          exact Nat.div_add_mod k.1 nU }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have he1 : productGridRow (e p) = p.1 := by
      ext
      simp [e, mul_comm p.1.1 nU, Nat.mul_add_div hnU_pos, Nat.div_eq_of_lt p.2.2]
    have he2 : productGridCol (e p) = p.2 := by
      ext
      simp [e, mul_comm p.1.1 nU, Nat.mod_eq_of_lt p.2.2]
    rw [he1, he2]

/-- Flattened product-grid Gram matrix identity: the Gram matrix of `productKernel kX kY` on
`productGridSample xSample uSample` is the submatrix pullback of the Kronecker product
`gramMatrix kX xSample ⊗ₖ gramMatrix kY uSample` along `(productGridRow, productGridCol)`. -/
theorem productGrid_gramMatrix_eq_kronecker {𝒳 𝒰 : Type*} {n nU : ℕ}
    (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ) (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰) :
    RKHS.gramMatrix (productKernel kX kY) (productGridSample xSample uSample) =
      (RKHS.gramMatrix kX xSample ⊗ₖ RKHS.gramMatrix kY uSample).submatrix
        (fun k ↦ (productGridRow k, productGridCol k))
        (fun l ↦ (productGridRow l, productGridCol l)) := by
  ext k l
  simp [Matrix.kroneckerMap_apply]

/-- Fast product-kernel matrix multiplication identity (`paper_CDE.tex`, Section 3.1):
for a symmetric output kernel `kY`, multiplying the flattened `n * nU` Gram matrix `K` by `fVec`
equals `(K_X * F * K_U)` at `(productGridRow k, productGridCol k)`. -/
theorem productKernel_mulVec_eq_matrixMul {𝒳 𝒰 : Type*} {n nU : ℕ}
    (kX : 𝒳 → 𝒳 → ℝ) {kY : 𝒰 → 𝒰 → ℝ} (hkY : ∀ u u' : 𝒰, kY u u' = kY u' u)
    (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰) (f : 𝒳 × 𝒰 → ℝ) (k : Fin (n * nU)) :
    let K : Matrix (Fin (n * nU)) (Fin (n * nU)) ℝ :=
      Matrix.of fun a b : Fin (n * nU) ↦
        RKHS.prodKernel kX kY (productGridSample xSample uSample a)
          (productGridSample xSample uSample b)
    let K_X := RKHS.gramMatrix kX xSample
    let K_U := RKHS.gramMatrix kY uSample
    let F : Matrix (Fin n) (Fin nU) ℝ := Matrix.of fun i j ↦ f (xSample i, uSample j)
    let fVec : Fin (n * nU) → ℝ := fun l ↦ f (productGridSample xSample uSample l)
    (K *ᵥ fVec) k = (K_X * F * K_U) (productGridRow k) (productGridCol k) := by
  intro K K_X K_U F fVec
  simp only [Matrix.mulVec, dotProduct, K, fVec, Matrix.of_apply, RKHS.prodKernel_apply,
    productGridSample_apply]
  rw [sum_fin_mul (fun i j ↦
    (kX (xSample (productGridRow k)) (xSample i) *
      kY (uSample (productGridCol k)) (uSample j)) * f (xSample i, uSample j))]
  simp only [Matrix.mul_apply, K_X, K_U, F, RKHS.gramMatrix_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hkY (uSample j) (uSample (productGridCol k))]
  ring

/-- Population integral-operator factorization (`L = L_X ∘ L_U`, Section 3.1): for independent
`(X, U) ~ μX.prod μU` and bounded measurable `kX x`, `kY y`, `f`,
`E[kX(x, X) kY(y, U) f(X, U)] = E[kX(x, X) E[kY(y, U) f(X, U) | X]]`. -/
theorem integral_prod_productKernel_eq {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {μX : Measure 𝒳} {μU : Measure 𝒰} [IsProbabilityMeasure μX] [IsProbabilityMeasure μU]
    {kX : 𝒳 → 𝒳 → ℝ} {kY : 𝒰 → 𝒰 → ℝ} {f : 𝒳 × 𝒰 → ℝ} {x : 𝒳} {y : 𝒰}
    {CX CY Cf : ℝ}
    (hkX_meas : AEStronglyMeasurable (kX x) μX) (hkX_bd : ∀ x', |kX x x'| ≤ CX)
    (hkY_meas : AEStronglyMeasurable (kY y) μU) (hkY_bd : ∀ u', |kY y u'| ≤ CY)
    (hf_meas : AEStronglyMeasurable f (μX.prod μU)) (hf_bd : ∀ p, |f p| ≤ Cf) :
    ∫ p : 𝒳 × 𝒰, (kX x p.1 * kY y p.2) * f p ∂(μX.prod μU) =
      ∫ x', kX x x' * (∫ u', kY y u' * f (x', u') ∂μU) ∂μX := by
  have hmeas : AEStronglyMeasurable (fun p : 𝒳 × 𝒰 ↦ (kX x p.1 * kY y p.2) * f p)
      (μX.prod μU) := ((hkX_meas.comp_fst).mul (hkY_meas.comp_snd)).mul hf_meas
  have hint : Integrable (fun p : 𝒳 × 𝒰 ↦ (kX x p.1 * kY y p.2) * f p) (μX.prod μU) := by
    refine Integrable.of_bound hmeas (|CX| * |CY| * |Cf|)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |kX x p.1| ≤ |CX| := (hkX_bd p.1).trans (le_abs_self CX)
    have h2 : |kY y p.2| ≤ |CY| := (hkY_bd p.2).trans (le_abs_self CY)
    have h3 : |f p| ≤ |Cf| := (hf_bd p).trans (le_abs_self Cf)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) h3
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  simp_rw [mul_assoc]
  exact integral_const_mul (kX x x') (fun u' ↦ kY y u' * f (x', u'))

/-- Discrete empirical factorization corresponding to `L = L_X ∘ L_U`. -/
theorem sum_productKernel_eq {𝒳 𝒰 : Type*} {n nU : ℕ}
    (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (uSample : Fin nU → 𝒰) (f : 𝒳 × 𝒰 → ℝ) (x : 𝒳) (y : 𝒰) :
    ∑ i : Fin n, ∑ j : Fin nU, (kX x (xSample i) * kY y (uSample j)) * f (xSample i, uSample j) =
      ∑ i : Fin n,
        kX x (xSample i) * (∑ j : Fin nU, kY y (uSample j) * f (xSample i, uSample j)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ProductKernelFactorization

/-! ### 2. Competing Kernel CDEs and KMD Limit (Section 3.2) -/

section KernelCDECompetitors

/-- First-stage weights `w(x) = (K_X + n λ₁ I_n)⁻¹ K_{x, X}` used in CDO and KMD
(`paper_CDE.tex`, lines 883, 894–896). -/
def cdoFirstWeights {𝒳 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (xSample : Fin n → 𝒳)
    (lam1 : ℝ) (x : 𝒳) : Fin n → ℝ :=
  (RKHS.gramMatrix kX xSample + ((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
    (fun i ↦ kX x (xSample i))

/-- Unfolding formula for `cdoFirstWeights`. -/
theorem cdoFirstWeights_def {𝒳 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (xSample : Fin n → 𝒳)
    (lam1 : ℝ) (x : 𝒳) :
    cdoFirstWeights kX xSample lam1 x =
      (RKHS.gramMatrix kX xSample + ((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (fun i ↦ kX x (xSample i)) := by rfl

/-- Coordinate evaluation of `cdoFirstWeights`. -/
@[simp, grind =]
theorem cdoFirstWeights_apply {𝒳 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (xSample : Fin n → 𝒳)
    (lam1 : ℝ) (x : 𝒳) (i : Fin n) :
    cdoFirstWeights kX xSample lam1 x i =
      ((RKHS.gramMatrix kX xSample + ((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        (fun l ↦ kX x (xSample l))) i := by rfl

/-- Second-stage CDO weights `w̃(x) = n_u⁻² (K_U + λ₂ I_{n_u})⁻² K_{U, Y} w(x)`
(`paper_CDE.tex`, line 883). -/
def cdoWeights {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) (x : 𝒳) : Fin nU → ℝ :=
  (nU : ℝ) ^ (-2 : ℤ) •
    (((RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)) ^ 2)⁻¹ *ᵥ
      (Matrix.of (fun j i ↦ kY (uSample j) (ySample i)) *ᵥ
        cdoFirstWeights kX xSample lam1 x))

/-- Unfolding formula for `cdoWeights`. -/
theorem cdoWeights_def {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) (x : 𝒳) :
    cdoWeights kX kY xSample ySample uSample lam1 lam2 x =
      (nU : ℝ) ^ (-2 : ℤ) •
        (((RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)) ^ 2)⁻¹ *ᵥ
          (Matrix.of (fun j i ↦ kY (uSample j) (ySample i)) *ᵥ
            cdoFirstWeights kX xSample lam1 x)) := by rfl

/-- Coordinate evaluation of `cdoWeights`. -/
@[simp, grind =]
theorem cdoWeights_apply {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) (x : 𝒳) (j : Fin nU) :
    cdoWeights kX kY xSample ySample uSample lam1 lam2 x j =
      ((nU : ℝ) ^ (-2 : ℤ) •
        (((RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)) ^ 2)⁻¹ *ᵥ
          (Matrix.of (fun r i ↦ kY (uSample r) (ySample i)) *ᵥ
            cdoFirstWeights kX xSample lam1 x))) j := by rfl

/-- Conditional density operator (CDO) estimator
`f̂_CDO(x, y) = ∑ j, w̃_j(x) kY(y, u_j)` (`paper_CDE.tex`, line 881). -/
def cdoEstimator {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) (x : 𝒳) (y : 𝒰) : ℝ :=
  ∑ j : Fin nU, cdoWeights kX kY xSample ySample uSample lam1 lam2 x j * kY y (uSample j)

/-- Unfolding formula for `cdoEstimator`. -/
theorem cdoEstimator_def {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) :
    cdoEstimator kX kY xSample ySample uSample lam1 lam2 = fun x y ↦
      ∑ j : Fin nU,
        cdoWeights kX kY xSample ySample uSample lam1 lam2 x j * kY y (uSample j) := by rfl

/-- Pointwise evaluation of `cdoEstimator`. -/
@[simp, grind =]
theorem cdoEstimator_apply {𝒳 𝒰 : Type*} {n nU : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (uSample : Fin nU → 𝒰)
    (lam1 lam2 : ℝ) (x : 𝒳) (y : 𝒰) :
    cdoEstimator kX kY xSample ySample uSample lam1 lam2 x y =
      ∑ j : Fin nU,
        cdoWeights kX kY xSample ySample uSample lam1 lam2 x j * kY y (uSample j) := by rfl

/-- Strict positive definiteness (hence invertibility) of the first-stage CDO/KMD regularized Gram
matrix `K_X + n λ₁ I_n` when `kX` is PSD, `0 < n`, and `0 < λ₁`. -/
theorem cdo_firstMatrix_posDef {𝒳 : Type*} {n : ℕ} {kX : 𝒳 → 𝒳 → ℝ}
    (hkX : RKHS.IsPsdKernel kX) (xSample : Fin n → 𝒳) (hn : 0 < n) {lam1 : ℝ} (hlam1 : 0 < lam1) :
    (RKHS.gramMatrix kX xSample + ((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hpsd := hkX.posSemidef_gramMatrix xSample
  have hreg : (((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos (Nat.cast_pos.mpr hn) hlam1)
  exact Matrix.PosDef.posSemidef_add hpsd hreg

/-- Strict positive definiteness of `K_U + λ₂ I_{n_u}` when `kY` is PSD and `0 < λ₂`. -/
theorem cdo_secondBaseMatrix_posDef {𝒰 : Type*} {nU : ℕ} {kY : 𝒰 → 𝒰 → ℝ}
    (hkY : RKHS.IsPsdKernel kY) (uSample : Fin nU → 𝒰) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    (RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)).PosDef := by
  have hpsd := hkY.posSemidef_gramMatrix uSample
  have hreg : (lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hlam2
  exact Matrix.PosDef.posSemidef_add hpsd hreg

/-- Strict positive definiteness (hence invertibility) of the squared second-stage CDO matrix
`(K_U + λ₂ I_{n_u}) ^ 2` when `kY` is PSD and `0 < λ₂`. -/
theorem cdo_secondMatrix_posDef {𝒰 : Type*} {nU : ℕ} {kY : 𝒰 → 𝒰 → ℝ}
    (hkY : RKHS.IsPsdKernel kY) (uSample : Fin nU → 𝒰) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    ((RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)) ^ 2).PosDef := by
  have hU := cdo_secondBaseMatrix_posDef hkY uSample hlam2
  set A := RKHS.gramMatrix kY uSample + lam2 • (1 : Matrix (Fin nU) (Fin nU) ℝ)
  have hsq : A ^ 2 = Aᴴ * A := by
    rw [sq, hU.isHermitian.eq]
  rw [hsq]
  exact Matrix.PosDef.conjTranspose_mul_self A hU.mulVec_injective

/-- Linear-system satisfaction for `cdoFirstWeights`:
`(K_X + n λ₁ I_n) *ᵥ cdoFirstWeights kX xSample lam1 x = (kX x (xSample ·))`. -/
theorem cdoFirstWeights_linear_system {𝒳 : Type*} {n : ℕ} {kX : 𝒳 → 𝒳 → ℝ}
    (hkX : RKHS.IsPsdKernel kX) (xSample : Fin n → 𝒳) (hn : 0 < n) {lam1 : ℝ}
    (hlam1 : 0 < lam1) (x : 𝒳) :
    (RKHS.gramMatrix kX xSample + ((n : ℝ) * lam1) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      cdoFirstWeights kX xSample lam1 x = fun i ↦ kX x (xSample i) := by
  have hpd := cdo_firstMatrix_posDef hkX xSample hn hlam1
  rw [cdoFirstWeights_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hpd.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Kernel mean density (KMD) estimator `f̂_KMD(x, y) = ∑ i, w_i(x) kY(y, y_i)`
(`paper_CDE.tex`, line 894). -/
def kmdEstimator {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (lam1 : ℝ) (x : 𝒳) (y : 𝒰) : ℝ :=
  ∑ i : Fin n, cdoFirstWeights kX xSample lam1 x i * kY y (ySample i)

/-- Unfolding formula for `kmdEstimator`. -/
theorem kmdEstimator_def {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (lam1 : ℝ) :
    kmdEstimator kX kY xSample ySample lam1 = fun x y ↦
      ∑ i : Fin n, cdoFirstWeights kX xSample lam1 x i * kY y (ySample i) := by rfl

/-- Pointwise evaluation of `kmdEstimator`. -/
@[simp, grind =]
theorem kmdEstimator_apply {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (lam1 : ℝ) (x : 𝒳) (y : 𝒰) :
    kmdEstimator kX kY xSample ySample lam1 x y =
      ∑ i : Fin n, cdoFirstWeights kX xSample lam1 x i * kY y (ySample i) := by rfl

/-- Normalized 1D Gaussian output kernel
`k_Y(y, y') = (h_Y √(2π))⁻¹ exp(-|y - y'|² / (2 h_Y²))` (`paper_CDE.tex`, line 961). -/
def gaussianOutputKernel (hY y y' : ℝ) : ℝ :=
  (hY * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|y - y'| ^ 2 / (2 * hY ^ 2))

/-- Unfolding formula for `gaussianOutputKernel`. -/
theorem gaussianOutputKernel_def (hY : ℝ) :
    gaussianOutputKernel hY = fun y y' ↦
      (hY * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|y - y'| ^ 2 / (2 * hY ^ 2)) := by rfl

/-- Pointwise evaluation of `gaussianOutputKernel`. -/
@[simp, grind =]
theorem gaussianOutputKernel_apply (hY y y' : ℝ) :
    gaussianOutputKernel hY y y' =
      (hY * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-|y - y'| ^ 2 / (2 * hY ^ 2)) := by rfl

/-- Symmetry of `gaussianOutputKernel`. -/
theorem gaussianOutputKernel_symm (hY y y' : ℝ) :
    gaussianOutputKernel hY y y' = gaussianOutputKernel hY y' y := by
  simp [gaussianOutputKernel_apply, abs_sub_comm]

/-- Identification of `gaussianOutputKernel hY y y'` with `ProbabilityTheory.gaussianPDFReal`
at mean `y'` and variance `hY ^ 2` for `0 < hY`. -/
theorem gaussianOutputKernel_eq_gaussianPDFReal {hY : ℝ} (hhY : 0 < hY) (y y' : ℝ) :
    gaussianOutputKernel hY y y' =
      ProbabilityTheory.gaussianPDFReal y' ⟨hY ^ 2, sq_nonneg hY⟩ y := by
  let v : ℝ≥0 := ⟨hY ^ 2, sq_nonneg hY⟩
  have hv : (v : ℝ) = hY ^ 2 := rfl
  change gaussianOutputKernel hY y y' = ProbabilityTheory.gaussianPDFReal y' v y
  rw [gaussianOutputKernel_apply, ProbabilityTheory.gaussianPDFReal_def y' v, hv]
  have hsqrt : Real.sqrt (2 * Real.pi * (hY ^ 2)) = hY * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi) (hY ^ 2), Real.sqrt_mul (sq_nonneg hY), Real.sqrt_sq hhY.le]
  rw [hsqrt, sq_abs]

/-- Strict positivity of `gaussianOutputKernel` for `0 < hY`. -/
theorem gaussianOutputKernel_pos {hY : ℝ} (hhY : 0 < hY) (y y' : ℝ) :
    0 < gaussianOutputKernel hY y y' := by
  rw [gaussianOutputKernel_eq_gaussianPDFReal hhY]
  exact ProbabilityTheory.gaussianPDFReal_pos y' ⟨hY ^ 2, sq_nonneg hY⟩ y
    (ne_of_gt (Subtype.mk_lt_mk.mpr (sq_pos_of_pos hhY)))

/-- `gaussianOutputKernel hY · y'` integrates to `1` over `ℝ` for `0 < hY`. -/
theorem integral_gaussianOutputKernel_eq_one {hY : ℝ} (hhY : 0 < hY) (y' : ℝ) :
    ∫ y, gaussianOutputKernel hY y y' = 1 := by
  simp_rw [gaussianOutputKernel_eq_gaussianPDFReal hhY _ y']
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one y'
    (ne_of_gt (Subtype.mk_lt_mk.mpr (sq_pos_of_pos hhY)))

/-- Strict positive definiteness of `gaussianOutputKernel hY` for `0 < hY`. -/
theorem isStrictPdKernel_gaussianOutputKernel {hY : ℝ} (hhY : 0 < hY) :
    RKHS.IsStrictPdKernel (gaussianOutputKernel hY) := by
  let φ : Unit → ℝ := fun _ ↦ (2 * hY ^ 2)⁻¹
  have hφ : ∀ j : Unit, 0 < φ j := fun _ ↦ inv_pos.mpr (by positivity)
  have hrbf : Matrix.IsStrictlyPosDef (ProbabilityTheory.gaussianRBFKernel φ) :=
    ProbabilityTheory.isStrictlyPosDef_gaussianRBFKernel hφ
  have hinj : Function.Injective (fun y : ℝ ↦ (fun _ : Unit ↦ y)) :=
    fun _ _ h ↦ congrFun h ()
  have hcomp : Matrix.IsStrictlyPosDef
      (fun y y' : ℝ ↦ ProbabilityTheory.gaussianRBFKernel φ (fun _ ↦ y) (fun _ ↦ y')) :=
    hrbf.comp_injective hinj
  have hc : 0 < (hY * Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (mul_pos hhY (Real.sqrt_pos.mpr (by positivity)))
  have hstrict : Matrix.IsStrictlyPosDef (gaussianOutputKernel hY) := by
    have hsmul := hcomp.const_mul_of_pos hc
    have heq : (fun y y' : ℝ ↦
        (hY * Real.sqrt (2 * Real.pi))⁻¹ *
          ProbabilityTheory.gaussianRBFKernel φ (fun _ ↦ y) (fun _ ↦ y')) =
        gaussianOutputKernel hY := by
      ext y y'
      rw [ProbabilityTheory.gaussianRBFKernel_def, gaussianOutputKernel_apply, Fintype.sum_unique]
      dsimp only [φ]
      congr 2
      rw [sq_abs]
      ring
    exact heq ▸ hsmul
  exact RKHS.isStrictPdKernel_iff.mpr ⟨gaussianOutputKernel_symm hY, fun T z hz ↦ by
    simpa [RKHS.gramMatrix_def] using hstrict.posDef_submatrix hz⟩

/-- Positive semidefiniteness of `gaussianOutputKernel hY` for `0 ≤ hY`. -/
theorem isPsdKernel_gaussianOutputKernel {hY : ℝ} (hhY : 0 ≤ hY) :
    RKHS.IsPsdKernel (gaussianOutputKernel hY) := by
  rcases eq_or_lt_of_le hhY with rfl | hpos
  · refine RKHS.isPsdKernel_iff.mpr ⟨gaussianOutputKernel_symm 0, fun T z ↦ ?_⟩
    have hzero : RKHS.gramMatrix (gaussianOutputKernel 0) z = 0 := by
      ext i j
      simp [gaussianOutputKernel_apply]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · exact (isStrictPdKernel_gaussianOutputKernel hpos).isPsdKernel

/-- Gaussian approximate-identity limit for `L_U` (`paper_CDE.tex`, line 899):
for continuous `f, qU : ℝ → ℝ` whose product has polynomial growth,
`∫ u, gaussianOutputKernel hY y u * (f u * qU u) → f y * qU y` as `hY → 0⁺`. -/
theorem tendsto_gaussianLU_zero {f qU : ℝ → ℝ} (hf : Continuous f) (hqU : Continuous qU)
    (hgrowth : ProbabilityTheory.HasPolyGrowth (fun u ↦ f u * qU u)) (y : ℝ) :
    Filter.Tendsto (fun hY : ℝ ↦ ∫ u, gaussianOutputKernel hY y u * (f u * qU u))
      (𝓝[>] (0 : ℝ)) (𝓝 (f y * qU y)) := by
  have hsq : Filter.Tendsto (fun hY : ℝ ↦ hY ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (fun hY : ℝ ↦ hY ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto
      rw [sq, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun hY hhY ↦ sq_pos_of_pos hhY
  have hconv : Filter.Tendsto
      (fun hY : ℝ ↦ ProbabilityTheory.gaussianConv (fun u ↦ f u * qU u) y (hY ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (f y * qU y)) :=
    (ProbabilityTheory.tendsto_gaussianConv_zero (hf.mul hqU) hgrowth y).comp hsq
  refine hconv.congr' (eventually_nhdsWithin_of_forall fun hY hhY ↦ ?_)
  have hhY_pos : 0 < hY := Set.mem_Ioi.mp hhY
  rw [ProbabilityTheory.gaussianConv_eq_integral_gaussianPDFReal (sq_pos_of_pos hhY_pos)
    (fun u ↦ f u * qU u) y (hf.mul hqU)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hker : gaussianOutputKernel hY y u =
      ProbabilityTheory.gaussianPDFReal y ⟨hY ^ 2, (sq_pos_of_pos hhY_pos).le⟩ u := by
    rw [gaussianOutputKernel_symm hY y u]
    exact gaussianOutputKernel_eq_gaussianPDFReal hhY_pos u y
  rw [hker, mul_comm]

/-- `L_U⁻¹` approximate-identity limit for KMD (`paper_CDE.tex`, lines 900–906):
when `qU y ≠ 0`, dividing the Gaussian convolution integral by `qU y` recovers `f y` as `hY → 0⁺`.
-/
theorem tendsto_gaussianLU_div_zero {f qU : ℝ → ℝ} (hf : Continuous f) (hqU : Continuous qU)
    (hgrowth : ProbabilityTheory.HasPolyGrowth (fun u ↦ f u * qU u)) {y : ℝ}
    (hqy : qU y ≠ 0) :
    Filter.Tendsto (fun hY : ℝ ↦ (∫ u, gaussianOutputKernel hY y u * (f u * qU u)) / qU y)
      (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  have hdiv := (tendsto_gaussianLU_zero hf hqU hgrowth y).div_const (qU y)
  simpa [mul_div_cancel_right₀ _ hqy] using hdiv

/-- Convergence of the normalized KMD right-hand side `g hY y / qU y → f y` as `hY → 0⁺` when
`g hY y → f y * qU y` and `qU y ≠ 0` (`paper_CDE.tex`, lines 904–906). -/
theorem tendsto_kmd_div_zero {g : ℝ → ℝ → ℝ} {f qU : ℝ → ℝ} {y : ℝ}
    (hg : Filter.Tendsto (fun hY : ℝ ↦ g hY y) (𝓝[>] (0 : ℝ)) (𝓝 (f y * qU y)))
    (hqy : qU y ≠ 0) :
    Filter.Tendsto (fun hY : ℝ ↦ g hY y / qU y) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  simpa [mul_div_cancel_right₀ _ hqy] using hg.div_const (qU y)

/-- Nadaraya–Watson conditional density estimator (`paper_CDE.tex`, line 911):
`f̂_NW(x, y) = ∑ i, (kX(x, x_i) / ∑ j, kX(x, x_j)) * kY(y, y_i)`. -/
def nwConditionalDensity {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (x : 𝒳) (y : 𝒰) : ℝ :=
  ∑ i : Fin n, (kX x (xSample i) / ∑ j : Fin n, kX x (xSample j)) * kY y (ySample i)

/-- Unfolding formula for `nwConditionalDensity`. -/
theorem nwConditionalDensity_def {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) :
    nwConditionalDensity kX kY xSample ySample = fun x y ↦
      ∑ i : Fin n, (kX x (xSample i) / ∑ j : Fin n, kX x (xSample j)) * kY y (ySample i) := by
  rfl

/-- Pointwise evaluation of `nwConditionalDensity`. -/
@[simp, grind =]
theorem nwConditionalDensity_apply {𝒳 𝒰 : Type*} {n : ℕ} (kX : 𝒳 → 𝒳 → ℝ) (kY : 𝒰 → 𝒰 → ℝ)
    (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰) (x : 𝒳) (y : 𝒰) :
    nwConditionalDensity kX kY xSample ySample x y =
      ∑ i : Fin n, (kX x (xSample i) / ∑ j : Fin n, kX x (xSample j)) * kY y (ySample i) := by
  rfl

/-- Nonnegativity of `nwConditionalDensity` whenever `kX` and `kY` are nonnegative at the sample
points (`paper_CDE.tex`, line 918). -/
theorem nwConditionalDensity_nonneg {𝒳 𝒰 : Type*} {n : ℕ} {kX : 𝒳 → 𝒳 → ℝ} {kY : 𝒰 → 𝒰 → ℝ}
    {xSample : Fin n → 𝒳} {ySample : Fin n → 𝒰} {x : 𝒳} {y : 𝒰}
    (hkX : ∀ i : Fin n, 0 ≤ kX x (xSample i)) (hkY : ∀ i : Fin n, 0 ≤ kY y (ySample i)) :
    0 ≤ nwConditionalDensity kX kY xSample ySample x y := by
  rw [nwConditionalDensity_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hkY i)
  exact div_nonneg (hkX i) (Finset.sum_nonneg fun j _ ↦ hkX j)

/-- Unit-integral property of `nwConditionalDensity` whenever `∑ j, kX x (xSample j) > 0` and each
fiber `y ↦ kY y (ySample i)` is integrable with integral `1` (`paper_CDE.tex`, line 918). -/
theorem integral_nwConditionalDensity_eq_one {𝒳 𝒰 : Type*} [MeasurableSpace 𝒰] {μY : Measure 𝒰}
    {n : ℕ} {kX : 𝒳 → 𝒳 → ℝ} {kY : 𝒰 → 𝒰 → ℝ} (xSample : Fin n → 𝒳) (ySample : Fin n → 𝒰)
    {x : 𝒳} (hsum : 0 < ∑ j : Fin n, kX x (xSample j))
    (hkY_int : ∀ i : Fin n, Integrable (fun y ↦ kY y (ySample i)) μY)
    (hkY_one : ∀ i : Fin n, ∫ y, kY y (ySample i) ∂μY = 1) :
    ∫ y, nwConditionalDensity kX kY xSample ySample x y ∂μY = 1 := by
  simp_rw [nwConditionalDensity_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hkY_int i).const_mul _]
  simp_rw [integral_const_mul, hkY_one, mul_one, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- ReLU projection density normalization `max (f x y) 0 / ∫ y', max (f x y') 0`
(`paper_CDE.tex`, line 918). -/
def projDensity {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) (x : 𝒵) (y : ℝ) : ℝ :=
  max (f x y) 0 / ∫ y', max (f x y') 0

/-- Unfolding formula for `projDensity`. -/
theorem projDensity_def {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) :
    projDensity f = fun x y ↦ max (f x y) 0 / ∫ y', max (f x y') 0 := by rfl

/-- Pointwise evaluation of `projDensity`. -/
@[simp, grind =]
theorem projDensity_apply {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) (x : 𝒵) (y : ℝ) :
    projDensity f x y = max (f x y) 0 / ∫ y', max (f x y') 0 := by rfl

/-- Everywhere nonnegativity of `projDensity`. -/
theorem projDensity_nonneg {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) (x : 𝒵) (y : ℝ) :
    0 ≤ projDensity f x y := by
  rw [projDensity_apply]
  exact div_nonneg (le_max_right _ _) (integral_nonneg fun _ ↦ le_max_right _ _)

/-- Integrability of `projDensity f x` when `y ↦ max (f x y) 0` is integrable. -/
theorem integrable_projDensity {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) (x : 𝒵)
    (hint : Integrable (fun y ↦ max (f x y) 0)) : Integrable (projDensity f x) := by
  simpa [projDensity_def] using hint.div_const (∫ y', max (f x y') 0)

/-- Unit-integral normalization of `projDensity f x` when `0 < ∫ y', max (f x y') 0`. -/
theorem integral_projDensity_eq_one {𝒵 : Type*} (f : 𝒵 → ℝ → ℝ) (x : 𝒵)
    (hpos : 0 < ∫ y', max (f x y') 0) : ∫ y, projDensity f x y = 1 := by
  simp_rw [projDensity_apply]
  rw [integral_div, div_self hpos.ne']

/-- Agreement of `projDensity` on `ℝ → ℝ → ℝ` with `ProbabilityTheory.condPDF` applied to the
positive part `max (f x y) 0` whenever `0 < ∫ y', max (f x y') 0`. -/
theorem projDensity_eq_condPDF (f : ℝ → ℝ → ℝ) (x y : ℝ)
    (hpos : 0 < ∫ y', max (f x y') 0) :
    projDensity f x y = ProbabilityTheory.condPDF (fun u v ↦ max (f u v) 0) x y := by
  have hint : Integrable (fun t ↦ max (f x t) 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos
  rw [projDensity_apply,
    ProbabilityTheory.condPDF_of_integrable_of_integral_ne_zero hint hpos.ne']

/-- Agreement of `projDensity` on `ℝ → ℝ → ℝ` with `ProbabilityTheory.regularizedCondDensity f`
whenever `f` is jointly measurable and `0 < ∫ y', max (f x y') 0`. -/
theorem projDensity_eq_regularizedCondDensity (f : ℝ → ℝ → ℝ)
    (hg : Measurable (Function.uncurry f)) {x : ℝ} (hpos : 0 < ∫ y', max (f x y') 0) (y : ℝ) :
    projDensity f x y = ProbabilityTheory.regularizedCondDensity f x y := by
  have hint : Integrable (fun t ↦ max (f x t) 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos
  rw [projDensity_apply,
    ProbabilityTheory.regularizedCondDensity_of_measurable_of_integrable_of_pos hg hint hpos]

end KernelCDECompetitors

/-! ### 3. Gaussian Input Kernel and Synthetic Models (Section 3.3) -/

section SyntheticModels

/-- Anisotropic Gaussian input kernel `k_X(x, x') = exp(-(1 / 2) ∑ j, (x_j - x'_j)² / h_j²)`
(`paper_CDE.tex`, line 957). -/
def gaussianInputKernel {d : ℕ} (h : Fin d → ℝ) (x x' : Fin d → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j - x' j) ^ 2 / (h j) ^ 2)

/-- Unfolding formula for `gaussianInputKernel`. -/
theorem gaussianInputKernel_def {d : ℕ} (h : Fin d → ℝ) :
    gaussianInputKernel h = fun x x' ↦
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j - x' j) ^ 2 / (h j) ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianInputKernel`. -/
@[simp, grind =]
theorem gaussianInputKernel_apply {d : ℕ} (h x x' : Fin d → ℝ) :
    gaussianInputKernel h x x' =
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j - x' j) ^ 2 / (h j) ^ 2) := by rfl

/-- Symmetry of `gaussianInputKernel`. -/
theorem gaussianInputKernel_symm {d : ℕ} (h x x' : Fin d → ℝ) :
    gaussianInputKernel h x x' = gaussianInputKernel h x' x := by
  simp only [gaussianInputKernel_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_sq_comm]

/-- Identification of `gaussianInputKernel h` with `ProbabilityTheory.gaussianRBFKernel` at
inverse-squared-lengthscale weights `j ↦ (2 * (h j) ^ 2)⁻¹`. -/
theorem gaussianInputKernel_eq_gaussianRBFKernel {d : ℕ} (h x x' : Fin d → ℝ) :
    gaussianInputKernel h x x' =
      ProbabilityTheory.gaussianRBFKernel (fun j ↦ (2 * (h j) ^ 2)⁻¹) x x' := by
  rw [gaussianInputKernel_apply, ProbabilityTheory.gaussianRBFKernel_def, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv, div_eq_mul_inv]
  ring

/-- Positive semidefiniteness of `gaussianInputKernel h` for arbitrary bandwidths `h`. -/
theorem isPsdKernel_gaussianInputKernel {d : ℕ} (h : Fin d → ℝ) :
    RKHS.IsPsdKernel (gaussianInputKernel h) := by
  refine RKHS.isPsdKernel_iff.mpr ⟨gaussianInputKernel_symm h, fun T z ↦ ?_⟩
  have hpsd := ProbabilityTheory.posSemidef_gaussianRBFKernel
    (ι := Fin d) (φ := fun j ↦ (2 * (h j) ^ 2)⁻¹) (fun j ↦ by positivity)
  have heq : RKHS.gramMatrix (gaussianInputKernel h) z =
      (Matrix.of (ProbabilityTheory.gaussianRBFKernel
        (fun j : Fin d ↦ (2 * (h j) ^ 2)⁻¹))).submatrix z z := by
    ext i j
    simp only [RKHS.gramMatrix_apply, Matrix.submatrix_apply, Matrix.of_apply,
      gaussianInputKernel_eq_gaussianRBFKernel]
  rw [heq]
  exact hpsd.submatrix z

/-- Strict positive definiteness of `gaussianInputKernel h` whenever `∀ j, 0 < h j`. -/
theorem isStrictPdKernel_gaussianInputKernel {d : ℕ} {h : Fin d → ℝ} (hh : ∀ j, 0 < h j) :
    RKHS.IsStrictPdKernel (gaussianInputKernel h) := by
  refine RKHS.isStrictPdKernel_iff.mpr ⟨gaussianInputKernel_symm h, fun T z hz ↦ ?_⟩
  have hpd := ProbabilityTheory.posDef_gaussianRBFKernel_submatrix
    (ι := Fin d) (φ := fun j ↦ (2 * (h j) ^ 2)⁻¹)
    (fun j ↦ inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos (hh j)))) hz
  have heq : RKHS.gramMatrix (gaussianInputKernel h) z =
      Matrix.of fun i j : Fin T ↦
        ProbabilityTheory.gaussianRBFKernel (fun r ↦ (2 * (h r) ^ 2)⁻¹) (z i) (z j) := by
    ext i j
    simp only [RKHS.gramMatrix_apply, Matrix.of_apply, gaussianInputKernel_eq_gaussianRBFKernel]
  rwa [heq]

/-- Strict positive definiteness of the Gaussian product kernel on `ℝᵈ × ℝ` for positive
bandwidths (`paper_CDE.tex`, Section 3.3). -/
theorem isStrictPdKernel_gaussianProductKernel {d : ℕ} {hX : Fin d → ℝ}
    (hhX : ∀ j, 0 < hX j) {hY : ℝ} (hhY : 0 < hY) :
    RKHS.IsStrictPdKernel
      (productKernel (gaussianInputKernel hX) (gaussianOutputKernel hY)) :=
  productKernel_isStrictPdKernel (isStrictPdKernel_gaussianInputKernel hhX)
    (isStrictPdKernel_gaussianOutputKernel hhY)

/-! #### 3.3.1 Mixture of Gaussians on a Circle -/

/-- `d`-dimensional isotropic unit-covariance Gaussian density `q_{𝒩(μ, I_d)}(x)`. -/
def isoGaussianPDF (d : ℕ) (μ x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, ProbabilityTheory.gaussianPDFReal (μ j) 1 (x j)

/-- Unfolding formula for `isoGaussianPDF`. -/
theorem isoGaussianPDF_def (d : ℕ) (μ : Fin d → ℝ) :
    isoGaussianPDF d μ = fun x ↦
      ∏ j : Fin d, ProbabilityTheory.gaussianPDFReal (μ j) 1 (x j) := by rfl

/-- Pointwise evaluation of `isoGaussianPDF`. -/
@[simp, grind =]
theorem isoGaussianPDF_apply (d : ℕ) (μ x : Fin d → ℝ) :
    isoGaussianPDF d μ x =
      ∏ j : Fin d, ProbabilityTheory.gaussianPDFReal (μ j) 1 (x j) := by rfl

/-- Strict positivity of `isoGaussianPDF`. -/
theorem isoGaussianPDF_pos (d : ℕ) (μ x : Fin d → ℝ) : 0 < isoGaussianPDF d μ x := by
  rw [isoGaussianPDF_apply]
  exact Finset.prod_pos fun j _ ↦
    ProbabilityTheory.gaussianPDFReal_pos (μ j) 1 (x j) one_ne_zero

/-- Integrability of `isoGaussianPDF d μ` on `Fin d → ℝ`. -/
theorem integrable_isoGaussianPDF (d : ℕ) (μ : Fin d → ℝ) :
    Integrable (isoGaussianPDF d μ) := by
  rw [isoGaussianPDF_def, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod
    (f := fun (j : Fin d) (t : ℝ) ↦ ProbabilityTheory.gaussianPDFReal (μ j) 1 t)
    fun j ↦ ProbabilityTheory.integrable_gaussianPDFReal (μ j) 1

/-- Unit integral of `isoGaussianPDF d μ` over `Fin d → ℝ`. -/
theorem integral_isoGaussianPDF_eq_one (d : ℕ) (μ : Fin d → ℝ) :
    ∫ x : Fin d → ℝ, isoGaussianPDF d μ x = 1 := by
  simp_rw [isoGaussianPDF_apply]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin d) (t : ℝ) ↦ ProbabilityTheory.gaussianPDFReal (μ j) 1 t)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (μ j) one_ne_zero

/-- Circle component mean `θ_i = (0_{d-1}, cos(2π (i + 1) / np))` in `ℝᵈ`
(`paper_CDE.tex`, line 1009). -/
def gaussianMixtureMeanX (d np : ℕ) (i : Fin np) : Fin d → ℝ :=
  fun j ↦ if j.1 + 1 = d then Real.cos (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ)) else 0

/-- Unfolding formula for `gaussianMixtureMeanX`. -/
theorem gaussianMixtureMeanX_def (d np : ℕ) (i : Fin np) :
    gaussianMixtureMeanX d np i = fun j ↦
      if j.1 + 1 = d then Real.cos (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ)) else 0 := by rfl

/-- Coordinate evaluation of `gaussianMixtureMeanX`. -/
@[simp, grind =]
theorem gaussianMixtureMeanX_apply (d np : ℕ) (i : Fin np) (j : Fin d) :
    gaussianMixtureMeanX d np i j =
      if j.1 + 1 = d then Real.cos (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ)) else 0 := by rfl

/-- Circle component mean `sin(2π (i + 1) / np)` in `ℝ` (`paper_CDE.tex`, line 1008). -/
def gaussianMixtureMeanY (np : ℕ) (i : Fin np) : ℝ :=
  Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ))

/-- Unfolding formula for `gaussianMixtureMeanY`. -/
theorem gaussianMixtureMeanY_def (np : ℕ) :
    gaussianMixtureMeanY np = fun i ↦
      Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ)) := by rfl

/-- Value of `gaussianMixtureMeanY`. -/
@[simp, grind =]
theorem gaussianMixtureMeanY_apply (np : ℕ) (i : Fin np) :
    gaussianMixtureMeanY np i =
      Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / (np : ℝ)) := by rfl

/-- Joint density of the equal-weight isotropic Gaussian mixture
(`paper_CDE.tex`, lines 1008–1012). -/
def gaussianMixtureJointDensity (d np : ℕ) (x : Fin d → ℝ) (y : ℝ) : ℝ :=
  (np : ℝ)⁻¹ * ∑ i : Fin np,
    isoGaussianPDF d (gaussianMixtureMeanX d np i) x *
      ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y

/-- Unfolding formula for `gaussianMixtureJointDensity`. -/
theorem gaussianMixtureJointDensity_def (d np : ℕ) :
    gaussianMixtureJointDensity d np = fun x y ↦
      (np : ℝ)⁻¹ * ∑ i : Fin np,
        isoGaussianPDF d (gaussianMixtureMeanX d np i) x *
          ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y := by rfl

/-- Pointwise evaluation of `gaussianMixtureJointDensity`. -/
@[simp, grind =]
theorem gaussianMixtureJointDensity_apply (d np : ℕ) (x : Fin d → ℝ) (y : ℝ) :
    gaussianMixtureJointDensity d np x y =
      (np : ℝ)⁻¹ * ∑ i : Fin np,
        isoGaussianPDF d (gaussianMixtureMeanX d np i) x *
          ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y := by rfl

/-- Marginal `X`-density of the Gaussian mixture (`paper_CDE.tex`, line 1011). -/
def gaussianMixtureMarginalX (d np : ℕ) (x : Fin d → ℝ) : ℝ :=
  (np : ℝ)⁻¹ * ∑ i : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np i) x

/-- Unfolding formula for `gaussianMixtureMarginalX`. -/
theorem gaussianMixtureMarginalX_def (d np : ℕ) :
    gaussianMixtureMarginalX d np = fun x ↦
      (np : ℝ)⁻¹ * ∑ i : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np i) x := by rfl

/-- Pointwise evaluation of `gaussianMixtureMarginalX`. -/
@[simp, grind =]
theorem gaussianMixtureMarginalX_apply (d np : ℕ) (x : Fin d → ℝ) :
    gaussianMixtureMarginalX d np x =
      (np : ℝ)⁻¹ * ∑ i : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np i) x := by rfl

/-- True conditional density `q_{Y|X=x}(y)` of the Gaussian circle mixture
(`paper_CDE.tex`, line 1011). -/
def gaussianMixtureCondDensity (d np : ℕ) (x : Fin d → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin np,
    (isoGaussianPDF d (gaussianMixtureMeanX d np i) x /
      ∑ j : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np j) x) *
        ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y

/-- Unfolding formula for `gaussianMixtureCondDensity`. -/
theorem gaussianMixtureCondDensity_def (d np : ℕ) :
    gaussianMixtureCondDensity d np = fun x y ↦
      ∑ i : Fin np,
        (isoGaussianPDF d (gaussianMixtureMeanX d np i) x /
          ∑ j : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np j) x) *
            ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y := by rfl

/-- Pointwise evaluation of `gaussianMixtureCondDensity`. -/
@[simp, grind =]
theorem gaussianMixtureCondDensity_apply (d np : ℕ) (x : Fin d → ℝ) (y : ℝ) :
    gaussianMixtureCondDensity d np x y =
      ∑ i : Fin np,
        (isoGaussianPDF d (gaussianMixtureMeanX d np i) x /
          ∑ j : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np j) x) *
            ProbabilityTheory.gaussianPDFReal (gaussianMixtureMeanY np i) 1 y := by rfl

/-- Bayes-ratio identity for the Gaussian circle mixture:
`gaussianMixtureCondDensity d np x y =`
`gaussianMixtureJointDensity d np x y / gaussianMixtureMarginalX d np x`. -/
theorem gaussianMixtureCondDensity_eq_div_marginal (d np : ℕ) (x : Fin d → ℝ) (y : ℝ) :
    gaussianMixtureCondDensity d np x y =
      gaussianMixtureJointDensity d np x y / gaussianMixtureMarginalX d np x := by
  by_cases hnp : np = 0
  · subst hnp
    simp
  · have hnp_inv : (np : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hnp)
    rw [gaussianMixtureJointDensity_apply, gaussianMixtureMarginalX_apply,
      mul_div_mul_left _ _ hnp_inv, Finset.sum_div, gaussianMixtureCondDensity_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Strict positivity of `gaussianMixtureCondDensity` for `0 < np`. -/
theorem gaussianMixtureCondDensity_pos (d : ℕ) {np : ℕ} (hnp : 0 < np)
    (x : Fin d → ℝ) (y : ℝ) : 0 < gaussianMixtureCondDensity d np x y := by
  have : Nonempty (Fin np) := ⟨⟨0, hnp⟩⟩
  rw [gaussianMixtureCondDensity_apply]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  refine mul_pos (div_pos (isoGaussianPDF_pos d _ x) ?_)
    (ProbabilityTheory.gaussianPDFReal_pos _ 1 y one_ne_zero)
  exact Finset.sum_pos (fun j _ ↦ isoGaussianPDF_pos d _ x) Finset.univ_nonempty

/-- Unit-integral property of `gaussianMixtureCondDensity` for `0 < np`. -/
theorem integral_gaussianMixtureCondDensity_eq_one (d : ℕ) {np : ℕ} (hnp : 0 < np)
    (x : Fin d → ℝ) : ∫ y, gaussianMixtureCondDensity d np x y = 1 := by
  have : Nonempty (Fin np) := ⟨⟨0, hnp⟩⟩
  simp_rw [gaussianMixtureCondDensity_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (gaussianMixtureMeanY np i) 1).const_mul _]
  simp_rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one, ← Finset.sum_div]
  have hsum_pos : 0 < ∑ j : Fin np, isoGaussianPDF d (gaussianMixtureMeanX d np j) x :=
    Finset.sum_pos (fun j _ ↦ isoGaussianPDF_pos d _ x) Finset.univ_nonempty
  exact div_self hsum_pos.ne'

/-- Integrating `gaussianMixtureJointDensity` over `y` recovers `gaussianMixtureMarginalX`. -/
theorem integral_gaussianMixtureJointDensity_eq_marginal (d np : ℕ) (x : Fin d → ℝ) :
    ∫ y, gaussianMixtureJointDensity d np x y = gaussianMixtureMarginalX d np x := by
  simp_rw [gaussianMixtureJointDensity_apply, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (ProbabilityTheory.integrable_gaussianPDFReal (gaussianMixtureMeanY np i) 1).const_mul _]
  simp_rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  rfl

/-- Unit integral of `gaussianMixtureMarginalX` for `0 < np`. -/
theorem integral_gaussianMixtureMarginalX_eq_one (d : ℕ) {np : ℕ} (hnp : 0 < np) :
    ∫ x : Fin d → ℝ, gaussianMixtureMarginalX d np x = 1 := by
  simp_rw [gaussianMixtureMarginalX_apply, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_isoGaussianPDF d _]
  simp_rw [integral_isoGaussianPDF_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hnp.ne')

/-! #### 3.3.2 Cox–Ingersoll–Ross (CIR) Model -/

/-- CIR transition scaling factor `((1 - exp (-μ dt)) * σ ^ 2) / (4 * μ)`
(`paper_CDE.tex`, line 1054). -/
def cirScale (μ σ dt : ℝ) : ℝ :=
  ((1 - Real.exp (-μ * dt)) * σ ^ 2) / (4 * μ)

/-- Unfolding formula for `cirScale`. -/
theorem cirScale_def (μ σ dt : ℝ) :
    cirScale μ σ dt = ((1 - Real.exp (-μ * dt)) * σ ^ 2) / (4 * μ) := by rfl

/-- Evaluation of `cirScale`. -/
@[simp, grind =]
theorem cirScale_apply (μ σ dt : ℝ) :
    cirScale μ σ dt = ((1 - Real.exp (-μ * dt)) * σ ^ 2) / (4 * μ) := by rfl

/-- Positivity of `cirScale` for `0 < μ`, `0 < σ`, `0 < dt`. -/
theorem cirScale_pos {μ σ dt : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hdt : 0 < dt) :
    0 < cirScale μ σ dt := by
  rw [cirScale_apply]
  have hexp : Real.exp (-μ * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1 : 0 < 1 - Real.exp (-μ * dt) := sub_pos.mpr hexp
  positivity

/-- Noncentrality parameter `((4 μ exp (-μ dt) x) / ((1 - exp (-μ dt)) σ²))₊ : ℝ≥0` of the CIR
noncentral chi-squared transition law (`paper_CDE.tex`, lines 1054–1057). -/
def cirNoncentrality (μ σ dt x : ℝ) : ℝ≥0 :=
  Real.toNNReal (4 * μ * Real.exp (-μ * dt) * x / ((1 - Real.exp (-μ * dt)) * σ ^ 2))

/-- Unfolding formula for `cirNoncentrality`. -/
theorem cirNoncentrality_def (μ σ dt x : ℝ) :
    cirNoncentrality μ σ dt x =
      Real.toNNReal (4 * μ * Real.exp (-μ * dt) * x / ((1 - Real.exp (-μ * dt)) * σ ^ 2)) := by
  rfl

/-- Real value of `cirNoncentrality` when `0 < μ`, `0 < dt`, `0 ≤ x`. -/
@[simp]
theorem coe_cirNoncentrality {μ σ dt x : ℝ} (hμ : 0 < μ) (hdt : 0 < dt) (hx : 0 ≤ x) :
    (cirNoncentrality μ σ dt x : ℝ) =
      4 * μ * Real.exp (-μ * dt) * x / ((1 - Real.exp (-μ * dt)) * σ ^ 2) := by
  have hexp : Real.exp (-μ * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1 : 0 < 1 - Real.exp (-μ * dt) := sub_pos.mpr hexp
  rw [cirNoncentrality_def, Real.coe_toNNReal]
  positivity

/-- Exact CIR transition distribution `X_{t+1} | X_t = x` (`paper_CDE.tex`, lines 1054–1057):
pushforward of `noncentralChiSquaredMeasure (4 * μ * θ / σ ^ 2) (cirNoncentrality μ σ dt x)`
under scaling by `cirScale μ σ dt`. -/
def cirTransitionMeasure (μ θ σ dt x : ℝ) : Measure ℝ :=
  (TauCeti.Probability.noncentralChiSquaredMeasure (4 * μ * θ / σ ^ 2)
    (cirNoncentrality μ σ dt x)).map (cirScale μ σ dt * ·)

/-- Unfolding formula for `cirTransitionMeasure`. -/
theorem cirTransitionMeasure_def (μ θ σ dt x : ℝ) :
    cirTransitionMeasure μ θ σ dt x =
      (TauCeti.Probability.noncentralChiSquaredMeasure (4 * μ * θ / σ ^ 2)
        (cirNoncentrality μ σ dt x)).map (cirScale μ σ dt * ·) := by rfl

/-- `cirTransitionMeasure μ θ σ dt x` is a probability measure whenever `0 ≤ μ`, `0 ≤ θ` (in
particular for `μ, θ, σ, dt > 0` and `x ≥ 0`). -/
theorem isProbabilityMeasure_cirTransitionMeasure {μ θ : ℝ} (σ dt x : ℝ)
    (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) :
    IsProbabilityMeasure (cirTransitionMeasure μ θ σ dt x) := by
  have hdf : 0 ≤ 4 * μ * θ / σ ^ 2 := by positivity
  have : IsProbabilityMeasure
      (TauCeti.Probability.noncentralChiSquaredMeasure (4 * μ * θ / σ ^ 2)
        (cirNoncentrality μ σ dt x)) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hdf _
  rw [cirTransitionMeasure_def]
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (measurable_const_mul (cirScale μ σ dt)).aemeasurable).mpr inferInstance

/-- Samples from `cirTransitionMeasure μ θ σ dt x` are almost surely nonnegative whenever
`μ, σ, dt > 0` (and arbitrary `θ, x`). -/
theorem ae_nonneg_cirTransitionMeasure {μ σ dt : ℝ} (θ x : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (hdt : 0 < dt) :
    ∀ᵐ y ∂(cirTransitionMeasure μ θ σ dt x), 0 ≤ y := by
  have hsc : 0 ≤ cirScale μ σ dt := (cirScale_pos hμ hσ hdt).le
  rw [cirTransitionMeasure_def,
    MeasureTheory.ae_map_iff (measurable_const_mul (cirScale μ σ dt)).aemeasurable
      measurableSet_Ici]
  filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure
    (4 * μ * θ / σ ^ 2) (cirNoncentrality μ σ dt x)] with s hs
  exact mul_nonneg hsc hs

/-- Samples from `cirTransitionMeasure μ θ σ dt x` are almost surely strictly positive whenever
`μ, θ, σ, dt > 0`. -/
theorem ae_pos_cirTransitionMeasure {μ θ σ dt : ℝ} (x : ℝ)
    (hμ : 0 < μ) (hθ : 0 < θ) (hσ : 0 < σ) (hdt : 0 < dt) :
    ∀ᵐ y ∂(cirTransitionMeasure μ θ σ dt x), 0 < y := by
  have hsc : 0 < cirScale μ σ dt := cirScale_pos hμ hσ hdt
  have hdf : 0 < 4 * μ * θ / σ ^ 2 := by positivity
  rw [cirTransitionMeasure_def,
    MeasureTheory.ae_map_iff (measurable_const_mul (cirScale μ σ dt)).aemeasurable
      measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_noncentralChiSquaredMeasure
    hdf (cirNoncentrality μ σ dt x)] with s hs
  exact mul_pos hsc hs

/-- Instantiation of the CIR transition at the empirical parameters `(μ, θ, σ, dt) =`
`(0.21459, 0.08571, 0.0783, 1 / 12)` (`paper_CDE.tex`, line 1061). -/
theorem cir_paper_parameters_witness {x : ℝ} (hx : 0 ≤ x) :
    let μ : ℝ := 0.21459
    let θ : ℝ := 0.08571
    let σ : ℝ := 0.0783
    let dt : ℝ := 1 / 12
    IsProbabilityMeasure (cirTransitionMeasure μ θ σ dt x) ∧
      (∀ᵐ y ∂(cirTransitionMeasure μ θ σ dt x), 0 < y) ∧
      (cirNoncentrality μ σ dt x : ℝ) =
        4 * μ * Real.exp (-μ * dt) * x / ((1 - Real.exp (-μ * dt)) * σ ^ 2) := by
  refine ⟨isProbabilityMeasure_cirTransitionMeasure _ _ _ (by norm_num) (by norm_num),
    ae_pos_cirTransitionMeasure x (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    coe_cirNoncentrality (by norm_num) (by norm_num) hx⟩

/-! #### 3.3.3 Autoregressive `AR(d)` Model -/

/-- Conditional density `q_{X_t | X_{t-1}, ..., X_{t-d}}` of the Gaussian `AR(d)` model
(`paper_CDE.tex`, lines 1094–1099). -/
def arCondDensity {d : ℕ} (φ x : Fin d → ℝ) (y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (∑ i : Fin d, φ i * x i) 1 y

/-- Unfolding formula for `arCondDensity`. -/
theorem arCondDensity_def {d : ℕ} (φ x : Fin d → ℝ) :
    arCondDensity φ x = ProbabilityTheory.gaussianPDFReal (∑ i : Fin d, φ i * x i) 1 := by rfl

/-- Pointwise evaluation of `arCondDensity`. -/
@[simp, grind =]
theorem arCondDensity_apply {d : ℕ} (φ x : Fin d → ℝ) (y : ℝ) :
    arCondDensity φ x y = ProbabilityTheory.gaussianPDFReal (∑ i : Fin d, φ i * x i) 1 y := by rfl

/-- Strict positivity of `arCondDensity`. -/
theorem arCondDensity_pos {d : ℕ} (φ x : Fin d → ℝ) (y : ℝ) : 0 < arCondDensity φ x y :=
  ProbabilityTheory.gaussianPDFReal_pos _ 1 y one_ne_zero

/-- Unit-integral property of `arCondDensity`. -/
theorem integral_arCondDensity_eq_one {d : ℕ} (φ x : Fin d → ℝ) :
    ∫ y, arCondDensity φ x y = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero

/-- Stationary variance identity `(1 / 2) ^ 2 * (4 / 3) + 1 = 4 / 3` for the `AR(1)` model with
`φ₁ = 1 / 2` and `X₀ ~ 𝒩(0, 4 / 3)` (`paper_CDE.tex`, lines 1100–1101). -/
theorem ar1_stationary_variance : (1 / 2 : ℝ) ^ 2 * (4 / 3 : ℝ) + 1 = 4 / 3 := by
  norm_num

/-- Stationarity of `𝒩(0, 4 / 3)` for the `AR(1)` transition `X₁ = (1 / 2) X₀ + ε` with
independent `ε ~ 𝒩(0, 1)` (`paper_CDE.tex`, lines 1100–1101). -/
theorem ar1_stationary_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ ε : Ω → ℝ} (hIndep : ProbabilityTheory.IndepFun X₀ ε P)
    (hX₀ : ProbabilityTheory.HasLaw X₀ (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)) P)
    (hε : ProbabilityTheory.HasLaw ε (ProbabilityTheory.gaussianReal 0 1) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (1 / 2 : ℝ) * X₀ ω + ε ω)
      (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)) P := by
  have hhalf : ProbabilityTheory.HasLaw (fun ω ↦ (1 / 2 : ℝ) * X₀ ω)
      (ProbabilityTheory.gaussianReal ((1 / 2 : ℝ) * 0)
        (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ * (4 / 3 : ℝ≥0))) P :=
    ProbabilityTheory.gaussianReal_const_mul hX₀ (1 / 2 : ℝ)
  have hIndep' : ProbabilityTheory.IndepFun (fun ω ↦ (1 / 2 : ℝ) * X₀ ω) ε P :=
    hIndep.comp (measurable_const_mul (1 / 2 : ℝ)) measurable_id
  refine ⟨(hX₀.aemeasurable.const_mul (1 / 2 : ℝ)).add hε.aemeasurable, ?_⟩
  have hmap := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hIndep' hhalf hε
  have hvar : (⟨(1 / 2 : ℝ) ^ 2, sq_nonneg _⟩ * (4 / 3 : ℝ≥0) + 1 : ℝ≥0) = (4 / 3 : ℝ≥0) := by
    apply NNReal.eq
    change (1 / 2 : ℝ) ^ 2 * (4 / 3 : ℝ) + 1 = 4 / 3
    norm_num
  have hm : (1 / 2 : ℝ) * 0 + 0 = 0 := by ring
  rw [hm, hvar] at hmap
  exact hmap

/-- Concrete product-space witness instantiating `ar1_stationary_law` with independent
`X₀ ~ 𝒩(0, 4 / 3)` and `ε ~ 𝒩(0, 1)`. -/
theorem exists_ar1_stationary_witness :
    let P : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)).prod (ProbabilityTheory.gaussianReal 0 1)
    ProbabilityTheory.HasLaw Prod.fst (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)) P ∧
      ProbabilityTheory.HasLaw Prod.snd (ProbabilityTheory.gaussianReal 0 1) P ∧
      ProbabilityTheory.HasLaw (fun ω : ℝ × ℝ ↦ (1 / 2 : ℝ) * ω.1 + ω.2)
        (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)) P := by
  let P : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)).prod (ProbabilityTheory.gaussianReal 0 1)
  have hX₀ : ProbabilityTheory.HasLaw Prod.fst
      (ProbabilityTheory.gaussianReal 0 (4 / 3 : ℝ≥0)) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hε : ProbabilityTheory.HasLaw Prod.snd (ProbabilityTheory.gaussianReal 0 1) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hIndep : ProbabilityTheory.IndepFun Prod.fst Prod.snd P := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    dsimp only [P]
    rw [← Set.prod_eq, ← Set.prod_univ, ← Set.univ_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [measure_univ]
  exact ⟨hX₀, hε, ar1_stationary_law hIndep hX₀ hε⟩

/-! #### 3.3.4 Beta Model -/

/-- Conditional density of the Beta model `Y | X = x ~ Beta(1 + d⁻¹ ∑ i, x_i², 1)`
(`paper_CDE.tex`, lines 1151–1154). -/
def betaCondDensity {d : ℕ} (x : Fin d → ℝ) (y : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal (1 + (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2) 1 y

/-- Unfolding formula for `betaCondDensity`. -/
theorem betaCondDensity_def {d : ℕ} (x : Fin d → ℝ) :
    betaCondDensity x =
      ProbabilityTheory.betaPDFReal (1 + (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2) 1 := by rfl

/-- Pointwise evaluation of `betaCondDensity`. -/
@[simp, grind =]
theorem betaCondDensity_apply {d : ℕ} (x : Fin d → ℝ) (y : ℝ) :
    betaCondDensity x y =
      ProbabilityTheory.betaPDFReal (1 + (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2) 1 y := by rfl

private lemma betaCondDensity_alpha_pos {d : ℕ} (x : Fin d → ℝ) :
    0 < 1 + (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2 := by
  have hsum : 0 ≤ (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
  linarith

/-- Nonnegativity of `betaCondDensity` everywhere on `ℝ`. -/
theorem betaCondDensity_nonneg {d : ℕ} (x : Fin d → ℝ) (y : ℝ) : 0 ≤ betaCondDensity x y :=
  TauCeti.Probability.betaPDFReal_nonneg (betaCondDensity_alpha_pos x) one_pos y

/-- Strict positivity of `betaCondDensity` on `(0, 1)`. -/
theorem betaCondDensity_pos {d : ℕ} (x : Fin d → ℝ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 < betaCondDensity x y :=
  ProbabilityTheory.betaPDFReal_pos hy.1 hy.2 (betaCondDensity_alpha_pos x) one_pos

/-- Unit-integral property of `betaCondDensity` over `ℝ`. -/
theorem integral_betaCondDensity_eq_one {d : ℕ} (x : Fin d → ℝ) :
    ∫ y, betaCondDensity x y = 1 := by
  have hα := betaCondDensity_alpha_pos x
  have : IsProbabilityMeasure
      (ProbabilityTheory.betaMeasure (1 + (d : ℝ)⁻¹ * ∑ i : Fin d, x i ^ 2) 1) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα one_pos
  have hint := TauCeti.Probability.integral_betaMeasure_eq hα one_pos (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one] at hint
  exact hint.symm

end SyntheticModels

end Papers.arxiv_2605_09717
