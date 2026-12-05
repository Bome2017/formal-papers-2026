/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyn Kuketayev, "Connecting Riemannian
   Geometry and Statistical Inference for Correlation Matrices", arXiv:2608.27209,
   https://arxiv.org/abs/2608.27209v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27209.JennrichIdentity
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration

/-!
# Sample Correlation Matrices, Gaussian Wishart Limit, and Delta Method

This module under standard Lean axioms formalizes the sampling setup of Section 4 of
Argyn Kuketayev, *"Connecting Riemannian Geometry and Statistical Inference for Correlation
Matrices"*, `arXiv:2608.27209v1` (`paper.tex`, lines 252–289).

## Main declarations

* `Papers.arxiv_2608_27209.sampleMean`, `Papers.arxiv_2608_27209.sampleCovMatrix`,
  `Papers.arxiv_2608_27209.corrNormalize`, `Papers.arxiv_2608_27209.sampleCorrMatrix`:
  sample mean, sample covariance matrix, correlation normalization operator
  $\Phi(\Sigma) = \mathrm{diag}(\Sigma)^{-1/2} \Sigma \mathrm{diag}(\Sigma)^{-1/2}$,
  and sample correlation matrix $R_n$.
* `Papers.arxiv_2608_27209.sampleCorrMatrix_shift_scale`: location and positive-diagonal-scale
  invariance of $R_n$, reducing general Gaussian populations
  $\mathcal{N}_p(\mu, \mathrm{diag}(\sigma) C \mathrm{diag}(\sigma))$ to the
  standardized correlation law $\mathcal{N}_p(0, C)$.
* `Papers.arxiv_2608_27209.wishartCovMatrix`,
  `Papers.arxiv_2608_27209.covMatrix_outerVec_multivariateGaussian`: Isserlis fourth-moment
  identification of the asymptotic Wishart covariance $\Gamma(C)_{(i,j),(u,v)} = C_{iu} C_{jv} +
  C_{iv} C_{ju}$ of outer products under $\mathcal{N}_p(0, C)$.
* `Papers.arxiv_2608_27209.corrNormalizeFDeriv`,
  `Papers.arxiv_2608_27209.hasFDerivAt_corrNormalize`,
  `Papers.arxiv_2608_27209.quotientAffineMetric_corrNormalizeFDeriv`: Fréchet derivative
  $D\Phi(C)(H) = H - \frac{1}{2}(\mathrm{diag}(H) C + C \mathrm{diag}(H))$ at
  $C \in \mathrm{Cor}_+(p)$ and invariance of $g^Q_C$ under $D\Phi(C)$ because
  $H - D\Phi(C)(H)$ lies in the vertical scale subspace.
* `Papers.arxiv_2608_27209.tendstoInDistribution_sampleCovMatrix_multivariateGaussian`,
  `Papers.arxiv_2608_27209.tendstoInDistribution_sampleCorrMatrix_multivariateGaussian`:
  asymptotic normality of $\sqrt{n}(\hat\Sigma_n - C)$ and $\sqrt{n}(R_n - C)$ via the
  multivariate central limit theorem and Fréchet delta method.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_27209

/-! ### 1. Sample Covariance, Correlation Normalization, and Scale/Location Invariance -/

section SampleCorrelation

variable {n Ω : Type*}

/-- Empirical sample mean $\bar X_N = N^{-1} \sum_{k=0}^{N-1} X_k$ in `EuclideanSpace ℝ n`. -/
def sampleMean (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ n :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, X k ω

/-- Empirical sample covariance matrix
$\hat\Sigma_N = N^{-1} \sum_{k=0}^{N-1} (X_k - \bar X_N)(X_k - \bar X_N)^\top$. -/
def sampleCovMatrix (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
    (X k ω i - sampleMean X N ω i) * (X k ω j - sampleMean X N ω j)

/-- Correlation normalization operator
$\Phi(\Sigma)_{ij} = \Sigma_{ij} / (\sqrt{\Sigma_{ii}} \sqrt{\Sigma_{jj}})$. -/
def corrNormalize (S : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ S i j / (Real.sqrt (S i i) * Real.sqrt (S j j))

/-- Empirical sample correlation matrix $R_N = \Phi(\hat\Sigma_N)$. -/
def sampleCorrMatrix (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    Matrix n n ℝ :=
  corrNormalize (sampleCovMatrix X N ω)

@[simp]
theorem sampleMean_apply (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) (i : n) :
    sampleMean X N ω i = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (X k ω).ofLp i := by
  simp [sampleMean]

@[simp]
theorem sampleCovMatrix_apply (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) (i j : n) :
    sampleCovMatrix X N ω i j = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      (X k ω i - sampleMean X N ω i) * (X k ω j - sampleMean X N ω j) := rfl

@[simp]
theorem sampleCorrMatrix_apply (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) (i j : n) :
    sampleCorrMatrix X N ω i j = corrNormalize (sampleCovMatrix X N ω) i j := rfl

@[simp]
theorem corrNormalize_apply (S : Matrix n n ℝ) (i j : n) :
    corrNormalize S i j = S i j / (Real.sqrt (S i i) * Real.sqrt (S j j)) := rfl

theorem corrNormalize_diag_eq_one {S : Matrix n n ℝ} (hS : ∀ i : n, 0 < S i i) (i : n) :
    corrNormalize S i i = 1 := by
  rw [corrNormalize_apply, ← Real.sqrt_mul (hS i).le, Real.sqrt_mul_self (hS i).le,
    div_self (hS i).ne']

theorem isSymm_corrNormalize {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (corrNormalize S).IsSymm := by
  ext i j
  simp only [transpose_apply, corrNormalize_apply]
  rw [hS.apply j i, mul_comm (Real.sqrt (S j j))]

theorem corrNormalize_eq_diag_mul [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) :
    corrNormalize S =
      Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹) * S *
        Matrix.diagonal (fun i ↦ (Real.sqrt (S i i))⁻¹) := by
  ext i j
  simp only [corrNormalize_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [div_eq_mul_inv, mul_inv, mul_comm (Real.sqrt (S i i))⁻¹]
  ring

theorem corrNormalize_posDef [Finite n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    (corrNormalize S).PosDef := by
  classical
  let := Fintype.ofFinite n
  have hdiag : ∀ i : n, 0 < S i i := fun i ↦ by
    have hpos := hS.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
    simpa [Finsupp.sum_single_index] using hpos
  let d : n → ℝ := fun i ↦ (Real.sqrt (S i i))⁻¹
  have hd : ∀ i : n, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hdiag i))
  have hpos_congr : (Matrix.PosDefMatrix.diagPosCongr hd ⟨S, hS⟩ : Matrix n n ℝ) =
      corrNormalize S := by
    rw [Matrix.PosDefMatrix.coe_diagPosCongr, corrNormalize_eq_diag_mul]
  exact hpos_congr ▸ (Matrix.PosDefMatrix.diagPosCongr hd ⟨S, hS⟩).prop

theorem corrNormalize_diagPosCongr [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i : n, 0 < d i) (S : Matrix n n ℝ) :
    corrNormalize (Matrix.diagonal d * S * Matrix.diagonal d) = corrNormalize S := by
  ext i j
  simp only [corrNormalize_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 : d i * S i i * d i = d i ^ 2 * S i i := by ring
  have h2 : d j * S j j * d j = d j ^ 2 * S j j := by ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_mul (sq_nonneg _) _,
    Real.sqrt_sq (hd i).le, Real.sqrt_sq (hd j).le]
  have hdi : d i ≠ 0 := (hd i).ne'
  have hdj : d j ≠ 0 := (hd j).ne'
  field_simp [hdi, hdj]

theorem corrNormalize_smul_pos [Finite n] {c : ℝ} (hc : 0 < c) (S : Matrix n n ℝ) :
    corrNormalize (c • S) = corrNormalize S := by
  classical
  let := Fintype.ofFinite n
  have heq : c • S = Matrix.diagonal (fun _ : n ↦ Real.sqrt c) * S *
      Matrix.diagonal (fun _ : n ↦ Real.sqrt c) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    calc
      c * S i j = (Real.sqrt c * Real.sqrt c) * S i j := by rw [Real.mul_self_sqrt hc.le]
      _ = Real.sqrt c * S i j * Real.sqrt c := by ring
  rw [heq]
  exact corrNormalize_diagPosCongr (fun _ ↦ Real.sqrt_pos.mpr hc) S

/-- Location and positive-diagonal-scale transformation of the sample covariance matrix:
under $Y_k = \mu + \mathrm{diag}(\sigma) X_k$,
$\hat\Sigma_N(Y) = \mathrm{diag}(\sigma) \hat\Sigma_N(X) \mathrm{diag}(\sigma)$. -/
theorem sampleCovMatrix_shift_scale [Fintype n] [DecidableEq n] (μ : EuclideanSpace ℝ n)
    (σ : n → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    sampleCovMatrix (fun k ω' ↦ μ + (Matrix.diagonal σ).toEuclideanLin (X k ω')) N ω =
      Matrix.diagonal σ * sampleCovMatrix X N ω * Matrix.diagonal σ := by
  ext i j
  have hmean (m : n) :
      sampleMean (fun k ω' ↦ μ + (Matrix.diagonal σ).toEuclideanLin (X k ω')) N ω m =
        (N : ℝ)⁻¹ * (N : ℝ) * μ m + σ m * sampleMean X N ω m := by
    simp only [sampleMean, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  simp only [sampleCovMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hdiff (k : ℕ) (m : n) :
        (μ + (Matrix.diagonal σ).toEuclideanLin (X k ω)) m -
          sampleMean (fun k' ω' ↦ μ + (Matrix.diagonal σ).toEuclideanLin (X k' ω')) N ω m =
          σ m * (X k ω m - sampleMean X N ω m) := by
      rw [hmean m]
      simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      have h1 : (N : ℝ)⁻¹ * (N : ℝ) * μ m = μ m := by field_simp [hN_real]
      linarith only [h1]
    simp_rw [hdiff]
    have hfac : ∀ k ∈ Finset.range N,
        σ i * ((X k ω).ofLp i - (sampleMean X N ω).ofLp i) *
          (σ j * ((X k ω).ofLp j - (sampleMean X N ω).ofLp j)) =
        (σ i * σ j) *
          (((X k ω).ofLp i - (sampleMean X N ω).ofLp i) *
            ((X k ω).ofLp j - (sampleMean X N ω).ofLp j)) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    ring

/-- **Location and positive-diagonal-scale invariance of the sample correlation matrix**:
shifting by $\mu \in \mathbb{R}^p$ and rescaling coordinates by positive standard deviations
$\sigma_i > 0$ leaves $R_N$ identically unchanged. -/
theorem sampleCorrMatrix_shift_scale [Fintype n] [DecidableEq n] (μ : EuclideanSpace ℝ n)
    {σ : n → ℝ} (hσ : ∀ i : n, 0 < σ i) (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    sampleCorrMatrix (fun k ω' ↦ μ + (Matrix.diagonal σ).toEuclideanLin (X k ω')) N ω =
      sampleCorrMatrix X N ω := by
  simp only [sampleCorrMatrix, sampleCovMatrix_shift_scale]
  exact corrNormalize_diagPosCongr hσ _

end SampleCorrelation

/-! ### 2. Matrix-to-Euclidean Isomorphism and Gaussian Wishart Covariance -/

section MatrixEuclideanWishart

variable {n : Type*}

/-- Flatten an `n × n` real matrix into `EuclideanSpace ℝ (n × n)`. -/
def matToVec (A : Matrix n n ℝ) : EuclideanSpace ℝ (n × n) :=
  toLp 2 fun p : n × n ↦ A p.1 p.2

/-- Reshape a vector in `EuclideanSpace ℝ (n × n)` back into an `n × n` real matrix. -/
def vecToMat (v : EuclideanSpace ℝ (n × n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ v (i, j)

@[simp]
theorem matToVec_apply (A : Matrix n n ℝ) (p : n × n) : matToVec A p = A p.1 p.2 := rfl

@[simp]
theorem vecToMat_apply (v : EuclideanSpace ℝ (n × n)) (i j : n) : vecToMat v i j = v (i, j) := rfl

@[simp]
theorem vecToMat_matToVec (A : Matrix n n ℝ) : vecToMat (matToVec A) = A := by
  ext i j; rfl

@[simp]
theorem matToVec_vecToMat (v : EuclideanSpace ℝ (n × n)) : matToVec (vecToMat v) = v := by
  ext ⟨i, j⟩; rfl

theorem matToVec_add (A B : Matrix n n ℝ) : matToVec (A + B) = matToVec A + matToVec B := by
  ext ⟨i, j⟩; rfl

theorem matToVec_sub (A B : Matrix n n ℝ) : matToVec (A - B) = matToVec A - matToVec B := by
  ext ⟨i, j⟩; rfl

theorem matToVec_smul (c : ℝ) (A : Matrix n n ℝ) : matToVec (c • A) = c • matToVec A := by
  ext ⟨i, j⟩; rfl

theorem vecToMat_add (u v : EuclideanSpace ℝ (n × n)) :
    vecToMat (u + v) = vecToMat u + vecToMat v := by
  ext i j; rfl

theorem vecToMat_sub (u v : EuclideanSpace ℝ (n × n)) :
    vecToMat (u - v) = vecToMat u - vecToMat v := by
  ext i j; rfl

theorem vecToMat_smul (c : ℝ) (v : EuclideanSpace ℝ (n × n)) :
    vecToMat (c • v) = c • vecToMat v := by
  ext i j; rfl

theorem norm_matToVec_eq_frobNorm [Fintype n] (A : Matrix n n ℝ) :
    ‖matToVec A‖ = Matrix.PosDefMatrix.frobNorm A := by
  rw [EuclideanSpace.norm_eq, Matrix.PosDefMatrix.frobNorm_def,
    Matrix.PosDefMatrix.frobNormSq_def, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, matToVec_apply]

/-- Continuous linear map flattening `Matrix n n ℝ` into `EuclideanSpace ℝ (n × n)`. -/
def matToVecCLM [Fintype n] : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearMap.toContinuousLinearMap
    { toFun := matToVec
      map_add' := matToVec_add
      map_smul' := matToVec_smul }

/-- Continuous linear map reshaping `EuclideanSpace ℝ (n × n)` into `Matrix n n ℝ`. -/
def vecToMatCLM [Fintype n] : EuclideanSpace ℝ (n × n) →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := vecToMat
      map_add' := vecToMat_add
      map_smul' := vecToMat_smul }

@[simp]
theorem matToVecCLM_apply [Fintype n] (A : Matrix n n ℝ) : matToVecCLM A = matToVec A := rfl

@[simp]
theorem vecToMatCLM_apply [Fintype n] (v : EuclideanSpace ℝ (n × n)) :
    vecToMatCLM v = vecToMat v := rfl

/-- Outer-product vector `matToVec (x xᵀ)` in `EuclideanSpace ℝ (n × n)`. -/
def outerVec (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ (n × n) :=
  matToVec (Matrix.of fun i j ↦ x i * x j)

@[simp]
theorem outerVec_apply (x : EuclideanSpace ℝ n) (p : n × n) :
    outerVec x p = x p.1 * x p.2 := rfl

/-- Asymptotic Wishart covariance matrix $\Gamma(C)_{(i,j),(u,v)} = C_{iu} C_{jv} + C_{iv} C_{ju}$
on `n × n`. -/
def wishartCovMatrix (C : Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  Matrix.of fun p q ↦ C p.1 q.1 * C p.2 q.2 + C p.1 q.2 * C p.2 q.1

@[simp]
theorem wishartCovMatrix_apply (C : Matrix n n ℝ) (p q : n × n) :
    wishartCovMatrix C p q = C p.1 q.1 * C p.2 q.2 + C p.1 q.2 * C p.2 q.1 := rfl

theorem memLp_outerVec_multivariateGaussian [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) :
    MemLp (outerVec : EuclideanSpace ℝ n → EuclideanSpace ℝ (n × n)) 2
      (multivariateGaussian 0 C) := by
  have hmeas : Measurable (outerVec : EuclideanSpace ℝ n → EuclideanSpace ℝ (n × n)) := by
    refine (WithLp.measurable_toLp (p := 2) (X := n × n → ℝ)).comp
      (measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have hnorm_sq : (fun x : EuclideanSpace ℝ n ↦ ‖outerVec x‖ ^ 2) =
      fun x ↦ ∑ p : n × n, outerVec x p ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
  let k : n → ℕ := Pi.single p.1 2 + Pi.single p.2 2
  have heq : (fun x : EuclideanSpace ℝ n ↦ outerVec x p ^ 2) =
      fun x ↦ ∏ m : n, (x m - (0 : EuclideanSpace ℝ n) m) ^ k m := by
    ext x
    simp only [outerVec_apply, PiLp.zero_apply, sub_zero, k, Pi.add_apply, pow_add]
    rw [Finset.prod_mul_distrib, Finset.prod_eq_single p.1, Finset.prod_eq_single p.2]
    · simp only [Pi.single_eq_same]; ring
    · intro m _ hm; simp [hm]
    · intro hp2; exact (hp2 (Finset.mem_univ p.2)).elim
    · intro m _ hm; simp [hm]
    · intro hp1; exact (hp1 (Finset.mem_univ p.1)).elim
  rw [heq]
  exact TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 C k

private lemma memLp_two_id_multivariateGaussian [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) :
    MemLp (id : EuclideanSpace ℝ n → EuclideanSpace ℝ n) 2 (multivariateGaussian 0 C) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hnorm_sq : (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : n, x i ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  change Integrable (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) (multivariateGaussian 0 C)
  rw [hnorm_sq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have heq : (fun x : EuclideanSpace ℝ n ↦ x i ^ 2) =
      fun x ↦ ∏ m : n, (x m - (0 : EuclideanSpace ℝ n) m) ^ (Pi.single i 2 m) := by
    ext x
    simp only [PiLp.zero_apply, sub_zero]
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same]
    · intro m _ hm; simp [hm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heq]
  exact TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 C (Pi.single i 2)

theorem integral_outerVec_multivariateGaussian [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    ∫ x, outerVec x ∂multivariateGaussian 0 C = matToVec C := by
  ext p
  have hcomp : (∫ x, outerVec x ∂multivariateGaussian 0 C) p =
      ∫ x, outerVec x p ∂multivariateGaussian 0 C :=
    ((EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm
      ((memLp_outerVec_multivariateGaussian C).integrable one_le_two)).symm
  rw [hcomp]
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hC p.1 p.2
  have hmean1 : ∫ x : EuclideanSpace ℝ n, x p.1 ∂multivariateGaussian 0 C = 0 := by
    simp
  have hmean2 : ∫ x : EuclideanSpace ℝ n, x p.2 ∂multivariateGaussian 0 C = 0 := by
    simp
  have hp1 : MemLp (fun x : EuclideanSpace ℝ n ↦ x p.1) 2 (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.1).comp_memLp' (memLp_two_id_multivariateGaussian C)
  have hp2 : MemLp (fun x : EuclideanSpace ℝ n ↦ x p.2) 2 (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).comp_memLp' (memLp_two_id_multivariateGaussian C)
  rw [covariance_eq_sub hp1 hp2, hmean1, hmean2, mul_zero, sub_zero] at hcov
  simpa only [outerVec_apply, matToVec_apply, Pi.mul_apply] using hcov

/-- Isserlis covariance identification for outer products under `multivariateGaussian 0 C`:
$\mathrm{Cov}(X_i X_j, X_u X_v) = C_{iu} C_{jv} + C_{iv} C_{ju}$. -/
theorem covMatrix_outerVec_multivariateGaussian [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    TauCeti.covMatrix ((multivariateGaussian 0 C).map outerVec) = wishartCovMatrix C := by
  ext p q
  have hLp := memLp_outerVec_multivariateGaussian C
  rw [covMatrix_map_apply hLp p q]
  have hp : MemLp (fun x : EuclideanSpace ℝ n ↦ outerVec x p) 2 (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp' hLp
  have hq : MemLp (fun x : EuclideanSpace ℝ n ↦ outerVec x q) 2 (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' hLp
  rw [covariance_eq_sub hp hq]
  have hmean_p : ∫ x : EuclideanSpace ℝ n, outerVec x p ∂multivariateGaussian 0 C = C p.1 p.2 := by
    have hcomp : (∫ x, outerVec x ∂multivariateGaussian 0 C) p =
        ∫ x, outerVec x p ∂multivariateGaussian 0 C :=
      ((EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm (hLp.integrable one_le_two)).symm
    rw [← hcomp, integral_outerVec_multivariateGaussian hC, matToVec_apply]
  have hmean_q : ∫ x : EuclideanSpace ℝ n, outerVec x q ∂multivariateGaussian 0 C = C q.1 q.2 := by
    have hcomp : (∫ x, outerVec x ∂multivariateGaussian 0 C) q =
        ∫ x, outerVec x q ∂multivariateGaussian 0 C :=
      ((EuclideanSpace.proj (𝕜 := ℝ) q).integral_comp_comm (hLp.integrable one_le_two)).symm
    rw [← hcomp, integral_outerVec_multivariateGaussian hC, matToVec_apply]
  rw [hmean_p, hmean_q]
  have h4 := TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hC p.1 p.2 q.1 q.2
  have hmul : (fun x : EuclideanSpace ℝ n ↦ outerVec x p * outerVec x q) =
      fun x ↦ x p.1 * x p.2 * x q.1 * x q.2 := by
    ext x; simp only [outerVec_apply]; ring
  change ∫ x : EuclideanSpace ℝ n, outerVec x p * outerVec x q ∂multivariateGaussian 0 C -
      C p.1 p.2 * C q.1 q.2 = wishartCovMatrix C p q
  rw [hmul, h4, wishartCovMatrix_apply]
  ring

theorem posSemidef_wishartCovMatrix [Finite n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : (wishartCovMatrix C).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  rw [← covMatrix_outerVec_multivariateGaussian hC]
  exact posSemidef_covMatrix_map (memLp_outerVec_multivariateGaussian C)

end MatrixEuclideanWishart

/-! ### 3. Fréchet Derivative of Correlation Normalization at `C ∈ Cor₊(p)` -/

section CorrNormalizeFDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Differential
$D\Phi(C)(H) = H - \frac{1}{2}(\mathrm{diag}(H) C + C \mathrm{diag}(H))$
of correlation normalization at $C$. -/
def corrNormalizeFDeriv (C H : Matrix n n ℝ) : Matrix n n ℝ :=
  H - (1 / 2 : ℝ) • (Matrix.diagonal (Matrix.diag H) * C + C * Matrix.diagonal (Matrix.diag H))

@[simp]
theorem corrNormalizeFDeriv_apply (C H : Matrix n n ℝ) (i j : n) :
    corrNormalizeFDeriv C H i j = H i j - (1 / 2 : ℝ) * (H i i + H j j) * C i j := by
  simp only [corrNormalizeFDeriv, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.diag_apply, smul_eq_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Linear map $H \mapsto D\Phi(C)(H)$ on `Matrix n n ℝ`. -/
def corrNormalizeFDerivLin (C : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun := corrNormalizeFDeriv C
  map_add' H₁ H₂ := by
    ext i j; simp only [corrNormalizeFDeriv_apply, Matrix.add_apply]; ring
  map_smul' c H := by
    ext i j; simp only [corrNormalizeFDeriv_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Continuous linear map on `EuclideanSpace ℝ (n × n)` representing $D\Phi(C)$ in matrix
coordinates. -/
def corrNormalizeFDerivCLM (C : Matrix n n ℝ) :
    EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
  matToVecCLM.comp ((LinearMap.toContinuousLinearMap (corrNormalizeFDerivLin C)).comp vecToMatCLM)

@[simp]
theorem corrNormalizeFDerivCLM_apply (C : Matrix n n ℝ) (v : EuclideanSpace ℝ (n × n)) :
    corrNormalizeFDerivCLM C v = matToVec (corrNormalizeFDeriv C (vecToMat v)) := rfl

/-- Key vertical-subspace identity: for any $C \in \mathrm{Cor}_+(p)$ and $H$,
$H - D\Phi(C)(H) = \sum_{k=1}^p \frac{H_{kk}}{2} E_k(C) \in \mathcal{V}_C$. -/
theorem sub_corrNormalizeFDeriv_eq_sum_vertical (C : Matrix.PosDefCorrMatrix n)
    (H : Matrix n n ℝ) :
    H - corrNormalizeFDeriv (C.val : Matrix n n ℝ) H =
      ∑ k : n, ((1 / 2 : ℝ) * H k k) • C.val.verticalScaleDir k := by
  ext i j
  simp only [Matrix.sub_apply, corrNormalizeFDeriv_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.PosDefMatrix.verticalScaleDir_apply, mul_add, mul_ite,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma diagInvMul_verticalScaleDir (C : Matrix.PosDefMatrix n) (k j : n) :
    C.diagInvMul (C.verticalScaleDir k) j = C.scaleInfoMatrix j k := by
  simp only [Matrix.PosDefMatrix.diagInvMul_apply, Matrix.PosDefMatrix.verticalScaleDir_def,
    Matrix.add_apply, Matrix.mul_apply]
  have h1 : ∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
      (Matrix.diagonal (Pi.single k (1 : ℝ)) * (C : Matrix n n ℝ)) l j =
      (C : Matrix n n ℝ)⁻¹ j k * (C : Matrix n n ℝ) k j := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have h2 : ∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
      ((C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k (1 : ℝ))) l j =
      if j = k then 1 else 0 := by
    have hmul : ∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
        ((C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k (1 : ℝ))) l j =
        (((C : Matrix n n ℝ)⁻¹ * (C : Matrix n n ℝ)) *
          Matrix.diagonal (Pi.single k (1 : ℝ))) j j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp C.prop.isUnit),
      Matrix.one_mul, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hjk : j = k <;> simp [hjk]
  have hsum_split : ∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
      ((Matrix.diagonal (Pi.single k (1 : ℝ)) * (C : Matrix n n ℝ)) l j +
        ((C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k (1 : ℝ))) l j) =
      (∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
        (Matrix.diagonal (Pi.single k (1 : ℝ)) * (C : Matrix n n ℝ)) l j) +
      (∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
        ((C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k (1 : ℝ))) l j) := by
    simp only [mul_add, Finset.sum_add_distrib]
  simp only [← Matrix.mul_apply] at h1 h2 hsum_split ⊢
  rw [hsum_split, h1, h2]
  have hsym : (C : Matrix n n ℝ) k j = (C : Matrix n n ℝ) j k := by
    have := C.prop.1.apply j k
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  simp only [Matrix.PosDefMatrix.scaleInfoMatrix_apply, hsym]
  ring

private lemma horizontalLift_add_verticalScaleDir (C : Matrix.PosDefMatrix n)
    (H : Matrix n n ℝ) (β : n → ℝ) :
    C.horizontalLift (H + ∑ k : n, β k • C.verticalScaleDir k) = C.horizontalLift H := by
  have hq : C.diagInvMul (H + ∑ k : n, β k • C.verticalScaleDir k) =
      C.diagInvMul H + C.scaleInfoMatrix.mulVec β := by
    ext j
    calc
      C.diagInvMul (H + ∑ k : n, β k • C.verticalScaleDir k) j
          = ∑ l : n, (C : Matrix n n ℝ)⁻¹ j l *
              (H l j + ∑ k : n, β k * C.verticalScaleDir k l j) := by
            simp only [Matrix.PosDefMatrix.diagInvMul_apply, Matrix.add_apply, Matrix.sum_apply,
              Matrix.smul_apply, smul_eq_mul]
      _ = C.diagInvMul H j + ∑ k : n, β k * C.diagInvMul (C.verticalScaleDir k) j := by
            simp only [Matrix.PosDefMatrix.diagInvMul_apply, mul_add, Finset.sum_add_distrib,
              Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (C.diagInvMul H + C.scaleInfoMatrix.mulVec β) j := by
            simp_rw [diagInvMul_verticalScaleDir]
            simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hinv : (C.scaleInfoMatrix)⁻¹ * C.scaleInfoMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit_scaleInfoMatrix)
  have hα : (C.scaleInfoMatrix)⁻¹.mulVec
      (C.diagInvMul (H + ∑ k : n, β k • C.verticalScaleDir k)) =
      (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul H) + β := by
    rw [hq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [C.horizontalLift_def, C.horizontalLift_def, hα]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Because $H - D\Phi(C)(H)$ lies in the vertical scale subspace $\mathcal{V}_C$, the
quotient-affine metric $g^Q_C$ is unchanged by applying $D\Phi(C)$:
$g^Q_C(D\Phi(C)(H), D\Phi(C)(H)) = g^Q_C(H, H)$. -/
theorem quotientAffineMetric_corrNormalizeFDeriv (C : Matrix.PosDefCorrMatrix n)
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    C.val.quotientAffineMetric (corrNormalizeFDeriv (C.val : Matrix n n ℝ) H)
        (corrNormalizeFDeriv (C.val : Matrix n n ℝ) H) =
      C.val.quotientAffineMetric H H := by
  have heq : corrNormalizeFDeriv (C.val : Matrix n n ℝ) H =
      H + ∑ k : n, (-(1 / 2 : ℝ) * H k k) • C.val.verticalScaleDir k := by
    ext i j
    simp only [corrNormalizeFDeriv_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.PosDefMatrix.verticalScaleDir_apply, mul_add, mul_ite,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  have hsym_df : (corrNormalizeFDeriv (C.val : Matrix n n ℝ) H).IsSymm := by
    ext i j
    have hCsym : (C.val : Matrix n n ℝ) j i = (C.val : Matrix n n ℝ) i j := by
      simpa using C.val.prop.1.apply i j
    simp only [Matrix.transpose_apply, corrNormalizeFDeriv_apply, hH.apply i j, hCsym]
    ring
  rw [C.val.quotientAffineMetric_eq_traceMetric_horizontalLift hsym_df hsym_df,
    C.val.quotientAffineMetric_eq_traceMetric_horizontalLift hH hH,
    heq, horizontalLift_add_verticalScaleDir]

/-- **Fréchet differentiability of correlation normalization at `C ∈ Cor₊(p)`**:
$D\Phi(C)(H) = H - \frac{1}{2}(\mathrm{diag}(H) C + C \mathrm{diag}(H))$. -/
theorem hasFDerivAt_corrNormalize (C : Matrix.PosDefCorrMatrix n) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ matToVec (corrNormalize (vecToMat v)))
      (corrNormalizeFDerivCLM (C.val : Matrix n n ℝ))
      (matToVec (C.val : Matrix n n ℝ)) := by
  have h_entry (i j : n) :
      HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ corrNormalize (vecToMat v) i j)
        (LinearMap.toContinuousLinearMap
          { toFun := fun h : EuclideanSpace ℝ (n × n) ↦
              h (i, j) - (1 / 2 : ℝ) * (h (i, i) + h (j, j)) * (C.val : Matrix n n ℝ) i j
            map_add' := fun h₁ h₂ ↦ by simp; ring
            map_smul' := fun c h ↦ by
              change (c • h) (i, j) -
                  (1 / 2 : ℝ) * ((c • h) (i, i) + (c • h) (j, j)) * (C.val : Matrix n n ℝ) i j =
                c * (h (i, j) - (1 / 2 : ℝ) * (h (i, i) + h (j, j)) * (C.val : Matrix n n ℝ) i j)
              simp only [PiLp.smul_apply, smul_eq_mul]
              ring })
        (matToVec (C.val : Matrix n n ℝ)) := by
    let p_ij : EuclideanSpace ℝ (n × n) →L[ℝ] ℝ := EuclideanSpace.proj (i, j)
    let p_ii : EuclideanSpace ℝ (n × n) →L[ℝ] ℝ := EuclideanSpace.proj (i, i)
    let p_jj : EuclideanSpace ℝ (n × n) →L[ℝ] ℝ := EuclideanSpace.proj (j, j)
    have hp_ij : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ p_ij v)
        p_ij (matToVec (C.val : Matrix n n ℝ)) := ContinuousLinearMap.hasFDerivAt p_ij
    have hp_ii : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ p_ii v)
        p_ii (matToVec (C.val : Matrix n n ℝ)) := ContinuousLinearMap.hasFDerivAt p_ii
    have hp_jj : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ p_jj v)
        p_jj (matToVec (C.val : Matrix n n ℝ)) := ContinuousLinearMap.hasFDerivAt p_jj
    have hCi : (C.val : Matrix n n ℝ) i i = 1 := C.diag_eq_one i
    have hCj : (C.val : Matrix n n ℝ) j j = 1 := C.diag_eq_one j
    have hs_ii : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ Real.sqrt (p_ii v))
        ((1 / 2 : ℝ) • p_ii) (matToVec (C.val : Matrix n n ℝ)) := by
      have hpos : p_ii (matToVec (C.val : Matrix n n ℝ)) ≠ 0 := by
        change (C.val : Matrix n n ℝ) i i ≠ 0; rw [hCi]; exact one_ne_zero
      refine (hp_ii.sqrt hpos).congr_fderiv ?_
      ext h
      have hval : p_ii (matToVec (C.val : Matrix n n ℝ)) = 1 := hCi
      simp only [smul_apply, smul_eq_mul, hval, Real.sqrt_one]
      ring
    have hs_jj : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦ Real.sqrt (p_jj v))
        ((1 / 2 : ℝ) • p_jj) (matToVec (C.val : Matrix n n ℝ)) := by
      have hpos : p_jj (matToVec (C.val : Matrix n n ℝ)) ≠ 0 := by
        change (C.val : Matrix n n ℝ) j j ≠ 0; rw [hCj]; exact one_ne_zero
      refine (hp_jj.sqrt hpos).congr_fderiv ?_
      ext h
      have hval : p_jj (matToVec (C.val : Matrix n n ℝ)) = 1 := hCj
      simp only [smul_apply, smul_eq_mul, hval, Real.sqrt_one]
      ring
    have hprod : HasFDerivAt (fun v : EuclideanSpace ℝ (n × n) ↦
        Real.sqrt (p_ii v) * Real.sqrt (p_jj v))
        (Real.sqrt (p_ii (matToVec (C.val : Matrix n n ℝ))) • ((1 / 2 : ℝ) • p_jj) +
          Real.sqrt (p_jj (matToVec (C.val : Matrix n n ℝ))) • ((1 / 2 : ℝ) • p_ii))
        (matToVec (C.val : Matrix n n ℝ)) := hs_ii.mul hs_jj
    have hprod_ne : Real.sqrt (p_ii (matToVec (C.val : Matrix n n ℝ))) *
        Real.sqrt (p_jj (matToVec (C.val : Matrix n n ℝ))) ≠ 0 := by
      have h1 : p_ii (matToVec (C.val : Matrix n n ℝ)) = 1 := hCi
      have h2 : p_jj (matToVec (C.val : Matrix n n ℝ)) = 1 := hCj
      rw [h1, h2]; norm_num
    have hinv := (hasDerivAt_inv hprod_ne).comp_hasFDerivAt
      (matToVec (C.val : Matrix n n ℝ)) hprod
    have hquot := hp_ij.mul hinv
    have hfun_eq : ((fun v : EuclideanSpace ℝ (n × n) ↦ p_ij v) *
        (fun y : ℝ ↦ y⁻¹) ∘ fun v : EuclideanSpace ℝ (n × n) ↦
          Real.sqrt (p_ii v) * Real.sqrt (p_jj v)) =
        fun v : EuclideanSpace ℝ (n × n) ↦ corrNormalize (vecToMat v) i j := by
      ext v; simp [corrNormalize_apply, p_ij, p_ii, p_jj, div_eq_mul_inv]
    rw [hfun_eq] at hquot
    refine hquot.congr_fderiv ?_
    ext h
    have h1 : p_ii (matToVec (C.val : Matrix n n ℝ)) = 1 := hCi
    have h2 : p_jj (matToVec (C.val : Matrix n n ℝ)) = 1 := hCj
    have h3 : p_ij (matToVec (C.val : Matrix n n ℝ)) = (C.val : Matrix n n ℝ) i j := rfl
    simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul, h1, h2, h3,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      p_ij, p_ii, p_jj, PiLp.proj_apply, matToVec_apply, hCi, hCj, Real.sqrt_one]
    ring
  have hpi := hasFDerivAt_pi.mpr fun p : n × n ↦ h_entry p.1 p.2
  have htoLp :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : n × n ↦ ℝ)).symm.toContinuousLinearMap).hasFDerivAt
      (x := fun p : n × n ↦ corrNormalize (vecToMat (matToVec (C.val : Matrix n n ℝ))) p.1 p.2)
  have hcomp := htoLp.comp (matToVec (C.val : Matrix n n ℝ)) hpi
  refine hcomp.congr_fderiv ?_
  ext h ⟨i, j⟩
  simp [corrNormalizeFDerivCLM, corrNormalizeFDerivLin]

end CorrNormalizeFDeriv

/-! ### 4. Sample Covariance CLT and Delta-Method CLT for `√n (R_n - C)` -/

section SampleCorrelationCLT

private lemma aemeasurable_sampleMean {n Ω : Type*} [Finite n] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hX : ∀ k, AEMeasurable (X k) P) (N : ℕ) :
    AEMeasurable (sampleMean X N) P := by
  have := Fintype.ofFinite n
  exact (measurable_const_smul (N : ℝ)⁻¹).comp_aemeasurable
    (Finset.aemeasurable_fun_sum (Finset.range N) fun k _ ↦ hX k)

private lemma aemeasurable_sampleCovMatrix {n Ω : Type*} [Finite n] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hX : ∀ k, AEMeasurable (X k) P) (N : ℕ) :
    AEMeasurable (fun ω ↦ matToVec (sampleCovMatrix X N ω)) P := by
  have := Fintype.ofFinite n
  refine (WithLp.measurable_toLp (p := 2) (X := n × n → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_)
  refine (measurable_const_mul (N : ℝ)⁻¹).comp_aemeasurable
    (Finset.aemeasurable_fun_sum (Finset.range N) fun k _ ↦ ?_)
  have hi : AEMeasurable (fun ω ↦ X k ω i - sampleMean X N ω i) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp_aemeasurable (hX k)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp_aemeasurable
        (aemeasurable_sampleMean hX N))
  have hj : AEMeasurable (fun ω ↦ X k ω j - sampleMean X N ω j) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp_aemeasurable (hX k)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp_aemeasurable
        (aemeasurable_sampleMean hX N))
  exact hi.mul hj

theorem aemeasurable_sampleCorrMatrix {n Ω : Type*} [Finite n] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hX : ∀ k, AEMeasurable (X k) P) (N : ℕ) :
    AEMeasurable (fun ω ↦ matToVec (sampleCorrMatrix X N ω)) P := by
  have := Fintype.ofFinite n
  have hmeas_norm : Measurable (fun v : EuclideanSpace ℝ (n × n) ↦
      matToVec (corrNormalize (vecToMat v))) := by
    refine (WithLp.measurable_toLp (p := 2) (X := n × n → ℝ)).comp
      (measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_)
    simp only [corrNormalize_apply, vecToMat_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).measurable.div
      ((Real.continuous_sqrt.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (i, i)).measurable).mul
        (Real.continuous_sqrt.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (j, j)).measurable))
  have hcomp : (fun ω ↦ matToVec (sampleCorrMatrix X N ω)) =
      (fun v ↦ matToVec (corrNormalize (vecToMat v))) ∘
        fun ω ↦ matToVec (sampleCovMatrix X N ω) := by
    ext ω; simp [sampleCorrMatrix]
  rw [hcomp]
  exact hmeas_norm.comp_aemeasurable (aemeasurable_sampleCovMatrix hX N)

private lemma integral_finsetSum_real {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ j ∈ s, Integrable (f j) P) :
    ∫ ω, ∑ j ∈ s, f j ω ∂P = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

variable {n Ω Ω' : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

omit [Fintype n] [DecidableEq n] [MeasurableSpace Ω] in
private lemma sampleCovMatrix_sub_avg_outer (X : ℕ → Ω → EuclideanSpace ℝ n) (N : ℕ) (ω : Ω) :
    matToVec (sampleCovMatrix X N ω) =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, outerVec (X k ω) -
        outerVec (sampleMean X N ω) := by
  ext ⟨i, j⟩
  simp only [matToVec_apply, sampleCovMatrix, Matrix.of_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, outerVec_apply]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [sampleMean]
  · have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum_i : ∑ k ∈ Finset.range N, (X k ω).ofLp i = (N : ℝ) * (sampleMean X N ω).ofLp i := by
      simp only [sampleMean, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      field_simp [hN_real]
    have hsum_j : ∑ k ∈ Finset.range N, (X k ω).ofLp j = (N : ℝ) * (sampleMean X N ω).ofLp j := by
      simp only [sampleMean, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      field_simp [hN_real]
    have hexp : ∑ k ∈ Finset.range N,
        ((X k ω).ofLp i - (sampleMean X N ω).ofLp i) *
          ((X k ω).ofLp j - (sampleMean X N ω).ofLp j) =
        (∑ k ∈ Finset.range N, (X k ω).ofLp i * (X k ω).ofLp j) -
          (N : ℝ) * ((sampleMean X N ω).ofLp i * (sampleMean X N ω).ofLp j) := by
      calc
        ∑ k ∈ Finset.range N, ((X k ω).ofLp i - (sampleMean X N ω).ofLp i) *
            ((X k ω).ofLp j - (sampleMean X N ω).ofLp j)
            = (∑ k ∈ Finset.range N, (X k ω).ofLp i * (X k ω).ofLp j) -
              (∑ k ∈ Finset.range N, (X k ω).ofLp i) * (sampleMean X N ω).ofLp j -
              (sampleMean X N ω).ofLp i * (∑ k ∈ Finset.range N, (X k ω).ofLp j) +
              (N : ℝ) * ((sampleMean X N ω).ofLp i * (sampleMean X N ω).ofLp j) := by
              simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
                Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
        _ = _ := by rw [hsum_i, hsum_j]; ring
    rw [hexp]
    field_simp [hN_real]

omit [DecidableEq n] in
private lemma norm_outerVec_le (x : EuclideanSpace ℝ n) :
    ‖outerVec x‖ ≤ ‖x‖ ^ 2 := by
  have h1 : ‖outerVec x‖ ^ 2 = ‖x‖ ^ 4 := by
    rw [EuclideanSpace.norm_sq_eq, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, outerVec_apply, Fintype.sum_prod_type]
    have hmul : ∀ i j : n, (x.ofLp i * x.ofLp j) ^ 2 = x.ofLp i ^ 2 * x.ofLp j ^ 2 := by
      intro i j; ring
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), h1, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

private lemma tendsto_measureReal_norm_sqrt_outerVec_sampleMean_ge
    {C : Matrix n n ℝ} {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep : iIndepFun X P) (hident : ∀ k, HasLaw (X k) (multivariateGaussian 0 C) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤ ‖Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω)‖})
      atTop (𝓝 0) := by
  have hX_ident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(hident k).aemeasurable, (hident 0).aemeasurable,
      (hident k).map_eq.trans (hident 0).map_eq.symm⟩
  have hX_Lp : MemLp (X 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hident 0).aemeasurable).mp
      (by rw [(hident 0).map_eq]; exact memLp_two_id_multivariateGaussian C)
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [(hident 0).integral_eq, integral_id_multivariateGaussian]
  have hscale_mean (N : ℕ) (ω : Ω) :
      Real.sqrt (N : ℝ) • sampleMean X N ω =
        (Real.sqrt (N : ℝ))⁻¹ • ∑ k ∈ Finset.range N, X k ω := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [sampleMean]
    · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      simp only [sampleMean, smul_smul]
      congr 1
      calc
        Real.sqrt (N : ℝ) * (N : ℝ)⁻¹
            = Real.sqrt (N : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) := by
              rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
        _ = (Real.sqrt (N : ℝ))⁻¹ := by
              field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
  have hX_Lp_k (k : ℕ) : MemLp (X k) 2 P := (hX_ident k).memLp_iff.mpr hX_Lp
  have hcoord_Lp (k : ℕ) (i : n) : MemLp (fun ω ↦ X k ω i) 2 P := by
    refine (hX_Lp_k k).norm.mono'
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp_aemeasurable
        (hident k).aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X k ω) i
  have hcoord_mean (k : ℕ) (i : n) : ∫ ω, X k ω i ∂P = 0 := by
    have hproj : ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i) (X k ω) ∂P =
        (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, X k ω ∂P) :=
      ContinuousLinearMap.integral_comp_comm _ ((hX_Lp_k k).integrable one_le_two)
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i) (X k ω) ∂P = 0
    rw [hproj, (hX_ident k).integral_eq, hX_mean, map_zero]
  have hcoord_indep (i : n) : iIndepFun (fun k ω ↦ X k ω i) P :=
    hindep.comp (fun _ x ↦ x i) (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
  have hsum_Lp (N : ℕ) (i : n) :
      MemLp (fun ω ↦ ∑ k ∈ Finset.range N, X k ω i) 2 P := by
    induction Finset.range N using Finset.induction_on with
    | empty => exact (MemLp.zero (p := 2) (μ := P) : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hcoord_Lp a i).add ih
  have hsum_sq_int (N : ℕ) (i : n) :
      Integrable (fun ω ↦ (∑ k ∈ Finset.range N, X k ω i) ^ 2) P :=
    (hsum_Lp N i).integrable_sq
  have hsum_sq_integral (N : ℕ) (i : n) :
      ∫ ω, (∑ k ∈ Finset.range N, X k ω i) ^ 2 ∂P = (N : ℝ) * ∫ ω, X 0 ω i ^ 2 ∂P := by
    have hexp : ∀ ω, (∑ k ∈ Finset.range N, X k ω i) ^ 2 =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N, X k ω i * X l ω i := fun ω ↦ by
      simp only [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [integral_finsetSum_real P (Finset.range N)
      (fun k ω ↦ ∑ l ∈ Finset.range N, X k ω i * X l ω i)
      (fun k _ ↦ integrable_finsetSum (Finset.range N) fun l _ ↦
        (hcoord_Lp k i).integrable_mul (hcoord_Lp l i))]
    have hinner : ∀ k ∈ Finset.range N,
        (∫ ω, ∑ l ∈ Finset.range N, X k ω i * X l ω i ∂P) = ∫ ω, X 0 ω i ^ 2 ∂P := by
      intro k hk
      rw [integral_finsetSum_real P (Finset.range N) (fun l ω ↦ X k ω i * X l ω i)
        (fun l _ ↦ (hcoord_Lp k i).integrable_mul (hcoord_Lp l i))]
      rw [Finset.sum_eq_single k]
      · have hid_sq : IdentDistrib (fun ω ↦ X k ω i * X k ω i) (fun ω ↦ X 0 ω i ^ 2) P P := by
          have h1 : IdentDistrib (fun ω ↦ X k ω i ^ 2) (fun ω ↦ X 0 ω i ^ 2) P P :=
            ((hX_ident k).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable).comp
              (measurable_id.pow_const 2)
          simpa only [sq] using h1
        exact hid_sq.integral_eq
      · intro l _ hlk
        have hind : IndepFun (fun ω ↦ X k ω i) (fun ω ↦ X l ω i) P :=
          (hcoord_indep i).indepFun hlk.symm
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
          ((hcoord_Lp k i).aestronglyMeasurable) ((hcoord_Lp l i).aestronglyMeasurable),
          hcoord_mean k i, hcoord_mean l i, mul_zero]
      · intro hnk; exact False.elim (hnk hk)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let C₂ : ℝ := ∫ ω, ‖X 0 ω‖ ^ 2 ∂P
  have hbound : ∀ᶠ N : ℕ in atTop,
      P.real {ω | ε ≤ ‖Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω)‖} ≤
        C₂ / (ε * Real.sqrt (N : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    let f : Ω → ℝ := fun ω ↦ ‖Real.sqrt (N : ℝ) • sampleMean X N ω‖ ^ 2
    have hf_eq : f = fun ω ↦ (N : ℝ)⁻¹ * ∑ i : n, (∑ k ∈ Finset.range N, X k ω i) ^ 2 := by
      ext ω
      dsimp only [f]
      rw [hscale_mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        mul_pow, inv_pow, Real.sq_sqrt hN_pos.le, EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, Real.norm_eq_abs, sq_abs]
    have hf_int : Integrable f P := by
      rw [hf_eq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ hsum_sq_int N i).const_mul _
    have hf_integral : ∫ ω, f ω ∂P = C₂ := by
      rw [hf_eq, integral_const_mul,
        integral_finsetSum_real P Finset.univ _ fun i _ ↦ hsum_sq_int N i]
      simp_rw [hsum_sq_integral N]
      rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      dsimp only [C₂]
      have hnorm_sq : (fun ω ↦ ‖X 0 ω‖ ^ 2) = fun ω ↦ ∑ i : n, X 0 ω i ^ 2 := by
        ext ω
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, integral_finsetSum_real P Finset.univ _ fun i _ ↦ (hcoord_Lp 0 i).integrable_sq]
    have hsub : {ω | ε ≤ ‖Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω)‖} ⊆
        {ω | ε * Real.sqrt (N : ℝ) ≤ f ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hsqrt_pos.le] at hω
      have h1 : ε ≤ Real.sqrt (N : ℝ) * ‖sampleMean X N ω‖ ^ 2 :=
        hω.trans (mul_le_mul_of_nonneg_left (norm_outerVec_le _) hsqrt_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
      have h3 : Real.sqrt (N : ℝ) * ‖sampleMean X N ω‖ ^ 2 * Real.sqrt (N : ℝ) = f ω := by
        dsimp only [f]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le]
        ring
      simpa only [Set.mem_ofPred_eq, h3] using h2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) hf_int (ε * Real.sqrt (N : ℝ))
    rw [hf_integral] at hmarkov
    have hmono : P.real {ω | ε ≤ ‖Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω)‖} ≤
        P.real {ω | ε * Real.sqrt (N : ℝ) ≤ f ω} := measureReal_mono hsub
    have hden_pos : 0 < ε * Real.sqrt (N : ℝ) := mul_pos hε hsqrt_pos
    exact hmono.trans ((le_div_iff₀' hden_pos).mpr hmarkov)
  have htendsto_upper : Tendsto (fun N : ℕ ↦ C₂ / (ε * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    have hden : Tendsto (fun N : ℕ ↦ ε * Real.sqrt (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hden
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound htendsto_upper

/-- **Central limit theorem for the sample covariance matrix under `multivariateGaussian 0 C`**:
$\sqrt{N}\,\mathrm{matToVec}(\hat\Sigma_N - C) \xrightarrow{d}
\mathcal{N}(0, \Gamma(C))$. -/
theorem tendstoInDistribution_sampleCovMatrix_multivariateGaussian
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep : iIndepFun X P) (hident : ∀ k, HasLaw (X k) (multivariateGaussian 0 C) P)
    {Z : Ω' → EuclideanSpace ℝ (n × n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (wishartCovMatrix C)) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • (matToVec (sampleCovMatrix X N ω) - matToVec C))
      atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (n × n) := fun k ω ↦ outerVec (X k ω)
  have houter_meas : Measurable (outerVec : EuclideanSpace ℝ n → EuclideanSpace ℝ (n × n)) := by
    refine (WithLp.measurable_toLp (p := 2) (X := n × n → ℝ)).comp
      (measurable_pi_iff.mpr fun ⟨i, j⟩ ↦ ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ outerVec) (fun _ ↦ houter_meas)
  have hY_law (k : ℕ) : HasLaw (Y k) ((multivariateGaussian 0 C).map outerVec) P := by
    refine ⟨houter_meas.comp_aemeasurable (hident k).aemeasurable, ?_⟩
    change P.map (outerVec ∘ X k) = _
    rw [← AEMeasurable.map_map_of_aemeasurable houter_meas.aemeasurable (hident k).aemeasurable,
      (hident k).map_eq]
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    ⟨(hY_law k).aemeasurable, (hY_law 0).aemeasurable,
      (hY_law k).map_eq.trans (hY_law 0).map_eq.symm⟩
  have hY_Lp : MemLp (Y 0) 2 P := by
    have h1 : MemLp outerVec 2 (P.map (X 0)) := by
      rw [(hident 0).map_eq]; exact memLp_outerVec_multivariateGaussian C
    exact (memLp_map_measure_iff h1.aestronglyMeasurable (hident 0).aemeasurable).mp h1
  have hY_mean : ∫ ω, Y 0 ω ∂P = matToVec C := by
    change ∫ ω, outerVec (X 0 ω) ∂P = matToVec C
    rw [← integral_map (hident 0).aemeasurable houter_meas.aestronglyMeasurable,
      (hident 0).map_eq, integral_outerVec_multivariateGaussian hC]
  have hY_cov : TauCeti.covMatrix (P.map (Y 0)) = wishartCovMatrix C := by
    rw [(hY_law 0).map_eq, covMatrix_outerVec_multivariateGaussian hC]
  have hclt_raw := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_ident hY_Lp (hY_cov ▸ hZ)
  have hscale_Y (N : ℕ) (ω : Ω) :
      Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Y k ω - matToVec C) =
        (Real.sqrt (N : ℝ))⁻¹ •
          (∑ k ∈ Finset.range N, Y k ω - (N : ℝ) • ∫ ω', Y 0 ω' ∂P) := by
    rw [hY_mean]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hrt : Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
        calc
          Real.sqrt (N : ℝ) * (N : ℝ)⁻¹
              = Real.sqrt (N : ℝ) * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) := by
                rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
          _ = (Real.sqrt (N : ℝ))⁻¹ := by
                field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
      have hrt2 : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
        calc
          (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ)
              = (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
                rw [Real.mul_self_sqrt hN_pos.le]
          _ = Real.sqrt (N : ℝ) := by
                field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
      rw [smul_sub, smul_sub, smul_smul, smul_smul, hrt, hrt2]
  have hclt_avg : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Y k ω - matToVec C))
      atTop Z (fun _ ↦ P) P' := by
    simpa only [hscale_Y] using hclt_raw
  have hdiff_eq (N : ℕ) (ω : Ω) :
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Y k ω - matToVec C)) -
        (Real.sqrt (N : ℝ) • (matToVec (sampleCovMatrix X N ω) - matToVec C)) =
        Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω) := by
    rw [sampleCovMatrix_sub_avg_outer]
    simp only [Y, ← smul_sub]
    congr 1
    abel
  have hmeas_target (N : ℕ) :
      AEMeasurable
        (fun ω ↦ Real.sqrt (N : ℝ) • (matToVec (sampleCovMatrix X N ω) - matToVec C)) P :=
    (measurable_const_smul _).comp_aemeasurable
      ((aemeasurable_sampleCovMatrix (fun k ↦ (hident k).aemeasurable) N).sub_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_avg hmeas_target fun ε hε ↦ ?_
  have hdist_eq (N : ℕ) :
      {ω : Ω | ε ≤ dist
        (Real.sqrt (N : ℝ) • (matToVec (sampleCovMatrix X N ω) - matToVec C))
        (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Y k ω - matToVec C))} =
      {ω : Ω | ε ≤ ‖Real.sqrt (N : ℝ) • outerVec (sampleMean X N ω)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dist_eq_norm]
    rw [norm_sub_rev, hdiff_eq N ω]
  simp_rw [hdist_eq]
  exact tendsto_measureReal_norm_sqrt_outerVec_sampleMean_ge hindep hident hε

/-- **Delta-method central limit theorem for the sample correlation matrix `R_N`**:
for i.i.d. observations from $\mathcal{N}_p(0, C)$ with $C \in \mathrm{Cor}_+(p)$,
$\sqrt{N}\,\mathrm{matToVec}(R_N - C) \xrightarrow{d} D\Phi(C)(Z)$ where
$Z \sim \mathcal{N}(0, \Gamma(C))$. -/
theorem tendstoInDistribution_sampleCorrMatrix_multivariateGaussian
    (C : Matrix.PosDefCorrMatrix n) {X : ℕ → Ω → EuclideanSpace ℝ n}
    (hindep : iIndepFun X P) (hident : ∀ k, HasLaw (X k) (multivariateGaussian 0 C.val.val) P)
    {Z : Ω' → EuclideanSpace ℝ (n × n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (wishartCovMatrix (C.val : Matrix n n ℝ))) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦
        Real.sqrt (N : ℝ) • (matToVec (sampleCorrMatrix X N ω) - matToVec (C.val : Matrix n n ℝ)))
      atTop (fun ω' ↦ corrNormalizeFDerivCLM (C.val : Matrix n n ℝ) (Z ω')) (fun _ ↦ P) P' := by
  let g : EuclideanSpace ℝ (n × n) → EuclideanSpace ℝ (n × n) :=
    fun v ↦ matToVec (corrNormalize (vecToMat v))
  have hgC : g (matToVec (C.val : Matrix n n ℝ)) = matToVec (C.val : Matrix n n ℝ) := by
    simp only [g, vecToMat_matToVec]
    congr 1
    ext i j
    simp only [corrNormalize_apply, C.diag_eq_one, Real.sqrt_one, mul_one, div_one]
  have hcov_clt := tendstoInDistribution_sampleCovMatrix_multivariateGaussian
    C.val.prop.posSemidef hindep hident hZ
  have hgY (N : ℕ) : AEMeasurable (fun ω ↦ g (matToVec (sampleCovMatrix X N ω))) P := by
    simpa only [g, vecToMat_matToVec, sampleCorrMatrix] using
      aemeasurable_sampleCorrMatrix (fun k ↦ (hident k).aemeasurable) N
  have hdelta := hcov_clt.smul_sub_of_hasFDerivAt
    (r := fun N : ℕ ↦ Real.sqrt (N : ℝ))
    (Y := fun N ω ↦ matToVec (sampleCovMatrix X N ω))
    (θ := matToVec (C.val : Matrix n n ℝ))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hgY
    (hasFDerivAt_corrNormalize C)
  simpa only [g, vecToMat_matToVec, sampleCorrMatrix, hgC] using hdelta

end SampleCorrelationCLT

end Papers.arxiv_2608_27209
