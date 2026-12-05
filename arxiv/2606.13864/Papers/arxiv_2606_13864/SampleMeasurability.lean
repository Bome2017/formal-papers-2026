module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13864.MatrixCalculus
public import Papers.arxiv_2606_13864.Inference
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Sample Sequences, Spectral Measurability, and Sample-Mean Remainder Bounds

This module provides the sample-sequence definitions, positive semidefiniteness, scale-location
invariance, Borel measurability of spectral and asymptotic-covariance maps, and $L^2$/Markov
sample-mean remainder bounds supporting the asymptotic normality theorems of `arXiv:2606.13864v1`
(*The Generalized Fisher Transformation: Finite-Sample Properties and Inference* by Ilya Archakov
and Peter Reinhard Hansen) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.13864».sampleMeanSeq`, `Papers.«arxiv-2606.13864».sampleCovSeq`,
  `Papers.«arxiv-2606.13864».sampleCorrSeq`: sample mean, covariance, and correlation sequences.
* `Papers.«arxiv-2606.13864».isCorrelationMatrix_covToCorr`,
  `Papers.«arxiv-2606.13864».posSemidef_sampleCovSeq`,
  `Papers.«arxiv-2606.13864».posSemidef_sampleCorrSeq`,
  `Papers.«arxiv-2606.13864».sampleCorrSeq_affine_diag`: structural and invariance properties.
* `Papers.«arxiv-2606.13864».measurable_matrixLog`,
  `Papers.«arxiv-2606.13864».measurable_covToCorr`,
  `Papers.«arxiv-2606.13864».measurable_expJacobian`,
  `Papers.«arxiv-2606.13864».measurable_posDefInvSqrt`,
  `Papers.«arxiv-2606.13864».measurable_avarRho`,
  `Papers.«arxiv-2606.13864».measurable_avarPhi`,
  `Papers.«arxiv-2606.13864».measurable_avarGft`: Borel measurability of spectral and plug-in
  covariance mappings.
* `Papers.«arxiv-2606.13864».aemeasurable_sampleCovSeq`,
  `Papers.«arxiv-2606.13864».aemeasurable_sampleCorrSeq`: almost-everywhere measurability of
  sample covariance and sample correlation matrix sequences.
* `Papers.«arxiv-2606.13864».sampleCovSeq_eq_sub_mean_outer`,
  `Papers.«arxiv-2606.13864».integral_norm_sq_sampleMeanSeq_sub`,
  `Papers.«arxiv-2606.13864».tendsto_measure_dist_sampleCovSeq_sub_sum`: parallel-axis identity
  and $o_p(1)$ Markov bound for replacing the sample mean by the population mean.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 2 (lines 125–152): sample correlation matrices and asymptotic variance matrices.
  * Appendix A (lines 825–836) and Appendix B (lines 895–932): sample covariance and sample
    correlation estimator sequences and measurability infrastructure.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Kronecker ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Sample Mean, Sample Covariance, and Sample Correlation Sequences -/

/-- Sample mean sequence $\bar{X}_T = \tfrac{1}{T}\sum_{t=0}^{T-1} X_t$ of a sequence of
$\mathbb{R}^n$-valued random vectors. -/
def sampleMeanSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp))

theorem sampleMeanSeq_def {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (ω : Ω) :
    sampleMeanSeq X T ω = WithLp.toLp 2 (sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp)) := by
  rfl

@[simp, grind =]
theorem sampleMeanSeq_apply {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (ω : Ω) (i : Fin n) :
    sampleMeanSeq X T ω i = (T : ℝ)⁻¹ * ∑ t : Fin T, X t.1 ω i := by
  simp [sampleMeanSeq_def, sampleMean_def, Finset.sum_apply]

/-- Sample covariance matrix sequence $\hat{\Sigma}_T = \tfrac{1}{T}\sum_{t=0}^{T-1}
(X_t - \bar{X}_T)(X_t - \bar{X}_T)'$. -/
def sampleCovSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  sampleCov (fun t : Fin T ↦ (X t.1 ω).ofLp)

theorem sampleCovSeq_def {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (ω : Ω) :
    sampleCovSeq X T ω = sampleCov (fun t : Fin T ↦ (X t.1 ω).ofLp) := by
  rfl

@[simp, grind =]
theorem sampleCovSeq_zero {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCovSeq X 0 ω = 0 := by
  simp [sampleCovSeq_def, sampleCov_def]

/-- Sample correlation matrix sequence $\hat{C}_T = \mathrm{covToCorr}(\hat{\Sigma}_T)$. -/
def sampleCorrSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  sampleCorr (fun t : Fin T ↦ (X t.1 ω).ofLp)

theorem sampleCorrSeq_def {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ)
    (ω : Ω) :
    sampleCorrSeq X T ω = sampleCorr (fun t : Fin T ↦ (X t.1 ω).ofLp) := by
  rfl

@[simp, grind =]
theorem sampleCorrSeq_zero {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCorrSeq X 0 ω = 0 := by
  ext i j
  simp [sampleCorrSeq_def, sampleCorr_def, Matrix.covToCorr_apply, sampleCov_def]

/-- Any positive-definite covariance matrix maps to a positive-definite correlation matrix under
`Matrix.covToCorr`. -/
theorem isCorrelationMatrix_covToCorr {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsCorrelationMatrix (Matrix.covToCorr S) :=
  ⟨hS.posDef_covToCorr, hS.isStandardized_covToCorr⟩

/-- For any finite sample, `sampleCovSeq X T ω` is positive semidefinite. -/
theorem posSemidef_sampleCovSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : Ω) :
    (sampleCovSeq X T ω).PosSemidef := by
  rw [sampleCovSeq_def, sampleCov_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Matrix.posSemidef_sum Finset.univ fun t _ ↦ ?_
  have hv :
      Matrix.vecMulVec ((X t.1 ω).ofLp - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp))
        ((X t.1 ω).ofLp - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp)) =
      Matrix.vecMulVec ((X t.1 ω).ofLp - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp))
        (star ((X t.1 ω).ofLp - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp))) := rfl
  rw [hv]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- For any finite sample, `sampleCovSeq X T ω` is Hermitian (symmetric). -/
theorem isHermitian_sampleCovSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : Ω) :
    (sampleCovSeq X T ω).IsHermitian :=
  (posSemidef_sampleCovSeq X T ω).isHermitian

/-- For any finite sample, `sampleCorrSeq X T ω` is positive semidefinite. -/
theorem posSemidef_sampleCorrSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : Ω) :
    (sampleCorrSeq X T ω).PosSemidef := by
  rw [sampleCorrSeq_def, sampleCorr_def, ← sampleCovSeq_def, Matrix.covToCorr_def]
  have hD : (Matrix.varDiagInvSqrt (sampleCovSeq X T ω))ᴴ =
      Matrix.varDiagInvSqrt (sampleCovSeq X T ω) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_varDiagInvSqrt _
  have h := (posSemidef_sampleCovSeq X T ω).mul_mul_conjTranspose_same
    (Matrix.varDiagInvSqrt (sampleCovSeq X T ω))
  rwa [hD] at h

/-- For any finite sample, `sampleCorrSeq X T ω` is Hermitian (symmetric). -/
theorem isHermitian_sampleCorrSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : Ω) :
    (sampleCorrSeq X T ω).IsHermitian :=
  (posSemidef_sampleCorrSeq X T ω).isHermitian

/-- Symmetrizing `sampleCorrSeq X T ω` leaves it unchanged. -/
@[simp, grind =]
theorem symmPart_sampleCorrSeq {Ω : Type*} {n : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (T : ℕ) (ω : Ω) :
    symmPart (sampleCorrSeq X T ω) = sampleCorrSeq X T ω :=
  symmPart_eq_self_of_isHermitian (isHermitian_sampleCorrSeq X T ω)

/-- Positive diagonal scale-location invariance of `sampleCorrSeq` for all $T \in \mathbb{N}$
(including $T = 0$). -/
theorem sampleCorrSeq_affine_diag {Ω : Type*} {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (b : EuclideanSpace ℝ (Fin n)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (T : ℕ) (ω : Ω) :
    sampleCorrSeq (fun t ω' ↦ (Matrix.diagonal d).toEuclideanLin (X t ω') + b) T ω =
      sampleCorrSeq X T ω := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    rw [sampleCorrSeq_def, sampleCorrSeq_def]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      sampleCorr_affine_diag hd b.ofLp (fun t : Fin T ↦ (X t.1 ω).ofLp)

/-! ### 2. Borel Measurability of Spectral and Plug-In Covariance Mappings -/

/-- Borel measurability of the matrix logarithm `matrixLog` on all $n \times n$ real matrices. -/
theorem measurable_matrixLog {n : ℕ} :
    Measurable (matrixLog (n := n)) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    (t ^ 2 / (t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2))) *
      Real.log (t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2)) / 2
  have hF_cont : ∀ k, Continuous (F k) := fun k ↦ by
    have hpos : ∀ t : ℝ, 0 < t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2) := fun t ↦ by positivity
    refine (((continuous_pow 2).div
      ((continuous_pow 2).add continuous_const) (fun t ↦ (hpos t).ne')).mul
      (((continuous_pow 2).add continuous_const).log (fun t ↦ (hpos t).ne'))).div_const 2
  have hF_lim : ∀ t : ℝ, Tendsto (fun k ↦ F k t) atTop (𝓝 (Real.log t)) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht
      simp [F]
    · have hε : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.pow 2
      have hden : Tendsto (fun k : ℕ ↦ t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2)) atTop (𝓝 (t ^ 2)) := by
        simpa using tendsto_const_nhds.add hε
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have hfrac :
          Tendsto (fun k : ℕ ↦ t ^ 2 / (t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2))) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := t ^ 2)).div hden ht2
        rw [div_self ht2] at h
        exact h
      have hlog :
          Tendsto (fun k : ℕ ↦ Real.log (t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2))) atTop
            (𝓝 (Real.log (t ^ 2))) :=
        (Real.continuousAt_log ht2).tendsto.comp hden
      have hprod := (hfrac.mul hlog).div_const (2 : ℝ)
      have hval : (1 * Real.log (t ^ 2)) / 2 = Real.log t := by
        rw [one_mul, Real.log_pow]
        ring
      rwa [hval] at hprod
  have hcfc : Measurable (cfc Real.log : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    TauCeti.measurable_matrix_cfc_of_tendsto hF_cont hF_lim
  exact hcfc

/-- Conjugation formula for `cfc f` on a diagonally conjugated Hermitian matrix. -/
private lemma cfc_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal d * Uᵀ) = U * Matrix.diagonal (f ∘ d) * Uᵀ := by
  have hM : (U * Matrix.diagonal d * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hD : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hinter : (U * Matrix.diagonal d * Uᵀ) * U = U * Matrix.diagonal d := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUtU, Matrix.mul_one]
  have hcomm := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hM hD hinter f
  have hcfc_diag : cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
    apply Matrix.toEuclideanLin.injective
    apply (EuclideanSpace.basisFun m ℝ).toBasis.ext
    intro i
    have hi : (Matrix.diagonal d).toEuclideanLin ((EuclideanSpace.basisFun m ℝ).toBasis i) =
        d i • (EuclideanSpace.basisFun m ℝ).toBasis i := by
      ext j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
    rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hi]
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  calc cfc f (U * Matrix.diagonal d * Uᵀ)
    _ = (cfc f (U * Matrix.diagonal d * Uᵀ) * U) * Uᵀ := by
      rw [Matrix.mul_assoc (cfc f _), hUUt, Matrix.mul_one]
    _ = (U * cfc f (Matrix.diagonal d)) * Uᵀ := by rw [hcomm]
    _ = U * Matrix.diagonal (f ∘ d) * Uᵀ := by rw [hcfc_diag]

/-- Spectral representation of `matrixLog C` for any Hermitian matrix $C$ (including singular or
indefinite matrices, via `Real.log` totalization). -/
private lemma matrixLog_spectral_of_isHermitian {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) :
    matrixLog C =
      symmEigenvectorMatrix C * Matrix.diagonal (Real.log ∘ symmEigenvalues C) *
        (symmEigenvectorMatrix C)ᵀ := by
  rw [matrixLog_def]
  conv_lhs => rw [spectral_decomposition hC]
  exact cfc_conj_diagonal (symmEigenvectorMatrix_mul_transpose_self C)
    (symmEigenvectorMatrix_transpose_mul_self C) (symmEigenvalues C) Real.log

/-- Borel measurability of the Kronecker product `M ↦ M ⊗ₖ A` for constant $A$. -/
private lemma measurable_kronecker_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⊗ₖ A) :=
  Measurable.of_eval_matrix _ fun p q ↦
    (Matrix.measurable_apply (i := p.1) (j := q.1)).mul measurable_const

/-- Borel measurability of the Kronecker product `M ↦ A ⊗ₖ M` for constant $A$. -/
private lemma measurable_kronecker_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ A ⊗ₖ M) :=
  Measurable.of_eval_matrix _ fun p q ↦
    measurable_const.mul (Matrix.measurable_apply (i := p.2) (j := q.2))

/-- Borel measurability of entrywise matrix addition. -/
private lemma measurable_matrix_add {α m k : Type*} [MeasurableSpace α]
    {f g : α → Matrix m k ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x + g x) :=
  Measurable.of_eval_matrix _ fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).add
      ((Matrix.measurable_apply (i := i) (j := j)).comp hg)

/-- Borel measurability of entrywise matrix subtraction. -/
private lemma measurable_matrix_sub {α m k : Type*} [MeasurableSpace α]
    {f g : α → Matrix m k ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x - g x) :=
  Measurable.of_eval_matrix _ fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp hg)

/-- Borel measurability of `Matrix.covToCorr` on all $n \times n$ real matrices. -/
theorem measurable_covToCorr {n : ℕ} :
    Measurable (Matrix.covToCorr : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [Matrix.covToCorr_apply]
  exact ((Real.continuous_sqrt.measurable.comp
    (Matrix.measurable_apply (i := i) (j := i))).inv.mul
    (Matrix.measurable_apply (i := i) (j := j))).mul
    (Real.continuous_sqrt.measurable.comp
      (Matrix.measurable_apply (i := j) (j := j))).inv

/-- Borel measurability of the matrix-exponential Jacobian `expJacobian` on all $n \times n$ real
matrices. -/
theorem measurable_expJacobian {n : ℕ} :
    Measurable (expJacobian (n := n)) := by
  let Ma : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun C ↦ C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let Mb : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun C ↦ (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C
  let D : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun C ↦ Ma C - Mb C
  let L : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun C ↦ matrixLog C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) -
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ matrixLog C
  let P0 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ →
      Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    cfc (({(0 : ℝ)} : Set ℝ).indicator 1)
  let pinv : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ →
      Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    cfc (fun x : ℝ ↦ x⁻¹)
  let g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun C ↦ P0 (D C) * Ma C + D C * pinv (L C)
  have hMa_meas : Measurable Ma := measurable_kronecker_left 1
  have hMb_meas : Measurable Mb := measurable_kronecker_right 1
  have hD_meas : Measurable D := measurable_matrix_sub hMa_meas hMb_meas
  have hL_meas : Measurable L :=
    measurable_matrix_sub ((measurable_kronecker_left 1).comp measurable_matrixLog)
      ((measurable_kronecker_right 1).comp measurable_matrixLog)
  have hP0_meas : Measurable P0 :=
    TauCeti.measurable_matrix_cfc_indicator (isClosed_singleton (x := (0 : ℝ)))
  have hpinv_meas : Measurable pinv := by
    let F : ℕ → ℝ → ℝ := fun k t ↦ t / (t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2))
    have hF_cont : ∀ k, Continuous (F k) := fun k ↦
      continuous_id.div ((continuous_pow 2).add continuous_const) fun t ↦ by positivity
    have hF_lim : ∀ t : ℝ, Tendsto (fun k ↦ F k t) atTop (𝓝 t⁻¹) := fun t ↦ by
      by_cases ht : t = 0
      · subst ht; simp [F]
      · have hε : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹) ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using h1.pow 2
        have hden : Tendsto (fun k : ℕ ↦ t ^ 2 + (((k + 1 : ℝ)⁻¹) ^ 2)) atTop (𝓝 (t ^ 2)) := by
          simpa using tendsto_const_nhds.add hε
        have hlim := (tendsto_const_nhds (x := t)).div hden (pow_ne_zero 2 ht)
        have hval : t / t ^ 2 = t⁻¹ := by field_simp [ht]
        rwa [hval] at hlim
    exact TauCeti.measurable_matrix_cfc_of_tendsto hF_cont hF_lim
  have hg_meas : Measurable g :=
    measurable_matrix_add ((hP0_meas.comp hD_meas).mul hMa_meas)
      (hD_meas.mul (hpinv_meas.comp hL_meas))
  have hHerm_set : MeasurableSet {C : Matrix (Fin n) (Fin n) ℝ | C.IsHermitian} := by
    have hclosed : IsClosed {C : Matrix (Fin n) (Fin n) ℝ | C.IsHermitian} := by
      have heq : {C : Matrix (Fin n) (Fin n) ℝ | C.IsHermitian} = {C | Cᵀ = C} := by
        ext C
        simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      rw [heq]
      exact isClosed_eq continuous_id.matrix_transpose continuous_id
    exact hclosed.measurableSet
  have hpiece : expJacobian (n := n) =
      Set.piecewise {C : Matrix (Fin n) (Fin n) ℝ | C.IsHermitian} g (fun _ ↦ 1) := by
    funext C
    by_cases hC : C.IsHermitian
    · rw [Set.piecewise_eq_of_mem _ _ _ hC]
      set Q := symmEigenvectorMatrix C
      set d := symmEigenvalues C
      set U := Q ⊗ₖ Q
      have hUUt : U * Uᵀ = 1 := by
        rw [show U = Q ⊗ₖ Q from rfl, Matrix.transpose_kronecker]
        exact symmEigenvectorMatrix_kronecker_mul_transpose_self C
      have hUtU : Uᵀ * U = 1 := by
        rw [show U = Q ⊗ₖ Q from rfl, Matrix.transpose_kronecker]
        exact symmEigenvectorMatrix_kronecker_transpose_mul_self C
      have hUt : Uᵀ = Qᵀ ⊗ₖ Qᵀ := by simp [U, Matrix.transpose_kronecker]
      have hdiag_kronecker_one : ∀ v : Fin n → ℝ,
          Matrix.diagonal v ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
            Matrix.diagonal fun ij : Fin n × Fin n ↦ v ij.1 := by
        intro v
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
          Prod.mk.injEq]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      have hone_kronecker_diag : ∀ v : Fin n → ℝ,
          (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal v =
            Matrix.diagonal fun ij : Fin n × Fin n ↦ v ij.2 := by
        intro v
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
          Prod.mk.injEq]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      have hMa_eq : Ma C = U * Matrix.diagonal (fun ij : Fin n × Fin n ↦ d ij.1) * Uᵀ := by
        dsimp only [Ma]
        conv_lhs => rw [spectral_decomposition hC, ← symmEigenvectorMatrix_mul_transpose_self C]
        have h1 : Q * Qᵀ = Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ := by rw [Matrix.mul_one]
        rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hdiag_kronecker_one, ← hUt]
      have hMb_eq : Mb C = U * Matrix.diagonal (fun ij : Fin n × Fin n ↦ d ij.2) * Uᵀ := by
        dsimp only [Mb]
        conv_lhs => rw [spectral_decomposition hC, ← symmEigenvectorMatrix_mul_transpose_self C]
        have h1 : Q * Qᵀ = Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ := by rw [Matrix.mul_one]
        rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hone_kronecker_diag, ← hUt]
      have hD_eq : D C = U * Matrix.diagonal (fun ij : Fin n × Fin n ↦ d ij.1 - d ij.2) * Uᵀ := by
        rw [show D C = Ma C - Mb C from rfl, hMa_eq, hMb_eq, ← Matrix.sub_mul, ← Matrix.mul_sub,
          ← Matrix.diagonal_sub]
      have hLa_eq :
          matrixLog C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
            U * Matrix.diagonal (fun ij : Fin n × Fin n ↦ Real.log (d ij.1)) * Uᵀ := by
        conv_lhs =>
          rw [matrixLog_spectral_of_isHermitian hC, ← symmEigenvectorMatrix_mul_transpose_self C]
        have h1 : Q * Qᵀ = Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ := by rw [Matrix.mul_one]
        rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hdiag_kronecker_one, ← hUt]
        rfl
      have hLb_eq :
          (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ matrixLog C =
            U * Matrix.diagonal (fun ij : Fin n × Fin n ↦ Real.log (d ij.2)) * Uᵀ := by
        conv_lhs =>
          rw [matrixLog_spectral_of_isHermitian hC, ← symmEigenvectorMatrix_mul_transpose_self C]
        have h1 : Q * Qᵀ = Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ := by rw [Matrix.mul_one]
        rw [h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hone_kronecker_diag, ← hUt]
        rfl
      have hL_eq :
          L C = U * Matrix.diagonal (fun ij : Fin n × Fin n ↦
            Real.log (d ij.1) - Real.log (d ij.2)) * Uᵀ := by
        rw [show L C = matrixLog C ⊗ₖ 1 - 1 ⊗ₖ matrixLog C from rfl, hLa_eq, hLb_eq,
          ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      have hP0_eq :
          P0 (D C) =
            U * Matrix.diagonal (fun ij : Fin n × Fin n ↦
              if d ij.1 = d ij.2 then (1 : ℝ) else 0) * Uᵀ := by
        rw [show P0 (D C) = cfc (({(0 : ℝ)} : Set ℝ).indicator 1) (D C) from rfl, hD_eq,
          cfc_conj_diagonal hUUt hUtU]
        have hfn : (({(0 : ℝ)} : Set ℝ).indicator 1 ∘ fun ij : Fin n × Fin n ↦ d ij.1 - d ij.2) =
            fun ij : Fin n × Fin n ↦ if d ij.1 = d ij.2 then (1 : ℝ) else 0 := by
          funext ij
          simp only [Function.comp_apply, Set.indicator_apply, Set.mem_singleton_iff,
            Pi.one_apply, sub_eq_zero]
        rw [hfn]
      have hL_pinv :
          pinv (L C) =
            U * Matrix.diagonal (fun ij : Fin n × Fin n ↦
              (Real.log (d ij.1) - Real.log (d ij.2))⁻¹) * Uᵀ := by
        rw [show pinv (L C) = cfc (fun x : ℝ ↦ x⁻¹) (L C) from rfl, hL_eq,
          cfc_conj_diagonal hUUt hUtU]
        rfl
      have hconj_mul : ∀ f₁ f₂ : Fin n × Fin n → ℝ,
          (U * Matrix.diagonal f₁ * Uᵀ) * (U * Matrix.diagonal f₂ * Uᵀ) =
            U * Matrix.diagonal (fun ij ↦ f₁ ij * f₂ ij) * Uᵀ := fun f₁ f₂ ↦ by
        calc (U * Matrix.diagonal f₁ * Uᵀ) * (U * Matrix.diagonal f₂ * Uᵀ)
          _ = U * Matrix.diagonal f₁ * (Uᵀ * U) * Matrix.diagonal f₂ * Uᵀ := by
            simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal f₁ * Matrix.diagonal f₂) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal f₁)]
          _ = U * Matrix.diagonal (fun ij ↦ f₁ ij * f₂ ij) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
      rw [show g C = P0 (D C) * Ma C + D C * pinv (L C) from rfl,
        hP0_eq, hMa_eq, hD_eq, hL_pinv, hconj_mul, hconj_mul,
        ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      rw [expJacobian_def, xiMatrix_def, ← hUt]
      have hfn :
          (fun ij : Fin n × Fin n ↦ logMean (d ij.1) (d ij.2)) =
            (fun ij : Fin n × Fin n ↦
              (if d ij.1 = d ij.2 then (1 : ℝ) else 0) * d ij.1 +
                (d ij.1 - d ij.2) * (Real.log (d ij.1) - Real.log (d ij.2))⁻¹) := by
        funext ij
        simp only [logMean_def, div_eq_mul_inv]
        by_cases hij : d ij.1 = d ij.2 <;> simp [hij]
      rw [hfn]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hC]
      have hCsym : ¬C.IsSymm := fun h ↦
        hC (by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial])
      have hQ : symmEigenvectorMatrix C = 1 := by simp [symmEigenvectorMatrix_def, hCsym]
      have hd : symmEigenvalues C = fun _ ↦ 1 := by simp [symmEigenvalues_def, hCsym]
      rw [expJacobian_def, hQ, xiMatrix_def, hd, Matrix.transpose_one, Matrix.one_kronecker_one,
        Matrix.one_mul, Matrix.mul_one, ← Matrix.diagonal_one]
      congr 1
      ext ij
      exact logMean_self 1
  rw [hpiece]
  exact Measurable.piecewise hHerm_set hg_meas measurable_const

/-- Borel measurability of the symmetric inverse square root `Matrix.posDefInvSqrt` on all
square real matrices. -/
theorem measurable_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Matrix.posDefInvSqrt (ι := ι)) := by
  have heq : Matrix.posDefInvSqrt (ι := ι) =
      fun M : Matrix ι ι ℝ ↦ (CFC.sqrt M)⁻¹ := by
    funext M
    rw [Matrix.posDefInvSqrt_def, Matrix.covSqrt_def]
  rw [heq]
  open scoped Matrix.Norms.L2Operator in
  exact TauCeti.measurable_matrix_inv.comp (CFC.measurable_sqrt (A := Matrix ι ι ℝ))

/-- Borel measurability of `M ↦ asymptoticCovCorr M κ`. -/
private lemma measurable_asymptoticCovCorr {n : ℕ} (κ : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ asymptoticCovCorr M κ) := by
  have hP : Measurable (corrJacobian (n := n)) := by
    have heq : corrJacobian (n := n) = fun M ↦
        1 - (1 / 2 : ℝ) •
          ((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * diagSelectMatrix n) := by
      funext M; exact corrJacobian_def M
    rw [heq]
    have hmul : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) * diagSelectMatrix n) :=
      (measurable_const.mul (measurable_kronecker_right 1)).mul measurable_const
    exact measurable_matrix_sub measurable_const (hmul.const_smul (1 / 2 : ℝ))
  have hKK : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⊗ₖ M) :=
    Measurable.of_eval_matrix _ fun p q ↦
      (Matrix.measurable_apply (i := p.1) (j := q.1)).mul
        (Matrix.measurable_apply (i := p.2) (j := q.2))
  have hPt : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (corrJacobian M)ᵀ) :=
    (Measurable.of_eval_matrix _ fun p q ↦ Matrix.measurable_apply (i := q) (j := p)).comp hP
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ asymptoticCovCorr M κ) = fun M ↦
      (1 + κ) • (corrJacobian M * (M ⊗ₖ M) * (1 + commMatrix n) * (corrJacobian M)ᵀ) := by
    funext M; exact asymptoticCovCorr_def M κ
  rw [heq]
  exact (((hP.mul hKK).mul measurable_const).mul hPt).const_smul (1 + κ)

/-- Borel measurability of `M ↦ avarRho M κ`. -/
theorem measurable_avarRho {n : ℕ} (κ : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarRho M κ) := by
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarRho M κ) =
      fun M ↦ elimMatrix n * asymptoticCovCorr M κ * (elimMatrix n)ᵀ := by
    funext M; exact avarRho_def M κ
  rw [heq]
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp
      (measurable_const.prodMk (measurable_asymptoticCovCorr κ))).prodMk measurable_const)

/-- Borel measurability of `M ↦ avarPhi M κ`. -/
theorem measurable_avarPhi {n : ℕ} (κ : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarPhi M κ) := by
  have hdiag : Measurable (fisherJacobianDiag (n := n)) := by
    refine Measurable.of_eval_matrix _ fun p q ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      simp_rw [fisherJacobianDiag_apply_same]
      exact (measurable_const.sub
        ((Matrix.measurable_apply (i := p.1.1) (j := p.1.2)).pow_const 2)).inv
    · simp_rw [fisherJacobianDiag_apply_of_ne _ hpq]
      exact measurable_const
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarPhi M κ) =
      fun M ↦ fisherJacobianDiag M * avarRho M κ * fisherJacobianDiag M := by
    funext M; exact avarPhi_def M κ
  rw [heq]
  exact (hdiag.mul (measurable_avarRho κ)).mul hdiag

/-- Borel measurability of `M ↦ avarGft M κ`. -/
theorem measurable_avarGft {n : ℕ} (κ : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarGft M κ) := by
  have hinv : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (expJacobian M)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp measurable_expJacobian
  have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ avarGft M κ) =
      fun M ↦ elimMatrix n * ((expJacobian M)⁻¹ * asymptoticCovCorr M κ * (expJacobian M)⁻¹) *
        (elimMatrix n)ᵀ := by
    funext M
    rw [avarGft_def]
    simp only [Matrix.mul_assoc]
  rw [heq]
  have hmid : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      (expJacobian M)⁻¹ * asymptoticCovCorr M κ * (expJacobian M)⁻¹) :=
    (hinv.mul (measurable_asymptoticCovCorr κ)).mul hinv
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (measurable_const.prodMk hmid)).prodMk measurable_const)

/-- Borel measurability of `sampleCovSeq X T` given `AEMeasurable (X t) P`. -/
theorem aemeasurable_sampleCovSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ t, AEMeasurable (X t) P) (T : ℕ) :
    AEMeasurable (sampleCovSeq X T) P := by
  refine (Matrix.ofMeasurableEquiv (m := Fin n) (n := Fin n) (α := ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_)
  have hcoord : ∀ t, AEMeasurable (fun ω ↦ X t ω i) P := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp_aemeasurable (hX t)
  have hcoordj : ∀ t, AEMeasurable (fun ω ↦ X t ω j) P := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp_aemeasurable (hX t)
  have hmean_i : AEMeasurable (fun ω ↦ sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp) i) P := by
    have heq : (fun ω ↦ sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp) i) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X t.1 ω i := by
      funext ω; exact sampleMeanSeq_apply X T ω i
    rw [heq]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ hcoord t.1).const_mul _
  have hmean_j : AEMeasurable (fun ω ↦ sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp) j) P := by
    have heq : (fun ω ↦ sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp) j) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X t.1 ω j := by
      funext ω; exact sampleMeanSeq_apply X T ω j
    rw [heq]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ hcoordj t.1).const_mul _
  have hentry : (fun ω ↦ sampleCovSeq X T ω i j) = fun ω ↦
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        (X t.1 ω i - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp) i) *
        (X t.1 ω j - sampleMean (fun s : Fin T ↦ (X s.1 ω).ofLp) j) := by
    funext ω
    simp [sampleCovSeq_def, sampleCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
  change AEMeasurable (fun ω ↦ sampleCovSeq X T ω i j) P
  rw [hentry]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦
    ((hcoord t.1).sub hmean_i).mul ((hcoordj t.1).sub hmean_j)).const_mul _

/-- Borel measurability of `sampleCorrSeq X T` given `AEMeasurable (X t) P`. -/
theorem aemeasurable_sampleCorrSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ t, AEMeasurable (X t) P) (T : ℕ) :
    AEMeasurable (sampleCorrSeq X T) P :=
  measurable_covToCorr.comp_aemeasurable (aemeasurable_sampleCovSeq hX T)

/-! ### 3. Parallel-Axis Identity and Sample-Mean Remainder Bounds -/

/-- The Euclidean norm of `vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp)` equals `‖v‖ ^ 2`. -/
theorem norm_vecToEuclid_vecMulVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp)‖ = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsum :
      ∑ p : Fin n × Fin n, ‖vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp) p‖ ^ 2 =
        (∑ i : Fin n, ‖v i‖ ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hterm :
        ∑ j : Fin n, ∑ i : Fin n, ‖vecToEuclid (Matrix.vecMulVec v.ofLp v.ofLp) (j, i)‖ ^ 2 =
          ∑ j : Fin n, (‖v j‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [vecToEuclid_apply, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
      ring
    rw [hterm, ← Finset.sum_mul, sq]
  rw [hsum, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Continuity of the outer-product vectorization map `x ↦ WithLp.toLp 2 (x x').vec`. -/
theorem continuous_toLp_vecMulVec {n : ℕ} :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Matrix.vecMulVec x.ofLp x.ofLp).vec) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n ↦ ℝ)).comp
    (continuous_pi fun ⟨j, i⟩ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j))

/-- Algebraic parallel-axis identity for `sampleCovSeq`: for $T \ge 1$,
$\hat{\Sigma}_T = \tfrac{1}{T}\sum_{t=0}^{T-1}(X_t - \mu)(X_t - \mu)' -
(\bar{X}_T - \mu)(\bar{X}_T - \mu)'$. -/
theorem sampleCovSeq_eq_sub_mean_outer {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n))
    {T : ℕ} (hT : 0 < T) (ω : Ω) :
    sampleCovSeq X T ω =
      (T : ℝ)⁻¹ • (∑ t ∈ Finset.range T,
        Matrix.vecMulVec (X t ω - μ).ofLp (X t ω - μ).ofLp) -
      Matrix.vecMulVec (sampleMeanSeq X T ω - μ).ofLp (sampleMeanSeq X T ω - μ).ofLp := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext i j
  simp only [sampleCovSeq_def, sampleCov_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.card_fin, smul_eq_mul,
    Pi.sub_apply, PiLp.sub_apply]
  have hsum_range : ∀ f : ℕ → ℝ, (∑ t : Fin T, f t.1) = ∑ t ∈ Finset.range T, f t :=
    fun f ↦ Fin.sum_univ_eq_sum_range f T
  have hmean_sum (k : Fin n) :
      ∑ t ∈ Finset.range T, (X t ω k - μ k) = (T : ℝ) * (sampleMeanSeq X T ω k - μ k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sampleMeanSeq_apply, Fin.sum_univ_eq_sum_range (fun t ↦ X t ω k) T]
    field_simp [hTne]
  have hsm (k : Fin n) : sampleMean (fun t : Fin T ↦ (X t.1 ω).ofLp) k = sampleMeanSeq X T ω k :=
    rfl
  simp_rw [hsm]
  rw [hsum_range fun t ↦ (X t ω i - sampleMeanSeq X T ω i) * (X t ω j - sampleMeanSeq X T ω j)]
  have hexp :
      ∑ t ∈ Finset.range T,
          (X t ω i - sampleMeanSeq X T ω i) * (X t ω j - sampleMeanSeq X T ω j) =
        (∑ t ∈ Finset.range T, (X t ω i - μ i) * (X t ω j - μ j)) -
        (sampleMeanSeq X T ω j - μ j) * (∑ t ∈ Finset.range T, (X t ω i - μ i)) -
        (sampleMeanSeq X T ω i - μ i) * (∑ t ∈ Finset.range T, (X t ω j - μ j)) +
        (T : ℝ) * ((sampleMeanSeq X T ω i - μ i) * (sampleMeanSeq X T ω j - μ j)) := by
    have hsplit : ∀ t ∈ Finset.range T,
        (X t ω i - sampleMeanSeq X T ω i) * (X t ω j - sampleMeanSeq X T ω j) =
          (X t ω i - μ i) * (X t ω j - μ j) -
          (sampleMeanSeq X T ω j - μ j) * (X t ω i - μ i) -
          (sampleMeanSeq X T ω i - μ i) * (X t ω j - μ j) +
          (sampleMeanSeq X T ω i - μ i) * (sampleMeanSeq X T ω j - μ j) := by
      intro t _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hexp, hmean_sum i, hmean_sum j]
  field_simp [hTne]
  ring

/-- The sample mean $\bar{X}_T$ satisfies $\mathbb{E}[\|\bar{X}_T - \mu\|^2] =
\tfrac{1}{T}\sum_{i} \mathbb{E}[(X_{0,i} - \mu_i)^2]$ for iid $L^2$ vectors. -/
theorem integral_norm_sq_sampleMeanSeq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp2 : MemLp (X 0) 2 P) {T : ℕ} (hT : 0 < T) :
    ∫ ω, ‖sampleMeanSeq X T ω - ∫ ω', X 0 ω' ∂P‖ ^ 2 ∂P =
      (T : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (X 0 ω i - (∫ ω', X 0 ω' ∂P) i) ^ 2 ∂P := by
  set μ : EuclideanSpace ℝ (Fin n) := ∫ ω', X 0 ω' ∂P
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hX_Lp2 : ∀ t, MemLp (X t) 2 P := fun t ↦ (hident t).memLp_iff.mpr hLp2
  have hcoord_Lp2 : ∀ t (i : Fin n), MemLp (fun ω ↦ X t ω i - μ i) 2 P := fun t i ↦ by
    have hci : MemLp (fun ω ↦ X t ω i) 2 P :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).comp_memLp' (hX_Lp2 t)
    exact hci.sub (memLp_const (μ i))
  have hcoord_mean : ∀ t (i : Fin n), ∫ ω, (X t ω i - μ i) ∂P = 0 := fun t i ↦ by
    have hci_int : Integrable (fun ω ↦ X t ω i) P :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integrable_comp
        ((hX_Lp2 t).integrable one_le_two)
    have hmean_t : ∫ ω, X t ω i ∂P = μ i := by
      have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) :=
        PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
      have heq := ((hident t).comp hproj.measurable).integral_eq
      dsimp only [Function.comp_apply] at heq
      rw [heq]
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).integral_comp_comm
        (hLp2.integrable one_le_two)
    rw [integral_sub hci_int (integrable_const _), hmean_t, integral_const, probReal_univ,
      one_smul, sub_self]
  have hnorm_eq : ∀ ω,
      ‖sampleMeanSeq X T ω - μ‖ ^ 2 =
        ∑ i : Fin n, ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sampleMeanSeq_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ X t ω i) T, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    congr 1
    field_simp [hTne]
  have hsum_Lp2 : ∀ i : Fin n,
      MemLp (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) 2 P := fun i ↦ by
    have hS : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, (X t ω i - μ i)) 2 P :=
      memLp_finsetSum (Finset.range T) fun t _ ↦ hcoord_Lp2 t i
    exact hS.const_smul (T : ℝ)⁻¹
  have hcoord_sq_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) ^ 2) P := fun i ↦ by
    have hmul := (hsum_Lp2 i).integrable_mul (hsum_Lp2 i)
    convert hmul using 1
    funext ω; simp [sq]
  have hcoord_eval : ∀ i : Fin n,
      ∫ ω, ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) ^ 2 ∂P =
        (T : ℝ)⁻¹ * ∫ ω, (X 0 ω i - μ i) ^ 2 ∂P := fun i ↦ by
    have hpull :
        (fun ω ↦ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) ^ 2) =
          fun ω ↦ ((T : ℝ)⁻¹) ^ 2 *
            ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T, (X t ω i - μ i) * (X s ω i - μ i) := by
      funext ω
      rw [mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpull, integral_const_mul]
    have hpair_int (t s : ℕ) : Integrable (fun ω ↦ (X t ω i - μ i) * (X s ω i - μ i)) P :=
      (hcoord_Lp2 t i).integrable_mul (hcoord_Lp2 s i)
    rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hpair_int t s]
    have hinner :
        ∑ t ∈ Finset.range T,
            ∫ ω, (∑ s ∈ Finset.range T, (X t ω i - μ i) * (X s ω i - μ i)) ∂P =
          ∑ t ∈ Finset.range T, ∫ ω, (X 0 ω i - μ i) ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [integral_finsetSum _ fun s _ ↦ hpair_int t s, Finset.sum_eq_single t]
      · have hproj : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ (v i - μ i) ^ 2) :=
          (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).pow 2).measurable
        have hsq : (fun ω ↦ (X t ω i - μ i) * (X t ω i - μ i)) =
            fun ω ↦ (X t ω i - μ i) ^ 2 := by funext ω; ring
        rw [hsq]
        exact ((hident t).comp hproj).integral_eq
      · intro s _ hst
        have hproj : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v i - μ i) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).measurable
        have hind_ts : IndepFun (fun ω ↦ X t ω i - μ i) (fun ω ↦ X s ω i - μ i) P :=
          (hindep.indepFun hst.symm).comp hproj hproj
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_ts
          (hcoord_Lp2 t i).aestronglyMeasurable (hcoord_Lp2 s i).aestronglyMeasurable,
          hcoord_mean t i, zero_mul]
      · intro h; exact False.elim (h ht)
    rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hTne]
  have hcongr :
      ∫ ω, ‖sampleMeanSeq X T ω - μ‖ ^ 2 ∂P =
        ∫ ω, ∑ i : Fin n, ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (X t ω i - μ i)) ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hnorm_eq)
  rw [hcongr, integral_finsetSum _ fun i _ ↦ hcoord_sq_int i]
  simp_rw [hcoord_eval, ← Finset.mul_sum]

/-- Square integrability of the centered sample mean $\bar{X}_T - \mu$ for iid $L^2$ vectors. -/
theorem memLp_sampleMeanSeq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hident : ∀ t, IdentDistrib (X t) (X 0) P P) (hLp2 : MemLp (X 0) 2 P)
    (μ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    MemLp (fun ω ↦ sampleMeanSeq X T ω - μ) 2 P := by
  have hX_Lp2 : ∀ t, MemLp (X t) 2 P := fun t ↦ (hident t).memLp_iff.mpr hLp2
  have hmean_sub : (fun ω ↦ sampleMeanSeq X T ω - μ) =
      fun ω ↦ (T : ℝ)⁻¹ • (∑ t : Fin T, X t.1 ω) - μ := by
    funext ω; ext i
    rw [PiLp.sub_apply, PiLp.sub_apply, sampleMeanSeq_apply, PiLp.smul_apply, smul_eq_mul]
    congr 2
    rw [show (∑ t : Fin T, X t.1 ω) i =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) (∑ t : Fin T, X t.1 ω) from rfl, map_sum]
    rfl
  rw [hmean_sub]
  have hsum : MemLp (fun ω ↦ ∑ t : Fin T, X t.1 ω) 2 P :=
    memLp_finsetSum Finset.univ fun t _ ↦ hX_Lp2 t.1
  exact (hsum.const_smul (T : ℝ)⁻¹).sub (memLp_const μ)

/-- Pointwise Euclidean distance between the scaled sample-covariance error
$\sqrt{T}\,\mathrm{vec}(\hat{\Sigma}_T - S)$ and the population-mean centered sum
$T^{-1/2}(\sum_{k=0}^{T-1} \mathrm{vec}((X_k - \mu)(X_k - \mu)') - T\,\mathrm{vec}(S))$. -/
private lemma dist_sampleCovSeq_sub_sum_eq {Ω : Type*} {n : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {T : ℕ} (hT : 0 < T) (ω : Ω) :
    dist (Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S))
      ((Real.sqrt (T : ℝ))⁻¹ •
        (∑ k ∈ Finset.range T,
          vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp) -
          (T : ℝ) • vecToEuclid S)) =
      Real.sqrt (T : ℝ) * ‖sampleMeanSeq X T ω - μ‖ ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hdiff :
      Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S) -
        (Real.sqrt (T : ℝ))⁻¹ •
          (∑ k ∈ Finset.range T,
            vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp) -
            (T : ℝ) • vecToEuclid S) =
      -(Real.sqrt (T : ℝ) •
        vecToEuclid (Matrix.vecMulVec
          (sampleMeanSeq X T ω - μ).ofLp (sampleMeanSeq X T ω - μ).ofLp)) := by
    rw [sampleCovSeq_eq_sub_mean_outer X μ hT ω]
    ext ⟨j, i⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, vecToEuclid_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hY_sum :
        (∑ k ∈ Finset.range T,
            vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp)) (j, i) =
          ∑ k ∈ Finset.range T,
            Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp i j := by
      rw [show (∑ k ∈ Finset.range T,
            vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp)) (j, i) =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n × Fin n ↦ ℝ) (j, i))
            (∑ k ∈ Finset.range T,
              vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp)) from rfl,
        map_sum]
      simp
    rw [hY_sum]
    have hsq : Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ := by
      calc Real.sqrt (T : ℝ) * (T : ℝ)⁻¹
        _ = Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
        _ = (Real.sqrt (T : ℝ))⁻¹ := by field_simp [hsqrt_pos.ne']
    have hsq2 : (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ) = Real.sqrt (T : ℝ) := by
      calc (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)
        _ = (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
        _ = Real.sqrt (T : ℝ) := by field_simp [hsqrt_pos.ne']
    linear_combination
      (∑ k ∈ Finset.range T,
        Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp i j) * hsq +
      S i j * hsq2
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
    norm_vecToEuclid_vecMulVec]

/-- Convergence in probability to zero of the sample-mean plug-in remainder
$\sqrt{T}\,\mathrm{vec}((\bar{X}_T - \mu)(\bar{X}_T - \mu)')$ between
$\sqrt{T}\,\mathrm{vec}(\hat{\Sigma}_T - S)$ and the population-mean centered sum. -/
theorem tendsto_measure_dist_sampleCovSeq_sub_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : iIndepFun X P) (hident : ∀ t, IdentDistrib (X t) (X 0) P P)
    (hLp2 : MemLp (X 0) 2 P) (S : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ dist
      (Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S))
      ((Real.sqrt (T : ℝ))⁻¹ •
        (∑ k ∈ Finset.range T,
          vecToEuclid (Matrix.vecMulVec
            (X k ω - ∫ ω', X 0 ω' ∂P).ofLp (X k ω - ∫ ω', X 0 ω' ∂P).ofLp) -
          (T : ℝ) • vecToEuclid S))}) atTop (𝓝 0) := by
  set μ : EuclideanSpace ℝ (Fin n) := ∫ ω', X 0 ω' ∂P
  set C₀ : ℝ := ∑ i : Fin n, ∫ ω, (X 0 ω i - μ i) ^ 2 ∂P
  have hbound : ∀ T : ℕ, 1 ≤ T →
      P.real {ω | ε ≤ dist
        (Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S))
        ((Real.sqrt (T : ℝ))⁻¹ •
          (∑ k ∈ Finset.range T,
            vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp) -
            (T : ℝ) • vecToEuclid S))} ≤
      C₀ / (ε * Real.sqrt (T : ℝ)) := by
    intro T hT1
    have hTpos : 0 < T := hT1
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTpos)
    have hset_eq :
        {ω | ε ≤ dist
          (Real.sqrt (T : ℝ) • vecToEuclid (sampleCovSeq X T ω - S))
          ((Real.sqrt (T : ℝ))⁻¹ •
            (∑ k ∈ Finset.range T,
              vecToEuclid (Matrix.vecMulVec (X k ω - μ).ofLp (X k ω - μ).ofLp) -
              (T : ℝ) • vecToEuclid S))} =
        {ω | ε / Real.sqrt (T : ℝ) ≤ ‖sampleMeanSeq X T ω - μ‖ ^ 2} := by
      ext ω
      change (ε ≤ dist _ _) ↔ (ε / Real.sqrt (T : ℝ) ≤ _)
      rw [dist_sampleCovSeq_sub_sum_eq X μ S hTpos ω, div_le_iff₀ hsqrt_pos, mul_comm]
    rw [hset_eq]
    have hmean_Lp2 : MemLp (fun ω ↦ sampleMeanSeq X T ω - μ) 2 P :=
      memLp_sampleMeanSeq_sub hident hLp2 μ T
    have hint_sq : Integrable (fun ω ↦ ‖sampleMeanSeq X T ω - μ‖ ^ 2) P := by
      have hmul := hmean_Lp2.norm.integrable_mul hmean_Lp2.norm
      convert hmul using 1
      funext ω; simp [sq]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖sampleMeanSeq X T ω - μ‖)
      hint_sq (ε / Real.sqrt (T : ℝ))
    rw [integral_norm_sq_sampleMeanSeq_sub hindep hident hLp2 hTpos] at hmarkov
    have hεT : 0 < ε / Real.sqrt (T : ℝ) := div_pos hε hsqrt_pos
    have hle1 : P.real {ω | ε / Real.sqrt (T : ℝ) ≤ ‖sampleMeanSeq X T ω - μ‖ ^ 2} ≤
        ((T : ℝ)⁻¹ * C₀) / (ε / Real.sqrt (T : ℝ)) :=
      (le_div_iff₀' hεT).mpr hmarkov
    refine hle1.trans_eq ?_
    calc ((T : ℝ)⁻¹ * C₀) / (ε / Real.sqrt (T : ℝ))
      _ = ((Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ))⁻¹ * C₀) / (ε / Real.sqrt (T : ℝ)) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
      _ = C₀ / (ε * Real.sqrt (T : ℝ)) := by field_simp [hsqrt_pos.ne', hε.ne']
  have hlim : Tendsto (fun T : ℕ ↦ C₀ / (ε * Real.sqrt (T : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun T : ℕ ↦ ε * Real.sqrt (T : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hε h1
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h2)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩) hlim

end Papers.arxiv_2606_13864
