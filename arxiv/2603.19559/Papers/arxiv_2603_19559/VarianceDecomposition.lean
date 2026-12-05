module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Matrix Multiplication MSE, Exact Variance Decomposition, and Optimal Bit Split

This module formalizes the problem formulation, exact inner-product variance decomposition,
bilinear quantization error expansion, conditional-moment tower identities, and fixed-rate
optimal bit allocation for scalar quantization of matrix multiplication from
Calvin Ang, Sungyoon Kim, and Mert Pilanci,
*"Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
Transition"* (`arXiv:2603.19559v1`).

## Main declarations

- `Papers.«arxiv-2603.19559».quantizeMatrix`: entrywise scalar quantization $\widehat{A} = Q(A)$
  of a real matrix.
- `Papers.«arxiv-2603.19559».quantizedMatMul`: quantized matrix product
  $\widehat{C} = Q_X(A)\,Q_Y(B)$.
- `Papers.«arxiv-2603.19559».frobeniusSq`: squared Frobenius norm
  $\|C\|_{\mathrm{F}}^2 = \sum_{i,j} C_{ij}^2 = \mathrm{tr}(C^{\mathsf{T}} C)$.
- `Papers.«arxiv-2603.19559».matMulMSE` and `Papers.«arxiv-2603.19559».innerProdMSE`: matrix
  multiplication MSE $\mathbb{E}[\|AB - \widehat{A}\widehat{B}\|_{\mathrm{F}}^2]$ and single
  inner-product MSE $\mathbb{E}[(\sum_{\ell=1}^k X_\ell Y_\ell -
  \sum_{\ell=1}^k \widehat{X}_\ell \widehat{Y}_\ell)^2]$.
- `Papers.«arxiv-2603.19559».IsPairIIDModel` and
  `Papers.«arxiv-2603.19559».matMulMSE_eq_mul_innerProdMSE`: pair-i.i.d. inner-product model
  and the reduction $\mathcal{E}(Q_X, Q_Y) = n m \, \mathbb{E}[(S - \widehat{S})^2]$.
- `Papers.«arxiv-2603.19559».quantError`, `Papers.«arxiv-2603.19559».pairProdError`,
  `Papers.«arxiv-2603.19559».pairProdError_eq_bilinear`, and
  `Papers.«arxiv-2603.19559».pairProdError_sq_eq`: single-pair product error
  $D = XY - \widehat{X}\widehat{Y} = Y e_X + X e_Y - e_X e_Y$ and its exact square expansion.
- `Papers.«arxiv-2603.19559».innerProdMSE_eq_variance_decomp` and
  `Papers.«arxiv-2603.19559».matMulMSE_eq_variance_decomp`: exact variance decomposition
  $\mathbb{E}[(S - \widehat{S})^2] = k\,\mathbb{E}[D^2] + k(k-1)(\mathbb{E}[D])^2$.
- `Papers.«arxiv-2603.19559».marginalX`, `Papers.«arxiv-2603.19559».marginalY`,
  `Papers.«arxiv-2603.19559».weightedDensityX`, `Papers.«arxiv-2603.19559».weightedDensityY`,
  `Papers.«arxiv-2603.19559».condSecondMomentX`, `Papers.«arxiv-2603.19559».condSecondMomentY`,
  `Papers.«arxiv-2603.19559».condMeanYGivenX`, `Papers.«arxiv-2603.19559».condMeanXGivenY`,
  `Papers.«arxiv-2603.19559».integralConstX`, `Papers.«arxiv-2603.19559».integralConstY`,
  `Papers.«arxiv-2603.19559».optimalDensityX`, and `Papers.«arxiv-2603.19559».optimalDensityY`:
  marginal densities, conditional moments $w_X, w_Y, \mu_{Y|X}, \mu_{X|Y}$, Fubini conditioning
  identities, high-rate constants $I_X, I_Y$, and optimal point densities
  $\lambda_X^\star, \lambda_Y^\star$.
- `Papers.«arxiv-2603.19559».quantRate`, `Papers.«arxiv-2603.19559».rateCoeff`,
  `Papers.«arxiv-2603.19559».leadingMSE_eq_rateForm`, `Papers.«arxiv-2603.19559».optimalRateX`,
  `Papers.«arxiv-2603.19559».optimalRateY`, `Papers.«arxiv-2603.19559».optimalRate_eval`,
  `Papers.«arxiv-2603.19559».optimalRate_le_of_add_eq`,
  `Papers.«arxiv-2603.19559».optimalRate_eq_iff`, and
  `Papers.«arxiv-2603.19559».optimalLevelRatio`: fixed-rate identification and optimal bit split.

## Source correspondence

- Section 2.1 (`\label{sec:highrate_from_scratch}`, lines 132–159): problem formulation,
  Assumption 1 (`\label{as:pair_iid}`), and fixed-rate identification $R = \log_2 K$.
- Section 2.2 (lines 161–258): Equations (1)–(5), (8), and Corollary 1 (`\label{cor:bit_split}`).
- Appendix A.1 (`\label{app:proof_decoupling}`, lines 691–703): exact variance decomposition.
- Appendix A.3 and A.5 (lines 893–896, 1064–1067): conditional expectation factorizations.
- Formalization note on Corollary 1 (`\label{cor:bit_split}`, line 257 of `arXiv:2603.19559v1`):
  after deriving the optimal bit rates
  $R_X^\star = \frac{R}{2} + \frac{1}{4}\log_2(\alpha_X / \alpha_Y)$ and
  $R_Y^\star = \frac{R}{2} - \frac{1}{4}\log_2(\alpha_X / \alpha_Y)$, the text writes
  "equivalently $K_X / K_Y = (\alpha_X / \alpha_Y)^{1/4}$." Because $R_X = \log_2 K_X$ and
  $R_Y = \log_2 K_Y$, each individual level count relative to the geometric mean $2^{R/2}$ carries
  the exponent $1/4$ (`optimalLevel_div_halfRate`:
  $2^{R_X^\star} / 2^{R/2} = (\alpha_X / \alpha_Y)^{1/4}$), whereas subtracting $R_Y^\star$ from
  $R_X^\star$ gives $R_X^\star - R_Y^\star = \frac{1}{2}\log_2(\alpha_X / \alpha_Y)$ and hence
  $K_X / K_Y = (\alpha_X / \alpha_Y)^{1/2}$ (`optimalLevelRatio`, with concrete counterexample
  `optimalLevelRatio_ne_quarter_rpow` at $\alpha_X = 16, \alpha_Y = 1$).
-/

public section

namespace Papers.arxiv_2603_19559

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Section 2.1: Matrix Multiplication Quantization and Frobenius MSE -/

/-- Entrywise scalar quantization of a real matrix `A` by a quantizer `Q : ℝ → ℝ`,
producing the matrix with entries `Q (A i ℓ)`. -/
def quantizeMatrix {m k : ℕ} (Q : ℝ → ℝ) (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  A.map Q

theorem quantizeMatrix_def {m k : ℕ} (Q : ℝ → ℝ) (A : Matrix (Fin m) (Fin k) ℝ) :
    quantizeMatrix Q A = A.map Q := by
  rfl

@[simp, grind =]
theorem quantizeMatrix_apply {m k : ℕ} (Q : ℝ → ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (ℓ : Fin k) :
    quantizeMatrix Q A i ℓ = Q (A i ℓ) := by
  rfl

/-- Quantized matrix product `Q_X(A) * Q_Y(B)` obtained by entrywise scalar quantization of
the factor matrices `A` and `B` prior to multiplication. -/
def quantizedMatMul {m k n : ℕ} (Q_X Q_Y : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  quantizeMatrix Q_X A * quantizeMatrix Q_Y B

theorem quantizedMatMul_def {m k n : ℕ} (Q_X Q_Y : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    quantizedMatMul Q_X Q_Y A B = quantizeMatrix Q_X A * quantizeMatrix Q_Y B := by
  rfl

@[simp, grind =]
theorem quantizedMatMul_apply {m k n : ℕ} (Q_X Q_Y : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    quantizedMatMul Q_X Q_Y A B i j = ∑ ℓ : Fin k, Q_X (A i ℓ) * Q_Y (B ℓ j) := by
  simp [quantizedMatMul, Matrix.mul_apply]

/-- Squared Frobenius norm `‖C‖_F^2 = ∑ᵢ ∑ⱼ Cᵢⱼ²` of a real matrix `C`. -/
def frobeniusSq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (C i j) ^ 2

theorem frobeniusSq_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq C = ∑ i : Fin m, ∑ j : Fin n, (C i j) ^ 2 := by
  rfl

theorem frobeniusSq_nonneg {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusSq C := by
  unfold frobeniusSq
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (C i j)

@[simp, grind =]
theorem frobeniusSq_zero {m n : ℕ} :
    frobeniusSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobeniusSq]

theorem frobeniusSq_eq_zero_iff {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq C = 0 ↔ C = 0 := by
  constructor
  · intro h
    unfold frobeniusSq at h
    have hrow : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ∑ j : Fin n, (C i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (C i j)).mp h
    ext i j
    have hcol : ∀ j' ∈ (Finset.univ : Finset (Fin n)), (C i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg (C i j')).mp
        (hrow i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hcol j (Finset.mem_univ j))
  · rintro rfl
    exact frobeniusSq_zero

/-- The squared Frobenius norm of `C` equals the trace of `Cᵀ * C`. -/
theorem frobeniusSq_eq_trace_transpose_mul {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq C = (Cᵀ * C).trace := by
  unfold frobeniusSq Matrix.trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- The squared Frobenius norm of `C` equals the trace of `C * Cᵀ`. -/
theorem frobeniusSq_eq_trace_mul_transpose {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq C = (C * Cᵀ).trace := by
  unfold frobeniusSq Matrix.trace
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- Expansion of the squared Frobenius norm of the matrix multiplication quantization error
into the sum of squared inner-product errors across all `(i, j)` output entries. -/
theorem frobeniusSq_matMul_sub_quantizedMatMul {m k n : ℕ} (Q_X Q_Y : ℝ → ℝ)
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobeniusSq (A * B - quantizedMatMul Q_X Q_Y A B) =
      ∑ i : Fin m, ∑ j : Fin n,
        ((∑ ℓ : Fin k, A i ℓ * B ℓ j) - (∑ ℓ : Fin k, Q_X (A i ℓ) * Q_Y (B ℓ j))) ^ 2 := by
  unfold frobeniusSq
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.sub_apply, Matrix.mul_apply, quantizedMatMul_apply]

/-- Matrix multiplication mean squared error
`E[‖A B - Q_X(A) Q_Y(B)‖_F^2]` on a measure space `(Ω, μ)`. -/
noncomputable def matMulMSE {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  ∫ ω, frobeniusSq (A ω * B ω - quantizedMatMul Q_X Q_Y (A ω) (B ω)) ∂μ

theorem matMulMSE_def {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ) :
    matMulMSE μ Q_X Q_Y A B =
      ∫ ω, frobeniusSq (A ω * B ω - quantizedMatMul Q_X Q_Y (A ω) (B ω)) ∂μ := by
  rfl

theorem matMulMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ matMulMSE μ Q_X Q_Y A B :=
  integral_nonneg fun _ ↦ frobeniusSq_nonneg _

section

open scoped Matrix.Norms.Frobenius

/-- Bridge connecting `frobeniusSq` to Mathlib's canonical Frobenius norm
`Matrix.frobeniusNormedAddCommGroup`: `frobeniusSq C = ‖C‖ ^ 2`. -/
theorem frobeniusSq_eq_norm_sq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq C = ‖C‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, frobeniusSq_def]
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖C i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast ((∑ i : Fin m, ∑ j : Fin n, ‖C i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hsum_nonneg]
  norm_num

/-- Matrix multiplication MSE expressed directly in terms of Mathlib's canonical Frobenius norm
`Matrix.frobeniusNormedAddCommGroup`. -/
theorem matMulMSE_eq_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ) :
    matMulMSE μ Q_X Q_Y A B =
      ∫ ω, ‖A ω * B ω - quantizedMatMul Q_X Q_Y (A ω) (B ω)‖ ^ 2 ∂μ := by
  rw [matMulMSE_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact frobeniusSq_eq_norm_sq _

end

/-- Inner-product quantization mean squared error
`E[((∑ ℓ, X_ℓ Y_ℓ) - (∑ ℓ, Q_X(X_ℓ) Q_Y(Y_ℓ)))^2]` for `k` multiplicative pairs. -/
noncomputable def innerProdMSE {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ) (X Y : Fin k → Ω → ℝ) : ℝ :=
  ∫ ω, ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) - (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2 ∂μ

theorem innerProdMSE_def {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ) (X Y : Fin k → Ω → ℝ) :
    innerProdMSE μ Q_X Q_Y X Y =
      ∫ ω, ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) - (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2 ∂μ := by
  rfl

theorem innerProdMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ) (X Y : Fin k → Ω → ℝ) :
    0 ≤ innerProdMSE μ Q_X Q_Y X Y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Pair-i.i.d. inner-product model for random matrices `A` and `B`:
for each output coordinate `(i, j)`, the `k`-tuple of entry pairs `ℓ ↦ (A_{iℓ}, B_{ℓj})` has
the same joint distribution as a reference sequence `ℓ ↦ (X_ℓ, Y_ℓ)` of i.i.d. copies of a
generic pair `(X₀, Y₀)` with finite moments of order `4 + ε` for some `ε > 0`. -/
structure IsPairIIDModel {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) : Prop where
  /-- For every output entry `(i, j)`, the `k`-tuple of multiplicative pairs
  `ℓ ↦ (A_{iℓ}, B_{ℓj})` is identically distributed with the reference `k`-tuple
  `ℓ ↦ (X_ℓ, Y_ℓ)`. -/
  entryPair_identDistrib :
    ∀ (i : Fin m) (j : Fin n),
      IdentDistrib (fun ω (ℓ : Fin k) ↦ (A ω i ℓ, B ω ℓ j))
        (fun ω (ℓ : Fin k) ↦ (X ℓ ω, Y ℓ ω)) μ μ
  /-- Each reference pair `(X_ℓ, Y_ℓ)` is identically distributed with `(X₀, Y₀)`. -/
  refPair_identDistrib :
    ∀ ℓ : Fin k, IdentDistrib (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ
  /-- The reference pairs `(X_ℓ, Y_ℓ)` are mutually independent across `ℓ : Fin k`. -/
  refPair_iIndepFun :
    iIndepFun (fun (ℓ : Fin k) ω ↦ (X ℓ ω, Y ℓ ω)) μ
  /-- The generic pair `(X₀, Y₀)` has finite moments of order `4 + ε` for some `ε > 0`. -/
  hasFiniteFourPlusEpsMoments :
    ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + ε)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + ε)) μ

/-- A finite sum of integrable real-valued functions is integrable. -/
private theorem integrable_finsetSum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Concrete instantiation of `IsPairIIDModel` on any probability space `(Ω, μ)` from a
measurable i.i.d. reference sequence `(X, Y)` of copies of `(X₀, Y₀)` with finite `(4 + ε)`
moments, where `A ω i ℓ = X ℓ ω` and `B ω ℓ j = Y ℓ ω`. -/
theorem isPairIIDModel_of_replicatedPairs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m n : ℕ) {k : ℕ}
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ)
    (hX : ∀ ℓ : Fin k, AEMeasurable (X ℓ) μ)
    (hY : ∀ ℓ : Fin k, AEMeasurable (Y ℓ) μ)
    (hRef : ∀ ℓ : Fin k, IdentDistrib (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ)
    (hIndep : iIndepFun (fun (ℓ : Fin k) ω ↦ (X ℓ ω, Y ℓ ω)) μ)
    (hMom : ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + ε)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + ε)) μ) :
    IsPairIIDModel μ
      (fun ω : Ω ↦ Matrix.of fun (_i : Fin m) (ℓ : Fin k) ↦ X ℓ ω)
      (fun ω : Ω ↦ Matrix.of fun (ℓ : Fin k) (_j : Fin n) ↦ Y ℓ ω)
      X Y X₀ Y₀ where
  entryPair_identDistrib _i _j :=
    IdentDistrib.refl (AEMeasurable.of_eval fun ℓ ↦ (hX ℓ).prodMk (hY ℓ))
  refPair_identDistrib := hRef
  refPair_iIndepFun := hIndep
  hasFiniteFourPlusEpsMoments := hMom

/-- Under the pair-i.i.d. inner-product model, every output coordinate `(i, j)` has the same
expected squared inner-product quantization error as the reference sequence `(X, Y)`, so the
total matrix multiplication MSE equals `n * m * innerProdMSE μ Q_X Q_Y X Y`. -/
theorem matMulMSE_eq_mul_innerProdMSE {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hQX : Measurable Q_X) (hQY : Measurable Q_Y)
    (hInt : Integrable
      (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
        (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ) :
    matMulMSE μ Q_X Q_Y A B = (n : ℝ) * (m : ℝ) * innerProdMSE μ Q_X Q_Y X Y := by
  let φ : (Fin k → ℝ × ℝ) → ℝ := fun p ↦
    ((∑ ℓ : Fin k, (p ℓ).1 * (p ℓ).2) - (∑ ℓ : Fin k, Q_X (p ℓ).1 * Q_Y (p ℓ).2)) ^ 2
  have hφ : Measurable φ := by
    refine Measurable.pow_const ?_ 2
    refine Measurable.sub ?_ ?_
    · refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_
      exact ((measurable_pi_apply ℓ).fst).mul ((measurable_pi_apply ℓ).snd)
    · refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_
      exact (hQX.comp (measurable_pi_apply ℓ).fst).mul
        (hQY.comp (measurable_pi_apply ℓ).snd)
  have hIdent : ∀ (i : Fin m) (j : Fin n),
      IdentDistrib
        (fun ω ↦ ((∑ ℓ : Fin k, A ω i ℓ * B ω ℓ j) -
          (∑ ℓ : Fin k, Q_X (A ω i ℓ) * Q_Y (B ω ℓ j))) ^ 2)
        (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
          (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ μ :=
    fun i j ↦ (hModel.entryPair_identDistrib i j).comp hφ
  have hEntryInt : ∀ (i : Fin m) (j : Fin n),
      Integrable
        (fun ω ↦ ((∑ ℓ : Fin k, A ω i ℓ * B ω ℓ j) -
          (∑ ℓ : Fin k, Q_X (A ω i ℓ) * Q_Y (B ω ℓ j))) ^ 2) μ :=
    fun i j ↦ (hIdent i j).integrable_iff.mpr hInt
  unfold matMulMSE innerProdMSE
  simp_rw [frobeniusSq_matMul_sub_quantizedMatMul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hEntryInt i j]
  have hRow : ∀ i : Fin m,
      (∫ ω, ∑ j : Fin n,
        ((∑ ℓ : Fin k, A ω i ℓ * B ω ℓ j) -
          (∑ ℓ : Fin k, Q_X (A ω i ℓ) * Q_Y (B ω ℓ j))) ^ 2 ∂μ) =
      (n : ℝ) * ∫ ω, ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
        (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2 ∂μ := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦ hEntryInt i j]
    have hCol : ∀ j : Fin n,
        (∫ ω, ((∑ ℓ : Fin k, A ω i ℓ * B ω ℓ j) -
          (∑ ℓ : Fin k, Q_X (A ω i ℓ) * Q_Y (B ω ℓ j))) ^ 2 ∂μ) =
        ∫ ω, ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
          (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2 ∂μ :=
      fun j ↦ (hIdent i j).integral_eq
    simp [hCol]
  simp [hRow]
  ring

/-! ### Section 2.2 & Appendix A.1: Bilinear Error and Exact Variance Decomposition -/

/-- Single-variable scalar quantization error `e_Q(x) = x - Q(x)`. -/
def quantError (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - Q x

theorem quantError_def (Q : ℝ → ℝ) (x : ℝ) :
    quantError Q x = x - Q x := by
  rfl

@[simp, grind =]
theorem quantError_add_apply (Q : ℝ → ℝ) (x : ℝ) :
    Q x + quantError Q x = x := by
  unfold quantError
  ring

@[simp, grind =]
theorem sub_quantError (Q : ℝ → ℝ) (x : ℝ) :
    x - quantError Q x = Q x := by
  unfold quantError
  ring

/-- Single-pair multiplicative quantization error `D = x y - Q_X(x) Q_Y(y)`. -/
def pairProdError (Q_X Q_Y : ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * y - Q_X x * Q_Y y

theorem pairProdError_def (Q_X Q_Y : ℝ → ℝ) (x y : ℝ) :
    pairProdError Q_X Q_Y x y = x * y - Q_X x * Q_Y y := by
  rfl

/-- Bilinear decomposition of the single-pair product error:
`D = x y - Q_X(x) Q_Y(y) = y e_X + x e_Y - e_X e_Y`. -/
theorem pairProdError_eq_bilinear (Q_X Q_Y : ℝ → ℝ) (x y : ℝ) :
    pairProdError Q_X Q_Y x y =
      y * quantError Q_X x + x * quantError Q_Y y - quantError Q_X x * quantError Q_Y y := by
  unfold pairProdError quantError
  ring

/-- Exact six-term expansion of the squared single-pair product error `D^2`:
`D^2 = y^2 e_X^2 + x^2 e_Y^2 + e_X^2 e_Y^2 + 2 x y e_X e_Y - 2 y e_X^2 e_Y - 2 x e_X e_Y^2`. -/
theorem pairProdError_sq_eq (Q_X Q_Y : ℝ → ℝ) (x y : ℝ) :
    pairProdError Q_X Q_Y x y ^ 2 =
      y ^ 2 * quantError Q_X x ^ 2 +
      x ^ 2 * quantError Q_Y y ^ 2 +
      quantError Q_X x ^ 2 * quantError Q_Y y ^ 2 +
      2 * x * y * quantError Q_X x * quantError Q_Y y -
      2 * y * quantError Q_X x ^ 2 * quantError Q_Y y -
      2 * x * quantError Q_X x * quantError Q_Y y ^ 2 := by
  unfold pairProdError quantError
  ring

/-- Expectation form of the bilinear decomposition of `D = X₀ Y₀ - Q_X(X₀) Q_Y(Y₀)`. -/
theorem integral_pairProdError_eq_bilinear {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ) (X₀ Y₀ : Ω → ℝ)
    (h1 : Integrable (fun ω ↦ Y₀ ω * quantError Q_X (X₀ ω)) μ)
    (h2 : Integrable (fun ω ↦ X₀ ω * quantError Q_Y (Y₀ ω)) μ)
    (h3 : Integrable (fun ω ↦ quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω)) μ) :
    (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ) =
      (∫ ω, Y₀ ω * quantError Q_X (X₀ ω) ∂μ) +
      (∫ ω, X₀ ω * quantError Q_Y (Y₀ ω) ∂μ) -
      (∫ ω, quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω) ∂μ) := by
  simp_rw [pairProdError_eq_bilinear]
  rw [integral_sub, integral_add h1 h2]
  · exact h1.add h2
  · exact h3

/-- Expectation form of the six-term expansion of `D^2` for a random pair `(X₀, Y₀)`. -/
theorem integral_pairProdError_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Q_X Q_Y : ℝ → ℝ) (X₀ Y₀ : Ω → ℝ)
    (h1 : Integrable (fun ω ↦ Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2) μ)
    (h2 : Integrable (fun ω ↦ X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2) μ)
    (h3 : Integrable (fun ω ↦ quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ^ 2) μ)
    (h4 : Integrable (fun ω ↦ 2 * X₀ ω * Y₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω)) μ)
    (h5 : Integrable (fun ω ↦ 2 * Y₀ ω * quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω)) μ)
    (h6 : Integrable (fun ω ↦ 2 * X₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω) ^ 2) μ) :
    (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) =
      (∫ ω, Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2 ∂μ) +
      (∫ ω, X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 ∂μ) +
      (∫ ω, quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 ∂μ) +
      (∫ ω, 2 * X₀ ω * Y₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω) ∂μ) -
      (∫ ω, 2 * Y₀ ω * quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ∂μ) -
      (∫ ω, 2 * X₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω) ^ 2 ∂μ) := by
  simp_rw [pairProdError_sq_eq]
  have h12 : Integrable (fun ω ↦
      Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2 + X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2) μ :=
    h1.add h2
  have h123 : Integrable (fun ω ↦
      Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2 + X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 +
        quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ^ 2) μ :=
    h12.add h3
  have h1234 : Integrable (fun ω ↦
      Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2 + X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 +
        quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 +
        2 * X₀ ω * Y₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω)) μ :=
    h123.add h4
  have h12345 : Integrable (fun ω ↦
      Y₀ ω ^ 2 * quantError Q_X (X₀ ω) ^ 2 + X₀ ω ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 +
        quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω) ^ 2 +
        2 * X₀ ω * Y₀ ω * quantError Q_X (X₀ ω) * quantError Q_Y (Y₀ ω) -
        2 * Y₀ ω * quantError Q_X (X₀ ω) ^ 2 * quantError Q_Y (Y₀ ω)) μ :=
    h1234.sub h5
  rw [integral_sub h12345 h6, integral_sub h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2]

/-- The inner-product quantization error `S - Ŝ` equals the sum of single-pair product errors
`∑ ℓ, D_ℓ`. -/
theorem innerProdError_eq_sum_pairProdError {k : ℕ} (Q_X Q_Y : ℝ → ℝ)
    (x y : Fin k → ℝ) :
    (∑ ℓ : Fin k, x ℓ * y ℓ) - (∑ ℓ : Fin k, Q_X (x ℓ) * Q_Y (y ℓ)) =
      ∑ ℓ : Fin k, pairProdError Q_X Q_Y (x ℓ) (y ℓ) := by
  rw [← Finset.sum_sub_distrib]
  rfl

/-- Algebraic diagonal/off-diagonal decomposition of the square of a finite sum:
`(∑ ℓ, d ℓ)^2 = (∑ ℓ, (d ℓ)^2) + ∑ ℓ, ∑ r ≠ ℓ, d ℓ * d r`. -/
private theorem sum_sq_eq_sum_sq_add_sum_offDiag {k : ℕ} (d : Fin k → ℝ) :
    (∑ ℓ : Fin k, d ℓ) ^ 2 =
      (∑ ℓ : Fin k, d ℓ ^ 2) +
        ∑ ℓ : Fin k, ∑ r ∈ Finset.univ.erase ℓ, d ℓ * d r := by
  classical
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun r ↦ d ℓ * d r) (Finset.mem_univ ℓ),
    sq]

/-- Double sum of a constant `c` over all ordered off-diagonal pairs `(ℓ, r)` in `Fin k`
with `r ≠ ℓ` evaluates to `k * (k - 1) * c`. -/
private theorem sum_offDiag_const (k : ℕ) (c : ℝ) :
    (∑ ℓ : Fin k, ∑ _r ∈ Finset.univ.erase ℓ, c) = (k : ℝ) * ((k : ℝ) - 1) * c := by
  rcases k with _ | k
  · simp
  · have hcard : ∀ ℓ : Fin (k + 1), (Finset.univ.erase ℓ).card = k := by
      intro ℓ
      rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
      omega
    simp [hcard]
    ring

/-- On a finite measure space, any a.e. strongly measurable function with integrable square is
integrable. -/
private theorem integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun ω ↦ f ω ^ 2) μ) :
    Integrable f μ := by
  refine (hsq.add (integrable_const (1 : ℝ))).mono' hf ?_
  filter_upwards with ω
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have h0 : 0 ≤ (|f ω| - 1) ^ 2 := sq_nonneg (|f ω| - 1)
  have h1 : (|f ω| - 1) ^ 2 = f ω ^ 2 - 2 * |f ω| + 1 := by
    calc
      (|f ω| - 1) ^ 2 = |f ω| ^ 2 - 2 * |f ω| + 1 := by ring
      _ = f ω ^ 2 - 2 * |f ω| + 1 := by rw [sq_abs]
  have h2 : 0 ≤ |f ω| := abs_nonneg (f ω)
  linarith

/-- Exact variance decomposition for the inner-product quantization MSE:
for `k` pairwise independent and identically distributed multiplicative pairs `(X_ℓ, Y_ℓ)`
with generic copy `(X₀, Y₀)`,
`innerProdMSE μ Q_X Q_Y X Y = k * E[D₀^2] + k * (k - 1) * (E[D₀])^2`,
where `D₀ = X₀ Y₀ - Q_X(X₀) Q_Y(Y₀)`. -/
theorem innerProdMSE_eq_variance_decomp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (Q_X Q_Y : ℝ → ℝ) (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ)
    (hIdent : ∀ ℓ : Fin k,
      IdentDistrib (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ)
    (hIndep : Pairwise fun ℓ r : Fin k ↦
      IndepFun (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X r ω, Y r ω)) μ)
    (hQX : Measurable Q_X) (hQY : Measurable Q_Y)
    (hIntSq : Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ) :
    innerProdMSE μ Q_X Q_Y X Y =
      (k : ℝ) * (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) +
        (k : ℝ) * ((k : ℝ) - 1) * (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [innerProdMSE]
  · let ℓ₀ : Fin k := ⟨0, hk⟩
    let ψ : ℝ × ℝ → ℝ := fun p ↦ pairProdError Q_X Q_Y p.1 p.2
    have hψ : Measurable ψ :=
      (measurable_fst.mul measurable_snd).sub
        ((hQX.comp measurable_fst).mul (hQY.comp measurable_snd))
    let D : Fin k → Ω → ℝ := fun ℓ ω ↦ pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω)
    let D₀ : Ω → ℝ := fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω)
    have hD_ident : ∀ ℓ : Fin k, IdentDistrib (D ℓ) D₀ μ μ :=
      fun ℓ ↦ (hIdent ℓ).comp hψ
    have hDsq_ident : ∀ ℓ : Fin k,
        IdentDistrib (fun ω ↦ D ℓ ω ^ 2) (fun ω ↦ D₀ ω ^ 2) μ μ :=
      fun ℓ ↦ (hD_ident ℓ).comp (measurable_id.pow_const 2)
    have hD_indep : Pairwise fun ℓ r : Fin k ↦ IndepFun (D ℓ) (D r) μ :=
      fun ℓ r hne ↦ (hIndep hne).comp hψ hψ
    have hD₀_meas : AEStronglyMeasurable D₀ μ :=
      (hD_ident ℓ₀).aemeasurable_snd.aestronglyMeasurable
    have hIntD₀ : Integrable D₀ μ :=
      integrable_of_integrable_sq μ hD₀_meas hIntSq
    have hIntD : ∀ ℓ : Fin k, Integrable (D ℓ) μ :=
      fun ℓ ↦ (hD_ident ℓ).integrable_iff.mpr hIntD₀
    have hIntDSq : ∀ ℓ : Fin k, Integrable (fun ω ↦ D ℓ ω ^ 2) μ :=
      fun ℓ ↦ (hDsq_ident ℓ).integrable_iff.mpr hIntSq
    have hIntMul : ∀ (ℓ : Fin k) (r : Fin k), r ∈ Finset.univ.erase ℓ →
        Integrable (fun ω ↦ D ℓ ω * D r ω) μ := by
      intro ℓ r hr
      have hne : ℓ ≠ r := (Finset.ne_of_mem_erase hr).symm
      exact (hD_indep hne).integrable_mul (hIntD ℓ) (hIntD r)
    have hDiagInt : Integrable (fun ω ↦ ∑ ℓ : Fin k, D ℓ ω ^ 2) μ :=
      integrable_finsetSum Finset.univ fun ℓ _ ↦ hIntDSq ℓ
    have hOffDiagRowInt : ∀ ℓ : Fin k,
        Integrable (fun ω ↦ ∑ r ∈ Finset.univ.erase ℓ, D ℓ ω * D r ω) μ :=
      fun ℓ ↦ integrable_finsetSum (Finset.univ.erase ℓ) fun r hr ↦ hIntMul ℓ r hr
    have hOffDiagInt : Integrable
        (fun ω ↦ ∑ ℓ : Fin k, ∑ r ∈ Finset.univ.erase ℓ, D ℓ ω * D r ω) μ :=
      integrable_finsetSum Finset.univ fun ℓ _ ↦ hOffDiagRowInt ℓ
    unfold innerProdMSE
    simp_rw [innerProdError_eq_sum_pairProdError, sum_sq_eq_sum_sq_add_sum_offDiag]
    change (∫ ω, (∑ ℓ : Fin k, D ℓ ω ^ 2) +
        (∑ ℓ : Fin k, ∑ r ∈ Finset.univ.erase ℓ, D ℓ ω * D r ω) ∂μ) =
      (k : ℝ) * (∫ ω, D₀ ω ^ 2 ∂μ) + (k : ℝ) * ((k : ℝ) - 1) * (∫ ω, D₀ ω ∂μ) ^ 2
    rw [integral_add hDiagInt hOffDiagInt]
    have hDiag : (∫ ω, ∑ ℓ : Fin k, D ℓ ω ^ 2 ∂μ) = (k : ℝ) * (∫ ω, D₀ ω ^ 2 ∂μ) := by
      rw [integral_finsetSum Finset.univ fun ℓ _ ↦ hIntDSq ℓ]
      have hterm : ∀ ℓ : Fin k, (∫ ω, D ℓ ω ^ 2 ∂μ) = ∫ ω, D₀ ω ^ 2 ∂μ :=
        fun ℓ ↦ (hDsq_ident ℓ).integral_eq
      simp [hterm]
    have hOffDiag :
        (∫ ω, ∑ ℓ : Fin k, ∑ r ∈ Finset.univ.erase ℓ, D ℓ ω * D r ω ∂μ) =
          (k : ℝ) * ((k : ℝ) - 1) * (∫ ω, D₀ ω ∂μ) ^ 2 := by
      rw [integral_finsetSum Finset.univ fun ℓ _ ↦ hOffDiagRowInt ℓ]
      have hRow : ∀ ℓ : Fin k,
          (∫ ω, ∑ r ∈ Finset.univ.erase ℓ, D ℓ ω * D r ω ∂μ) =
            ∑ _r ∈ Finset.univ.erase ℓ, (∫ ω, D₀ ω ∂μ) ^ 2 := by
        intro ℓ
        rw [integral_finsetSum (Finset.univ.erase ℓ) fun r hr ↦ hIntMul ℓ r hr]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hne : ℓ ≠ r := (Finset.ne_of_mem_erase hr).symm
        rw [(hD_indep hne).integral_fun_mul_eq_mul_integral
          (hIntD ℓ).aestronglyMeasurable (hIntD r).aestronglyMeasurable]
        rw [(hD_ident ℓ).integral_eq, (hD_ident r).integral_eq, sq]
      simp_rw [hRow]
      exact sum_offDiag_const k ((∫ ω, D₀ ω ∂μ) ^ 2)
    rw [hDiag, hOffDiag]

/-- Combined matrix multiplication MSE variance decomposition under the pair-i.i.d. model:
`matMulMSE μ Q_X Q_Y A B = m * n * (k * E[D₀^2] + k * (k - 1) * (E[D₀])^2)`. -/
theorem matMulMSE_eq_variance_decomp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (Q_X Q_Y : ℝ → ℝ)
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hQX : Measurable Q_X) (hQY : Measurable Q_Y)
    (hInt : Integrable
      (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
        (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ)
    (hIntSq : Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ) :
    matMulMSE μ Q_X Q_Y A B =
      (m : ℝ) * (n : ℝ) *
        ((k : ℝ) * (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) +
          (k : ℝ) * ((k : ℝ) - 1) * (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ) ^ 2) := by
  have hPairwise : Pairwise fun ℓ r : Fin k ↦
      IndepFun (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X r ω, Y r ω)) μ :=
    fun ℓ r hne ↦ hModel.refPair_iIndepFun.indepFun hne
  rw [matMulMSE_eq_mul_innerProdMSE μ Q_X Q_Y A B X Y X₀ Y₀ hModel hQX hQY hInt,
    innerProdMSE_eq_variance_decomp μ Q_X Q_Y X Y X₀ Y₀
      hModel.refPair_identDistrib hPairwise hQX hQY hIntSq]
  ring

/-! ### Section 2.2 & Appendix A.3/A.5: Joint Density, Marginals, and Conditional Moments -/

/-- First-coordinate marginal density `f_X(x) = ∫ f_{X,Y}(x, y) dy` of a joint density
`fXY : ℝ → ℝ → ℝ`. -/
noncomputable def marginalX (fXY : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, fXY x y

theorem marginalX_def (fXY : ℝ → ℝ → ℝ) (x : ℝ) :
    marginalX fXY x = ∫ y : ℝ, fXY x y := by
  rfl

/-- Second-coordinate marginal density `f_Y(y) = ∫ f_{X,Y}(x, y) dx` of a joint density
`fXY : ℝ → ℝ → ℝ`. -/
noncomputable def marginalY (fXY : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, fXY x y

theorem marginalY_def (fXY : ℝ → ℝ → ℝ) (y : ℝ) :
    marginalY fXY y = ∫ x : ℝ, fXY x y := by
  rfl

/-- Second-moment weighted marginal `h_X(x) = ∫ y^2 f_{X,Y}(x, y) dy` for the `X` coordinate. -/
noncomputable def weightedDensityX (fXY : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, y ^ 2 * fXY x y

theorem weightedDensityX_def (fXY : ℝ → ℝ → ℝ) (x : ℝ) :
    weightedDensityX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y := by
  rfl

/-- Second-moment weighted marginal `h_Y(y) = ∫ x^2 f_{X,Y}(x, y) dx` for the `Y` coordinate. -/
noncomputable def weightedDensityY (fXY : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ 2 * fXY x y

theorem weightedDensityY_def (fXY : ℝ → ℝ → ℝ) (y : ℝ) :
    weightedDensityY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y := by
  rfl

/-- Conditional second moment `w_X(x) = E[Y^2 | X = x] = (∫ y^2 f_{X,Y}(x, y) dy) / f_X(x)`. -/
noncomputable def condSecondMomentX (fXY : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, y ^ 2 * fXY x y) / marginalX fXY x

theorem condSecondMomentX_def (fXY : ℝ → ℝ → ℝ) (x : ℝ) :
    condSecondMomentX fXY x = (∫ y : ℝ, y ^ 2 * fXY x y) / marginalX fXY x := by
  rfl

/-- Conditional second moment `w_Y(y) = E[X^2 | Y = y] = (∫ x^2 f_{X,Y}(x, y) dx) / f_Y(y)`. -/
noncomputable def condSecondMomentY (fXY : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x : ℝ, x ^ 2 * fXY x y) / marginalY fXY y

theorem condSecondMomentY_def (fXY : ℝ → ℝ → ℝ) (y : ℝ) :
    condSecondMomentY fXY y = (∫ x : ℝ, x ^ 2 * fXY x y) / marginalY fXY y := by
  rfl

/-- Conditional mean `μ_{Y|X}(x) = E[Y | X = x] = (∫ y f_{X,Y}(x, y) dy) / f_X(x)`. -/
noncomputable def condMeanYGivenX (fXY : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, y * fXY x y) / marginalX fXY x

theorem condMeanYGivenX_def (fXY : ℝ → ℝ → ℝ) (x : ℝ) :
    condMeanYGivenX fXY x = (∫ y : ℝ, y * fXY x y) / marginalX fXY x := by
  rfl

/-- Conditional mean `μ_{X|Y}(y) = E[X | Y = y] = (∫ x f_{X,Y}(x, y) dx) / f_Y(y)`. -/
noncomputable def condMeanXGivenY (fXY : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ x : ℝ, x * fXY x y) / marginalY fXY y

theorem condMeanXGivenY_def (fXY : ℝ → ℝ → ℝ) (y : ℝ) :
    condMeanXGivenY fXY y = (∫ x : ℝ, x * fXY x y) / marginalY fXY y := by
  rfl

/-- When `f_X(x) ≠ 0`, the product `f_X(x) w_X(x)` recovers `∫ y^2 f_{X,Y}(x, y) dy`. -/
theorem marginalX_mul_condSecondMomentX (fXY : ℝ → ℝ → ℝ) (x : ℝ)
    (hx : marginalX fXY x ≠ 0) :
    marginalX fXY x * condSecondMomentX fXY x = ∫ y : ℝ, y ^ 2 * fXY x y := by
  unfold condSecondMomentX
  exact mul_div_cancel₀ _ hx

/-- When `f_X(x) ≠ 0`, `f_X(x) w_X(x) = weightedDensityX fXY x`. -/
theorem marginalX_mul_condSecondMomentX_eq_weightedDensityX (fXY : ℝ → ℝ → ℝ) (x : ℝ)
    (hx : marginalX fXY x ≠ 0) :
    marginalX fXY x * condSecondMomentX fXY x = weightedDensityX fXY x :=
  marginalX_mul_condSecondMomentX fXY x hx

/-- When `f_Y(y) ≠ 0`, the product `f_Y(y) w_Y(y)` recovers `∫ x^2 f_{X,Y}(x, y) dx`. -/
theorem marginalY_mul_condSecondMomentY (fXY : ℝ → ℝ → ℝ) (y : ℝ)
    (hy : marginalY fXY y ≠ 0) :
    marginalY fXY y * condSecondMomentY fXY y = ∫ x : ℝ, x ^ 2 * fXY x y := by
  unfold condSecondMomentY
  exact mul_div_cancel₀ _ hy

/-- When `f_Y(y) ≠ 0`, `f_Y(y) w_Y(y) = weightedDensityY fXY y`. -/
theorem marginalY_mul_condSecondMomentY_eq_weightedDensityY (fXY : ℝ → ℝ → ℝ) (y : ℝ)
    (hy : marginalY fXY y ≠ 0) :
    marginalY fXY y * condSecondMomentY fXY y = weightedDensityY fXY y :=
  marginalY_mul_condSecondMomentY fXY y hy

/-- When `f_X(x) ≠ 0`, the product `f_X(x) μ_{Y|X}(x)` recovers `∫ y f_{X,Y}(x, y) dy`. -/
theorem marginalX_mul_condMeanYGivenX (fXY : ℝ → ℝ → ℝ) (x : ℝ)
    (hx : marginalX fXY x ≠ 0) :
    marginalX fXY x * condMeanYGivenX fXY x = ∫ y : ℝ, y * fXY x y := by
  unfold condMeanYGivenX
  exact mul_div_cancel₀ _ hx

/-- When `f_Y(y) ≠ 0`, the product `f_Y(y) μ_{X|Y}(y)` recovers `∫ x f_{X,Y}(x, y) dx`. -/
theorem marginalY_mul_condMeanXGivenY (fXY : ℝ → ℝ → ℝ) (y : ℝ)
    (hy : marginalY fXY y ≠ 0) :
    marginalY fXY y * condMeanXGivenY fXY y = ∫ x : ℝ, x * fXY x y := by
  unfold condMeanXGivenY
  exact mul_div_cancel₀ _ hy

/-- Conditioning identity `E[Y^2 e_X^2] = E[w_X(X) e_X^2]` in joint-density form via Fubini's
theorem. -/
theorem integral_y_sq_mul_quantError_sq_eq (fXY : ℝ → ℝ → ℝ) (Q_X : ℝ → ℝ)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2))
    (hpos : ∀ x : ℝ, marginalX fXY x ≠ 0) :
    (∫ p : ℝ × ℝ, p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2) =
      ∫ x : ℝ, marginalX fXY x * condSecondMomentX fXY x * quantError Q_X x ^ 2 := by
  change (∫ p : ℝ × ℝ, p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 ∂(volume.prod volume)) = _
  rw [integral_prod _ hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfactor : (fun y : ℝ ↦ y ^ 2 * quantError Q_X x ^ 2 * fXY x y) =
      fun y : ℝ ↦ (y ^ 2 * fXY x y) * quantError Q_X x ^ 2 := by
    ext y
    ring
  rw [hfactor, integral_mul_const, marginalX_mul_condSecondMomentX fXY x (hpos x)]

/-- Conditioning identity `E[X^2 e_Y^2] = E[w_Y(Y) e_Y^2]` in joint-density form via Fubini's
theorem. -/
theorem integral_x_sq_mul_quantError_sq_eq (fXY : ℝ → ℝ → ℝ) (Q_Y : ℝ → ℝ)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2))
    (hpos : ∀ y : ℝ, marginalY fXY y ≠ 0) :
    (∫ p : ℝ × ℝ, p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) =
      ∫ y : ℝ, marginalY fXY y * condSecondMomentY fXY y * quantError Q_Y y ^ 2 := by
  change (∫ p : ℝ × ℝ, p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2 ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hfactor : (fun x : ℝ ↦ x ^ 2 * quantError Q_Y y ^ 2 * fXY x y) =
      fun x : ℝ ↦ (x ^ 2 * fXY x y) * quantError Q_Y y ^ 2 := by
    ext x
    ring
  rw [hfactor, integral_mul_const, marginalY_mul_condSecondMomentY fXY y (hpos y)]

/-- Conditioning identity `E[Y e_X] = E[μ_{Y|X}(X) e_X]` in joint-density form via Fubini's
theorem. -/
theorem integral_y_mul_quantError_eq (fXY : ℝ → ℝ → ℝ) (Q_X : ℝ → ℝ)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ p.2 * quantError Q_X p.1 * fXY p.1 p.2))
    (hpos : ∀ x : ℝ, marginalX fXY x ≠ 0) :
    (∫ p : ℝ × ℝ, p.2 * quantError Q_X p.1 * fXY p.1 p.2) =
      ∫ x : ℝ, marginalX fXY x * condMeanYGivenX fXY x * quantError Q_X x := by
  change (∫ p : ℝ × ℝ, p.2 * quantError Q_X p.1 * fXY p.1 p.2 ∂(volume.prod volume)) = _
  rw [integral_prod _ hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfactor : (fun y : ℝ ↦ y * quantError Q_X x * fXY x y) =
      fun y : ℝ ↦ (y * fXY x y) * quantError Q_X x := by
    ext y
    ring
  rw [hfactor, integral_mul_const, marginalX_mul_condMeanYGivenX fXY x (hpos x)]

/-- Conditioning identity `E[X e_Y] = E[μ_{X|Y}(Y) e_Y]` in joint-density form via Fubini's
theorem. -/
theorem integral_x_mul_quantError_eq (fXY : ℝ → ℝ → ℝ) (Q_Y : ℝ → ℝ)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ p.1 * quantError Q_Y p.2 * fXY p.1 p.2))
    (hpos : ∀ y : ℝ, marginalY fXY y ≠ 0) :
    (∫ p : ℝ × ℝ, p.1 * quantError Q_Y p.2 * fXY p.1 p.2) =
      ∫ y : ℝ, marginalY fXY y * condMeanXGivenY fXY y * quantError Q_Y y := by
  change (∫ p : ℝ × ℝ, p.1 * quantError Q_Y p.2 * fXY p.1 p.2 ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hfactor : (fun x : ℝ ↦ x * quantError Q_Y y * fXY x y) =
      fun x : ℝ ↦ (x * fXY x y) * quantError Q_Y y := by
    ext x
    ring
  rw [hfactor, integral_mul_const, marginalY_mul_condMeanXGivenY fXY y (hpos y)]

/-- Two-scalar reduction of the dominant second-moment terms:
`E[Y^2 e_X^2] + E[X^2 e_Y^2] = ∫ f_X(x) w_X(x) e_X(x)^2 dx + ∫ f_Y(y) w_Y(y) e_Y(y)^2 dy`. -/
theorem integral_dominant_terms_eq_weighted_scalar (fXY : ℝ → ℝ → ℝ) (Q_X Q_Y : ℝ → ℝ)
    (hIntX : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2))
    (hIntY : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2))
    (hposX : ∀ x : ℝ, marginalX fXY x ≠ 0)
    (hposY : ∀ y : ℝ, marginalY fXY y ≠ 0) :
    (∫ p : ℝ × ℝ, p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2) +
        (∫ p : ℝ × ℝ, p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) =
      (∫ x : ℝ, marginalX fXY x * condSecondMomentX fXY x * quantError Q_X x ^ 2) +
        (∫ y : ℝ, marginalY fXY y * condSecondMomentY fXY y * quantError Q_Y y ^ 2) := by
  rw [integral_y_sq_mul_quantError_sq_eq fXY Q_X hIntX hposX,
    integral_x_sq_mul_quantError_sq_eq fXY Q_Y hIntY hposY]

/-- High-rate normalization integral `I_X = ∫ (f_X(x) w_X(x))^{1/3} dx` for the `X` quantizer. -/
noncomputable def integralConstX (fXY : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3)

theorem integralConstX_def (fXY : ℝ → ℝ → ℝ) :
    integralConstX fXY =
      ∫ x : ℝ, (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3) := by
  rfl

/-- High-rate normalization integral `I_Y = ∫ (f_Y(y) w_Y(y))^{1/3} dy` for the `Y` quantizer. -/
noncomputable def integralConstY (fXY : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3)

theorem integralConstY_def (fXY : ℝ → ℝ → ℝ) :
    integralConstY fXY =
      ∫ y : ℝ, (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Asymptotically optimal companding point density
`λ_X*(x) = (f_X(x) w_X(x))^{1/3} / I_X` for the `X` quantizer. -/
noncomputable def optimalDensityX (fXY : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3) / integralConstX fXY

theorem optimalDensityX_def (fXY : ℝ → ℝ → ℝ) (x : ℝ) :
    optimalDensityX fXY x =
      (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3) / integralConstX fXY := by
  rfl

/-- Asymptotically optimal companding point density
`λ_Y*(y) = (f_Y(y) w_Y(y))^{1/3} / I_Y` for the `Y` quantizer. -/
noncomputable def optimalDensityY (fXY : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3) / integralConstY fXY

theorem optimalDensityY_def (fXY : ℝ → ℝ → ℝ) (y : ℝ) :
    optimalDensityY fXY y =
      (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3) / integralConstY fXY := by
  rfl

/-- The optimal point density `λ_X*` integrates to `1` whenever `I_X ≠ 0`. -/
theorem integral_optimalDensityX_eq_one (fXY : ℝ → ℝ → ℝ)
    (hIX : integralConstX fXY ≠ 0) :
    (∫ x : ℝ, optimalDensityX fXY x) = 1 := by
  unfold optimalDensityX
  rw [integral_div]
  exact div_self hIX

/-- The optimal point density `λ_Y*` integrates to `1` whenever `I_Y ≠ 0`. -/
theorem integral_optimalDensityY_eq_one (fXY : ℝ → ℝ → ℝ)
    (hIY : integralConstY fXY ≠ 0) :
    (∫ y : ℝ, optimalDensityY fXY y) = 1 := by
  unfold optimalDensityY
  rw [integral_div]
  exact div_self hIY

/-! ### Section 2.1 & 2.2 (Corollary 1): Fixed-Rate Identification and Optimal Bit Split -/

/-- Fixed-rate bit rate `R = log₂ K` associated with a `K`-level scalar quantizer. -/
noncomputable def quantRate (K : ℝ) : ℝ :=
  Real.logb 2 K

theorem quantRate_def (K : ℝ) :
    quantRate K = Real.logb 2 K := by
  rfl

@[simp, grind =]
theorem rpow_two_quantRate {K : ℝ} (hK : 0 < K) :
    (2 : ℝ) ^ quantRate K = K :=
  Real.rpow_logb (by norm_num) (by norm_num) hK

theorem rpow_two_neg_two_mul_quantRate {K : ℝ} (hK : 0 < K) :
    (2 : ℝ) ^ (-2 * quantRate K) = 1 / K ^ 2 := by
  have h1 : -2 * quantRate K = quantRate K * (-2 : ℝ) := by ring
  rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_two_quantRate hK]
  rw [Real.rpow_neg hK.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]

/-- High-rate distortion coefficient `α = I^3 / 12` appearing in the rate-distortion form
`α * 2^{-2R}`. -/
noncomputable def rateCoeff (I : ℝ) : ℝ :=
  I ^ 3 / 12

theorem rateCoeff_def (I : ℝ) :
    rateCoeff I = I ^ 3 / 12 := by
  rfl

/-- Equivalence between the level-count form `m n k (I_X^3 / (12 K_X^2) + I_Y^3 / (12 K_Y^2))`
and the fixed-rate form `m n k (α_X 2^{-2 R_X} + α_Y 2^{-2 R_Y})`. -/
theorem leadingMSE_eq_rateForm (m n k : ℕ) (I_X I_Y K_X K_Y : ℝ)
    (hKX : 0 < K_X) (hKY : 0 < K_Y) :
    (m : ℝ) * (n : ℝ) * (k : ℝ) *
        (I_X ^ 3 / (12 * K_X ^ 2) + I_Y ^ 3 / (12 * K_Y ^ 2)) =
      (m : ℝ) * (n : ℝ) * (k : ℝ) *
        (rateCoeff I_X * (2 : ℝ) ^ (-2 * quantRate K_X) +
          rateCoeff I_Y * (2 : ℝ) ^ (-2 * quantRate K_Y)) := by
  rw [rpow_two_neg_two_mul_quantRate hKX, rpow_two_neg_two_mul_quantRate hKY]
  unfold rateCoeff
  ring

/-- Optimal bit rate `R_X* = R / 2 + (1 / 4) log₂(α_X / α_Y)` allocated to the `X` quantizer
under a fixed pair rate budget `R = R_X + R_Y`. -/
noncomputable def optimalRateX (R α_X α_Y : ℝ) : ℝ :=
  R / 2 + (1 / 4) * Real.logb 2 (α_X / α_Y)

theorem optimalRateX_def (R α_X α_Y : ℝ) :
    optimalRateX R α_X α_Y = R / 2 + (1 / 4) * Real.logb 2 (α_X / α_Y) := by
  rfl

/-- Optimal bit rate `R_Y* = R / 2 - (1 / 4) log₂(α_X / α_Y)` allocated to the `Y` quantizer
under a fixed pair rate budget `R = R_X + R_Y`. -/
noncomputable def optimalRateY (R α_X α_Y : ℝ) : ℝ :=
  R / 2 - (1 / 4) * Real.logb 2 (α_X / α_Y)

theorem optimalRateY_def (R α_X α_Y : ℝ) :
    optimalRateY R α_X α_Y = R / 2 - (1 / 4) * Real.logb 2 (α_X / α_Y) := by
  rfl

/-- The optimal bit rates `R_X*` and `R_Y*` sum to the total pair rate `R`. -/
@[simp, grind =]
theorem optimalRateX_add_optimalRateY (R α_X α_Y : ℝ) :
    optimalRateX R α_X α_Y + optimalRateY R α_X α_Y = R := by
  unfold optimalRateX optimalRateY
  ring

/-- The difference `R_X* - R_Y*` equals `(1 / 2) log₂(α_X / α_Y)`. -/
theorem optimalRateX_sub_optimalRateY (R α_X α_Y : ℝ) :
    optimalRateX R α_X α_Y - optimalRateY R α_X α_Y =
      (1 / 2) * Real.logb 2 (α_X / α_Y) := by
  unfold optimalRateX optimalRateY
  ring

private theorem sq_rpow_two (t : ℝ) :
    ((2 : ℝ) ^ t) ^ 2 = (2 : ℝ) ^ (2 * t) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ t) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  norm_num
  ring

private theorem optimalRateX_term_eq (R α_X α_Y : ℝ) (hαX : 0 < α_X) (hαY : 0 < α_Y) :
    α_X * (2 : ℝ) ^ (-2 * optimalRateX R α_X α_Y) =
      Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) := by
  have hdiv : 0 < α_X / α_Y := div_pos hαX hαY
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hLHS_nonneg : 0 ≤ α_X * (2 : ℝ) ^ (-2 * optimalRateX R α_X α_Y) :=
    mul_nonneg hαX.le (Real.rpow_nonneg h2pos _)
  have hRHS_nonneg : 0 ≤ Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h2pos _)
  rw [← Real.sqrt_sq hLHS_nonneg, ← Real.sqrt_sq hRHS_nonneg]
  congr 1
  rw [mul_pow, mul_pow, sq_rpow_two, sq_rpow_two, Real.sq_sqrt (mul_pos hαX hαY).le]
  have hexp : 2 * (-2 * optimalRateX R α_X α_Y) = -2 * R + -Real.logb 2 (α_X / α_Y) := by
    unfold optimalRateX
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg h2pos,
    Real.rpow_logb (by norm_num) (by norm_num) hdiv, inv_div]
  have hne : α_X ≠ 0 := hαX.ne'
  field_simp

private theorem optimalRateY_term_eq (R α_X α_Y : ℝ) (hαX : 0 < α_X) (hαY : 0 < α_Y) :
    α_Y * (2 : ℝ) ^ (-2 * optimalRateY R α_X α_Y) =
      Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) := by
  have hdiv : 0 < α_X / α_Y := div_pos hαX hαY
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hLHS_nonneg : 0 ≤ α_Y * (2 : ℝ) ^ (-2 * optimalRateY R α_X α_Y) :=
    mul_nonneg hαY.le (Real.rpow_nonneg h2pos _)
  have hRHS_nonneg : 0 ≤ Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h2pos _)
  rw [← Real.sqrt_sq hLHS_nonneg, ← Real.sqrt_sq hRHS_nonneg]
  congr 1
  rw [mul_pow, mul_pow, sq_rpow_two, sq_rpow_two, Real.sq_sqrt (mul_pos hαX hαY).le]
  have hexp : 2 * (-2 * optimalRateY R α_X α_Y) = -2 * R + Real.logb 2 (α_X / α_Y) := by
    unfold optimalRateY
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hdiv]
  have hne : α_Y ≠ 0 := hαY.ne'
  field_simp

/-- At the optimal bit allocation `(R_X*, R_Y*)`, the two weighted rate-distortion terms are
equal and sum to `2 √(α_X α_Y) 2^{-R}`. -/
theorem optimalRate_eval (R α_X α_Y : ℝ) (hαX : 0 < α_X) (hαY : 0 < α_Y) :
    α_X * (2 : ℝ) ^ (-2 * optimalRateX R α_X α_Y) +
        α_Y * (2 : ℝ) ^ (-2 * optimalRateY R α_X α_Y) =
      2 * Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) := by
  rw [optimalRateX_term_eq R α_X α_Y hαX hαY, optimalRateY_term_eq R α_X α_Y hαX hαY]
  ring

private theorem rateObjective_sub_min_eq_sq (R α_X α_Y R_X R_Y : ℝ)
    (hαX : 0 < α_X) (hαY : 0 < α_Y) (hR : R_X + R_Y = R) :
    (α_X * (2 : ℝ) ^ (-2 * R_X) + α_Y * (2 : ℝ) ^ (-2 * R_Y)) -
        2 * Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) =
      (Real.sqrt α_X * (2 : ℝ) ^ (-R_X) - Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) ^ 2 := by
  have hu : (Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) ^ 2 = α_X * (2 : ℝ) ^ (-2 * R_X) := by
    rw [mul_pow, Real.sq_sqrt hαX.le, sq_rpow_two]
    ring_nf
  have hv : (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) ^ 2 = α_Y * (2 : ℝ) ^ (-2 * R_Y) := by
    rw [mul_pow, Real.sq_sqrt hαY.le, sq_rpow_two]
    ring_nf
  have huv : (Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) * (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) =
      Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) := by
    calc
      (Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) * (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y))
        = (Real.sqrt α_X * Real.sqrt α_Y) * ((2 : ℝ) ^ (-R_X) * (2 : ℝ) ^ (-R_Y)) := by ring
      _ = Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R_X + -R_Y) := by
          rw [← Real.sqrt_mul hαX.le, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R) := by
          congr 2
          linarith
  calc
    (α_X * (2 : ℝ) ^ (-2 * R_X) + α_Y * (2 : ℝ) ^ (-2 * R_Y)) -
        2 * Real.sqrt (α_X * α_Y) * (2 : ℝ) ^ (-R)
      = (Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) ^ 2 +
          (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) ^ 2 -
          2 * ((Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) * (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y))) := by
        rw [hu, hv, huv]
        ring
    _ = (Real.sqrt α_X * (2 : ℝ) ^ (-R_X) - Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) ^ 2 := by
        ring

/-- Optimality of the bit split `(R_X*, R_Y*)`: for any rate pair `(R_X, R_Y)` satisfying
`R_X + R_Y = R`, the leading distortion at `(R_X*, R_Y*)` is less than or equal to the
leading distortion at `(R_X, R_Y)`. -/
theorem optimalRate_le_of_add_eq (R α_X α_Y R_X R_Y : ℝ)
    (hαX : 0 < α_X) (hαY : 0 < α_Y) (hR : R_X + R_Y = R) :
    α_X * (2 : ℝ) ^ (-2 * optimalRateX R α_X α_Y) +
        α_Y * (2 : ℝ) ^ (-2 * optimalRateY R α_X α_Y) ≤
      α_X * (2 : ℝ) ^ (-2 * R_X) + α_Y * (2 : ℝ) ^ (-2 * R_Y) := by
  rw [optimalRate_eval R α_X α_Y hαX hαY, ← sub_nonneg,
    rateObjective_sub_min_eq_sq R α_X α_Y R_X R_Y hαX hαY hR]
  exact sq_nonneg _

/-- Uniqueness of the optimal bit split: for any `(R_X, R_Y)` with `R_X + R_Y = R`, equality
with the minimum leading distortion holds if and only if
`R_X = optimalRateX R α_X α_Y` and `R_Y = optimalRateY R α_X α_Y`. -/
theorem optimalRate_eq_iff (R α_X α_Y R_X R_Y : ℝ)
    (hαX : 0 < α_X) (hαY : 0 < α_Y) (hR : R_X + R_Y = R) :
    α_X * (2 : ℝ) ^ (-2 * R_X) + α_Y * (2 : ℝ) ^ (-2 * R_Y) =
        α_X * (2 : ℝ) ^ (-2 * optimalRateX R α_X α_Y) +
          α_Y * (2 : ℝ) ^ (-2 * optimalRateY R α_X α_Y) ↔
      R_X = optimalRateX R α_X α_Y ∧ R_Y = optimalRateY R α_X α_Y := by
  constructor
  · intro hEq
    rw [optimalRate_eval R α_X α_Y hαX hαY, ← sub_eq_zero,
      rateObjective_sub_min_eq_sq R α_X α_Y R_X R_Y hαX hαY hR, sq_eq_zero_iff, sub_eq_zero] at hEq
    have hSq : (Real.sqrt α_X * (2 : ℝ) ^ (-R_X)) ^ 2 =
        (Real.sqrt α_Y * (2 : ℝ) ^ (-R_Y)) ^ 2 := by
      rw [hEq]
    rw [mul_pow, mul_pow, Real.sq_sqrt hαX.le, Real.sq_sqrt hαY.le, sq_rpow_two, sq_rpow_two]
      at hSq
    have hPowPos : 0 < (2 : ℝ) ^ (2 * -R_X) := Real.rpow_pos_of_pos (by norm_num) _
    have hRatio : (2 : ℝ) ^ (2 * (R_X - R_Y)) = α_X / α_Y := by
      have hexp : 2 * (R_X - R_Y) = 2 * -R_Y - 2 * -R_X := by ring
      rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      rw [div_eq_iff hPowPos.ne', div_mul_eq_mul_div, eq_div_iff hαY.ne',
        mul_comm ((2 : ℝ) ^ (2 * -R_Y)), ← hSq]
    have hLog : 2 * (R_X - R_Y) = Real.logb 2 (α_X / α_Y) := by
      rw [← hRatio, Real.logb_rpow (by norm_num) (by norm_num)]
    unfold optimalRateX optimalRateY
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Each optimal quantizer level count `K_X* = 2^{R_X*}` differs from the geometric-mean level
count `2^{R/2}` by the factor `(α_X / α_Y)^{1/4}`. -/
theorem optimalLevel_div_halfRate (R α_X α_Y : ℝ) (hαX : 0 < α_X) (hαY : 0 < α_Y) :
    (2 : ℝ) ^ optimalRateX R α_X α_Y / (2 : ℝ) ^ (R / 2) =
      (α_X / α_Y) ^ ((1 : ℝ) / 4) := by
  have hdiv : 0 < α_X / α_Y := div_pos hαX hαY
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  have hexp : optimalRateX R α_X α_Y - R / 2 =
      Real.logb 2 (α_X / α_Y) * ((1 : ℝ) / 4) := by
    unfold optimalRateX
    ring
  rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hdiv]

/-- Repaired level-ratio form of the optimal bit split: when `K_X = 2^{R_X*}` and
`K_Y = 2^{R_Y*}`, subtracting `R_Y*` from `R_X*` yields `R_X* - R_Y* = (1/2) log₂(α_X / α_Y)`,
so the optimal level ratio satisfies `K_X / K_Y = (α_X / α_Y)^{1/2}`. -/
theorem optimalLevelRatio (R α_X α_Y : ℝ) (hαX : 0 < α_X) (hαY : 0 < α_Y) :
    (2 : ℝ) ^ optimalRateX R α_X α_Y / (2 : ℝ) ^ optimalRateY R α_X α_Y =
      (α_X / α_Y) ^ ((1 : ℝ) / 2) := by
  have hdiv : 0 < α_X / α_Y := div_pos hαX hαY
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), optimalRateX_sub_optimalRateY]
  have hexp : (1 / 2 : ℝ) * Real.logb 2 (α_X / α_Y) =
      Real.logb 2 (α_X / α_Y) * ((1 : ℝ) / 2) := by
    ring
  rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hdiv]

/-- Counterexample showing that for asymmetric distortion coefficients `α_X ≠ α_Y`
(e.g. `α_X = 16`, `α_Y = 1`), the optimal level ratio `2^{R_X*} / 2^{R_Y*}` equals `4` rather
than `(16 / 1)^{1/4} = 2`. -/
theorem optimalLevelRatio_ne_quarter_rpow (R : ℝ) :
    (2 : ℝ) ^ optimalRateX R 16 1 / (2 : ℝ) ^ optimalRateY R 16 1 ≠
      ((16 : ℝ) / 1) ^ ((1 : ℝ) / 4) := by
  rw [optimalLevelRatio R 16 1 (by norm_num) (by norm_num)]
  intro h
  have h16_half : ((16 : ℝ) / 1) ^ ((1 : ℝ) / 2) = 4 := by
    rw [div_one, show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h16_quarter : ((16 : ℝ) / 1) ^ ((1 : ℝ) / 4) = 2 := by
    rw [div_one, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end Papers.arxiv_2603_19559
