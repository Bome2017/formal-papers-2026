module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.ChannelZeroError
public import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Single-Shot Unmixing Conditioning and Typewriter Spectral Analysis

Formalization of the single-shot baseline conditioning analysis, smallest singular-value bounds,
high-probability best-arm identification sample complexity, and $C_5$/$C_6$ one-sided typewriter
channel examples from Merve Karakas, Osama Hanna, Lin F. Yang, and Christina Fragouli,
*"Best-Arm Identification with Noisy Actuation"*, `arXiv:2604.02255v1`
(`isit2026/isit_version.tex`, Section 3.2).

## Main declarations

- **Channel matrices, row stochasticity, and smallest singular value**:
  `channelMatrix`, `channelMatrix_def`, `channelMatrix_apply`, `channelMatrix_nonneg`,
  `channelMatrix_sum_row`, `IsRowStochastic`, `isRowStochastic_def`,
  `isRowStochastic_channelMatrix`, `smallestSingularValue`, `smallestSingularValue_def`,
  `smallestSingularValue_nonneg`, `smallestSingularValue_eq_zero_of_not_isUnit`,
  `smallestSingularValue_pos_of_isUnit`, `smallestSingularValue_inv_eq_l2OpNorm_inv`.
- **Unmixing conditioning bound and single-shot sample complexity**:
  `unmixing_l2_error_le`, `unmixing_l2_error_sq_le`,
  `smallestSingularValue_le_one_of_isRowStochastic`, `one_le_inv_sq_smallestSingularValue`,
  `abs_sub_lt_of_norm_toLp_sub_lt`, `lt_of_norm_toLp_sub_lt_of_gap_le`,
  `unmixing_bai_correct_with_high_prob`, `unmixing_bai_identifies_best_arm_with_high_prob`.
- **One-sided typewriter matrices and $C_5, C_6$ examples**:
  `cyclicShiftMatrix`, `cyclicShiftMatrix_def`, `cyclicShiftMatrix_apply`,
  `cyclicShiftMatrix_mulVec`, `cyclicShiftMatrix_pow_apply`, `cyclicShiftMatrix_pow_card`,
  `typewriterMatrix`, `typewriterMatrix_def`, `typewriterMatrix_apply`,
  `typewriterMatrix_eq_smul_one_add_smul_shift`, `typewriterMatrix_mulVec`,
  `channelMatrix_typewriterChannel`, `isRowStochastic_typewriterMatrix`,
  `norm_typewriterMatrix_mulVec_ge`, `smallestSingularValue_typewriterMatrix_ge`,
  `smallestSingularValue_typewriterMatrix_two_mul`, `not_isUnit_typewriterMatrix_two_mul_half`,
  `isUnit_typewriterMatrix_two_mul_iff`, `smallestSingularValue_typewriterMatrix_six`,
  `not_isUnit_typewriterMatrix_six_half`, `smallestSingularValue_typewriterMatrix_six_half`,
  `isUnit_typewriterMatrix_six_iff`, `typewriterMatrix_odd_telescoping`,
  `isUnit_typewriterMatrix_odd`, `smallestSingularValue_typewriterMatrix_odd_pos`,
  `isUnit_typewriterMatrix_five`, `smallestSingularValue_typewriterMatrix_five_pos`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Section `\label{sec:baseline}`: `channelMatrix`, `IsRowStochastic`,
    `isRowStochastic_channelMatrix`, `cyclicShiftMatrix`, `typewriterMatrix`,
    `typewriterMatrix_eq_smul_one_add_smul_shift`, `channelMatrix_typewriterChannel`.
  - Section `\label{sec:baseline-conditioning}`, Proposition 1:
    `smallestSingularValue`, `unmixing_l2_error_le`, `unmixing_l2_error_sq_le`,
    `unmixing_bai_correct_with_high_prob`, `unmixing_bai_identifies_best_arm_with_high_prob`.
  - Footnote 1 (conditioning bound $\sigma_{\min}(W) \le 1$ for square stochastic matrices):
    `smallestSingularValue_le_one_of_isRowStochastic`, `one_le_inv_sq_smallestSingularValue`.
  - Remark 2 and the $C_5$, $C_6$ examples: `norm_typewriterMatrix_mulVec_ge`,
    `smallestSingularValue_typewriterMatrix_two_mul`, `not_isUnit_typewriterMatrix_two_mul_half`,
    `smallestSingularValue_typewriterMatrix_six`, `not_isUnit_typewriterMatrix_six_half`,
    `typewriterMatrix_odd_telescoping`, `isUnit_typewriterMatrix_odd`,
    `smallestSingularValue_typewriterMatrix_odd_pos`, `isUnit_typewriterMatrix_five`,
    `smallestSingularValue_typewriterMatrix_five_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Matrix
open Filter MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2604_02255

/-! ### 1. Channel Matrices, Row Stochasticity, and Smallest Singular Value -/

section ChannelMatrixAndSingularValue

/-- The `K × K` real transition matrix associated with a discrete memoryless channel
`W : DiscreteChannel (Fin K) (Fin K)`, with `(i, j)`-entry `W(j ∣ i)`. -/
noncomputable def channelMatrix {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ (W i j).toReal

/-- Definitional unfolding of `channelMatrix`. -/
lemma channelMatrix_def {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) :
    channelMatrix W = Matrix.of fun i j ↦ (W i j).toReal := rfl

/-- Entrywise evaluation of `channelMatrix`. -/
@[simp, grind =]
theorem channelMatrix_apply {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (i j : Fin K) :
    channelMatrix W i j = (W i j).toReal := rfl

/-- Every entry of `channelMatrix W` is nonnegative. -/
theorem channelMatrix_nonneg {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (i j : Fin K) :
    0 ≤ channelMatrix W i j :=
  ENNReal.toReal_nonneg

/-- Each row of `channelMatrix W` sums to `1`. -/
theorem channelMatrix_sum_row {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) (i : Fin K) :
    ∑ j : Fin K, channelMatrix W i j = 1 := by
  have hsum : ∑ j : Fin K, W i j = 1 :=
    (hasSum_fintype fun j ↦ W i j).unique (W i).hasSum_coe_one
  simp_rw [channelMatrix_apply]
  rw [← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top (W i) j), hsum, ENNReal.toReal_one]

/-- A real `K × K` matrix is row-stochastic if all entries are nonnegative and each row sums
to `1`. -/
def IsRowStochastic {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1)

/-- Definitional unfolding of `IsRowStochastic`. -/
lemma isRowStochastic_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    IsRowStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) := Iff.rfl

/-- Every discrete channel transition matrix `channelMatrix W` is row-stochastic. -/
theorem isRowStochastic_channelMatrix {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K)) :
    IsRowStochastic (channelMatrix W) :=
  ⟨channelMatrix_nonneg W, channelMatrix_sum_row W⟩

/-- A row-stochastic matrix fixes the all-ones vector `fun _ ↦ 1`. -/
theorem IsRowStochastic.mulVec_const_one {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsRowStochastic A) :
    A *ᵥ (fun _ : Fin K ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext i
  simp [Matrix.mulVec, dotProduct, hA.2 i]

/-- The inverse of an invertible row-stochastic matrix fixes the all-ones vector `fun _ ↦ 1`. -/
theorem IsRowStochastic.inv_mulVec_const_one {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsRowStochastic A) (hUnit : IsUnit A) :
    (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ (fun _ : Fin K ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  calc
    (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ (fun _ : Fin K ↦ (1 : ℝ))
        = (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ (A *ᵥ (fun _ : Fin K ↦ (1 : ℝ))) := by
          rw [hA.mulVec_const_one]
    _ = ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1 * (hUnit.unit : GL (Fin K) ℝ).1) *ᵥ
          (fun _ : Fin K ↦ (1 : ℝ)) := by
          rw [Matrix.mulVec_mulVec, IsUnit.unit_spec]
    _ = fun _ ↦ 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- The smallest singular value $\sigma_{\min}(A)$ of a real `K × K` matrix `A`, defined as the
`(K - 1)`-th singular value of `Matrix.toEuclideanLin A` (which equals `0` when `K = 0`). -/
noncomputable def smallestSingularValue {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues (K - 1)

/-- Definitional unfolding of `smallestSingularValue`. -/
lemma smallestSingularValue_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    smallestSingularValue A = (Matrix.toEuclideanLin A).singularValues (K - 1) := rfl

/-- The smallest singular value of any real `K × K` matrix is nonnegative. -/
theorem smallestSingularValue_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ smallestSingularValue A :=
  (Matrix.toEuclideanLin A).singularValues_nonneg (K - 1)

/-- For `0 < K`, any non-invertible `K × K` real matrix has smallest singular value `0`. -/
theorem smallestSingularValue_eq_zero_of_not_isUnit {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : ¬ IsUnit A) :
    smallestSingularValue A = 0 := by
  have hdet : A.det = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hA
    exact hA
  have hprod : ∏ i : Fin K, (Matrix.toEuclideanLin A).singularValues i = 0 := by
    rw [Matrix.prod_singularValues_eq_norm_det, hdet, norm_zero]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hle : smallestSingularValue A ≤ (Matrix.toEuclideanLin A).singularValues i :=
    (Matrix.toEuclideanLin A).singularValues_antitone (by omega)
  exact le_antisymm (hle.trans hi.le) (smallestSingularValue_nonneg A)

/-- For `0 < K`, the smallest singular value of an invertible `K × K` real matrix is strictly
positive. -/
theorem smallestSingularValue_pos_of_isUnit {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsUnit A) :
    0 < smallestSingularValue A := by
  have h := Matrix.singularValues_pos_of_mem_gl hA.unit ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  simpa only [smallestSingularValue_def, IsUnit.unit_spec] using h

/-- For `0 < K` and an invertible `K × K` real matrix `A`, the reciprocal of
`smallestSingularValue A` equals the Euclidean `ℓ²` operator norm of `A⁻¹`. -/
theorem smallestSingularValue_inv_eq_l2OpNorm_inv {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsUnit A) :
    (smallestSingularValue A)⁻¹ =
      ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ)
        ((hA.unit⁻¹ : GL (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ)‖ := by
  have h := Matrix.singularValues_last_inv_eq_l2OpNorm_inv hK hA.unit
  simpa only [smallestSingularValue_def, IsUnit.unit_spec] using h

end ChannelMatrixAndSingularValue

/-! ### 2. Unmixing Conditioning Bound and Single-Shot Sample Complexity -/

section UnmixingAndSampleComplexity

/-- Deterministic `ℓ²` unmixing error bound: for an invertible mixing matrix `W`,
$\|\hat{\mu} - \mu\|_2 \le \sigma_{\min}(W)^{-1} \|\hat{\tilde{\mu}} - \tilde{\mu}\|_2$
where $\tilde{\mu} = W\mu$ and $\hat{\mu} = W^{-1}\hat{\tilde{\mu}}$. -/
theorem unmixing_l2_error_le {K : ℕ} (hK : 0 < K) {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsUnit W) (μ μtilde_hat : Fin K → ℝ) :
    ‖WithLp.toLp 2 ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ μtilde_hat - μ)‖ ≤
      (smallestSingularValue W)⁻¹ * ‖WithLp.toLp 2 (μtilde_hat - W *ᵥ μ)‖ := by
  have hdiff : (hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ μtilde_hat - μ =
      (hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ (μtilde_hat - W *ᵥ μ) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hinv : (hW.unit⁻¹ : GL (Fin K) ℝ).1 * W = 1 := by
      calc
        (hW.unit⁻¹ : GL (Fin K) ℝ).1 * W
            = (hW.unit⁻¹ : GL (Fin K) ℝ).1 * (hW.unit : GL (Fin K) ℝ).1 := by
              rw [IsUnit.unit_spec]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hinv, Matrix.one_mulVec]
  rw [hdiff, ← Matrix.toEuclideanCLM_toLp, smallestSingularValue_inv_eq_l2OpNorm_inv hK hW]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Squared `ℓ²` unmixing error bound:
$\|\hat{\mu} - \mu\|_2^2 \le \sigma_{\min}(W)^{-2} \|\hat{\tilde{\mu}} - \tilde{\mu}\|_2^2$. -/
theorem unmixing_l2_error_sq_le {K : ℕ} (hK : 0 < K) {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : IsUnit W) (μ μtilde_hat : Fin K → ℝ) :
    ‖WithLp.toLp 2 ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ μtilde_hat - μ)‖ ^ 2 ≤
      (smallestSingularValue W)⁻¹ ^ 2 * ‖WithLp.toLp 2 (μtilde_hat - W *ᵥ μ)‖ ^ 2 := by
  have h := unmixing_l2_error_le hK hW μ μtilde_hat
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [mul_pow] at hsq

/-- For any `0 < K` and row-stochastic `K × K` matrix `W`, $\sigma_{\min}(W) \le 1$. -/
theorem smallestSingularValue_le_one_of_isRowStochastic {K : ℕ} (hK : 0 < K)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsRowStochastic W) :
    smallestSingularValue W ≤ 1 := by
  by_cases hUnit : IsUnit W
  · let ones : Fin K → ℝ := fun _ ↦ 1
    have hnorm_pos : 0 < ‖WithLp.toLp 2 ones‖ := by
      rw [norm_pos_iff]
      intro h0
      have h0' : (WithLp.toLp 2 ones) ⟨0, hK⟩ = 0 := by rw [h0]; rfl
      exact one_ne_zero h0'
    have hfixed : (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ ones = ones :=
      hW.inv_mulVec_const_one hUnit
    have hbound : 1 * ‖WithLp.toLp 2 ones‖ ≤
        (smallestSingularValue W)⁻¹ * ‖WithLp.toLp 2 ones‖ := by
      calc
        1 * ‖WithLp.toLp 2 ones‖ = ‖WithLp.toLp 2 ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ ones)‖ := by
          rw [hfixed, one_mul]
        _ = ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ)
              ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1) (WithLp.toLp 2 ones)‖ := by
          rw [Matrix.toEuclideanCLM_toLp]
        _ ≤ ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ)
              ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1)‖ * ‖WithLp.toLp 2 ones‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = (smallestSingularValue W)⁻¹ * ‖WithLp.toLp 2 ones‖ := by
          rw [smallestSingularValue_inv_eq_l2OpNorm_inv hK hUnit]
    have hinv_ge : 1 ≤ (smallestSingularValue W)⁻¹ := le_of_mul_le_mul_right hbound hnorm_pos
    have hσ_pos : 0 < smallestSingularValue W := smallestSingularValue_pos_of_isUnit hK hUnit
    exact (one_le_inv₀ hσ_pos).mp hinv_ge
  · rw [smallestSingularValue_eq_zero_of_not_isUnit hK hUnit]
    exact zero_le_one

/-- For any `0 < K` and invertible row-stochastic `K × K` matrix `W`,
$1 \le \sigma_{\min}(W)^{-2}$, so unmixing never improves sample complexity over direct
actuation. -/
theorem one_le_inv_sq_smallestSingularValue {K : ℕ} (hK : 0 < K)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsRowStochastic W) (hUnit : IsUnit W) :
    1 ≤ (smallestSingularValue W)⁻¹ ^ 2 := by
  have hσ_pos : 0 < smallestSingularValue W := smallestSingularValue_pos_of_isUnit hK hUnit
  have hσ_le : smallestSingularValue W ≤ 1 := smallestSingularValue_le_one_of_isRowStochastic hK hW
  have hinv_ge : 1 ≤ (smallestSingularValue W)⁻¹ := (one_le_inv₀ hσ_pos).mpr hσ_le
  simpa using pow_le_pow_left₀ zero_le_one hinv_ge 2

/-- Entrywise deviation bound from Euclidean `ℓ²` norm: if `‖WithLp.toLp 2 (μhat - μ)‖ < r`,
then `|μhat a - μ a| < r` for every arm `a`. -/
theorem abs_sub_lt_of_norm_toLp_sub_lt {K : ℕ} {μhat μ : Fin K → ℝ} {r : ℝ}
    (h : ‖WithLp.toLp 2 (μhat - μ)‖ < r) (a : Fin K) :
    |μhat a - μ a| < r := by
  have hle : |μhat a - μ a| ≤ ‖WithLp.toLp 2 (μhat - μ)‖ := by
    have hsq : (μhat a - μ a) ^ 2 ≤ ‖WithLp.toLp 2 (μhat - μ)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i : Fin K ↦ (μhat i - μ i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ a)
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
  exact hle.trans_lt h

/-- If the `ℓ²` estimation error satisfies `‖WithLp.toLp 2 (μhat - μ)‖ < Δ / 2` and arm `aStar`
exceeds arm `a` by at least `Δ`, then `μhat a < μhat aStar`. -/
theorem lt_of_norm_toLp_sub_lt_of_gap_le {K : ℕ} {μhat μ : Fin K → ℝ} {aStar a : Fin K} {Δ : ℝ}
    (h : ‖WithLp.toLp 2 (μhat - μ)‖ < Δ / 2) (hgap : Δ ≤ μ aStar - μ a) :
    μhat a < μhat aStar := by
  have ha : |μhat a - μ a| < Δ / 2 := abs_sub_lt_of_norm_toLp_sub_lt h a
  have haStar : |μhat aStar - μ aStar| < Δ / 2 := abs_sub_lt_of_norm_toLp_sub_lt h aStar
  rw [abs_lt] at ha haStar
  linarith

private lemma norm_toLp_lt_sqrt_mul_of_forall_abs_lt {K : ℕ} (hK : 0 < K)
    {v : Fin K → ℝ} {ε : ℝ} (hε : 0 < ε) (hv : ∀ i : Fin K, |v i| < ε) :
    ‖WithLp.toLp 2 v‖ < Real.sqrt (K : ℝ) * ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin K, (v i) ^ 2 < ∑ _i : Fin K, ε ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
    rw [← sq_abs]
    exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mpr (hv i)
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 < (Real.sqrt (K : ℝ) * ε) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hK_pos.le]
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- High-probability `ℓ²` accuracy of the single-shot unmixing estimator: under independent
`1`-sub-Gaussian reward streams with command-conditioned means `(W *ᵥ μ) i`, drawing
`m ≥ 8 K σ_min(W)⁻² Δ⁻² log(2K / δ)` samples per command (`K * m` total pulls) guarantees
`‖WithLp.toLp 2 (μhat - μ)‖ < Δ / 2` with probability at least `1 - δ`. -/
theorem unmixing_bai_correct_with_high_prob {K : ℕ} (hK : 0 < K)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsUnit W) (μ : Fin K → ℝ)
    (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hsubG : ∀ i : Fin K, HasSubgaussianMGF (fun x : ℝ ↦ x - (W *ᵥ μ) i) 1 (ν i))
    {δ Δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΔ : 0 < Δ)
    (m : ℕ)
    (hm : 8 * (K : ℝ) * (smallestSingularValue W)⁻¹ ^ 2 * Δ⁻¹ ^ 2 *
      Real.log (2 * (K : ℝ) / δ) ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.infinitePi
      (fun i : Fin K ↦ Measure.infinitePi (fun _ : ℕ ↦ ν i))).real
      {ω : Fin K → ℕ → ℝ |
        ‖WithLp.toLp 2 ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ
          (fun i ↦ (∑ s ∈ Finset.range m, ω i s) / (m : ℝ)) - μ)‖ < Δ / 2} := by
  let P : Measure (Fin K → ℕ → ℝ) :=
    Measure.infinitePi (fun i : Fin K ↦ Measure.infinitePi (fun _ : ℕ ↦ ν i))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hσ_pos : 0 < smallestSingularValue W := smallestSingularValue_pos_of_isUnit hK hW
  have hlog_gt : 1 < 2 * (K : ℝ) / δ := by
    have hdiv : (2 * (K : ℝ)) / 1 ≤ (2 * (K : ℝ)) / δ :=
      div_le_div_of_nonneg_left (by positivity) hδ₀ hδ₁
    linarith
  have hlog_pos : 0 < Real.log (2 * (K : ℝ) / δ) := Real.log_pos hlog_gt
  have hrhs_pos : 0 < 8 * (K : ℝ) * (smallestSingularValue W)⁻¹ ^ 2 * Δ⁻¹ ^ 2 *
      Real.log (2 * (K : ℝ) / δ) := by positivity
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := hrhs_pos.trans_le hm
  let ε : ℝ := (Δ / 2) * smallestSingularValue W / Real.sqrt (K : ℝ)
  have hε_pos : 0 < ε := by positivity
  let μtilde_hat : (Fin K → ℕ → ℝ) → Fin K → ℝ :=
    fun ω i ↦ (∑ s ∈ Finset.range m, ω i s) / (m : ℝ)
  let B : Fin K → Set (Fin K → ℕ → ℝ) :=
    fun i ↦ {ω | ε ≤ |μtilde_hat ω i - (W *ᵥ μ) i|}
  have hB_meas : ∀ i : Fin K, MeasurableSet (B i) := by
    intro i
    have hm_coord : Measurable (fun ω : Fin K → ℕ → ℝ ↦ μtilde_hat ω i - (W *ᵥ μ) i) := by
      refine Measurable.sub (Measurable.div_const ?_ _) measurable_const
      exact Finset.measurable_sum _ fun s _ ↦
        (measurable_pi_apply s).comp (measurable_pi_apply i)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hm_coord)
  have h_uncurry_pos :
      iIndepFun (fun (p : Fin K × ℕ) (ω : Fin K → ℕ → ℝ) ↦ ω p.1 p.2 - (W *ᵥ μ) p.1) P :=
    iIndepFun_uncurry_infinitePi' (X := fun (i : Fin K) (_ : ℕ) (x : ℝ) ↦ x - (W *ᵥ μ) i)
      (fun i (_ : ℕ) ↦ ν i) (fun i _ ↦ measurable_id.sub_const _)
  have h_uncurry_neg :
      iIndepFun (fun (p : Fin K × ℕ) (ω : Fin K → ℕ → ℝ) ↦ -(ω p.1 p.2 - (W *ᵥ μ) p.1)) P :=
    iIndepFun_uncurry_infinitePi' (X := fun (i : Fin K) (_ : ℕ) (x : ℝ) ↦ -(x - (W *ᵥ μ) i))
      (fun i (_ : ℕ) ↦ ν i) (fun i _ ↦ (measurable_id.sub_const _).neg)
  have hB_prob : ∀ i : Fin K, P.real (B i) ≤ δ / (K : ℝ) := by
    intro i
    have hmap_eval : P.map (fun ω : Fin K → ℕ → ℝ ↦ ω i) =
        Measure.infinitePi (fun _ : ℕ ↦ ν i) :=
      Measure.infinitePi_map_eval (fun j : Fin K ↦ Measure.infinitePi (fun _ : ℕ ↦ ν j)) i
    have hsubG_pos : ∀ s < m,
        HasSubgaussianMGF (fun ω : Fin K → ℕ → ℝ ↦ ω i s - (W *ᵥ μ) i) 1 P := by
      intro s _
      have hmap_s : P.map (fun ω : Fin K → ℕ → ℝ ↦ ω i s) = ν i := by
        have hcomp : (fun ω : Fin K → ℕ → ℝ ↦ ω i s) =
            (fun u : ℕ → ℝ ↦ u s) ∘ (fun ω : Fin K → ℕ → ℝ ↦ ω i) := rfl
        rw [hcomp, ← Measure.map_map (measurable_pi_apply s) (measurable_pi_apply i), hmap_eval]
        exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν i) s
      have hmeas : AEMeasurable (fun ω : Fin K → ℕ → ℝ ↦ ω i s) P :=
        ((measurable_pi_apply s).comp (measurable_pi_apply i)).aemeasurable
      exact HasSubgaussianMGF.of_map hmeas (hmap_s.symm ▸ hsubG i)
    have hsubG_neg : ∀ s < m,
        HasSubgaussianMGF (fun ω : Fin K → ℕ → ℝ ↦ -(ω i s - (W *ᵥ μ) i)) 1 P :=
      fun s hs ↦ (hsubG_pos s hs).neg
    have hind_pos : iIndepFun (fun (s : ℕ) (ω : Fin K → ℕ → ℝ) ↦ ω i s - (W *ᵥ μ) i) P :=
      h_uncurry_pos.precomp (fun s₁ s₂ h ↦ (Prod.mk.inj h).2)
    have hind_neg : iIndepFun (fun (s : ℕ) (ω : Fin K → ℕ → ℝ) ↦ -(ω i s - (W *ᵥ μ) i)) P :=
      h_uncurry_neg.precomp (fun s₁ s₂ h ↦ (Prod.mk.inj h).2)
    have htail_pos := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind_pos hsubG_pos
      (ε := (m : ℝ) * ε) (by positivity)
    have htail_neg := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind_neg hsubG_neg
      (ε := (m : ℝ) * ε) (by positivity)
    have hsub : B i ⊆ {ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, (ω i s - (W *ᵥ μ) i)} ∪
        {ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, -(ω i s - (W *ᵥ μ) i)} := by
      intro ω hω
      simp only [B, Set.mem_ofPred_eq, μtilde_hat] at hω
      have hdiv_eq : (∑ s ∈ Finset.range m, ω i s) / (m : ℝ) - (W *ᵥ μ) i =
          (∑ s ∈ Finset.range m, (ω i s - (W *ᵥ μ) i)) / (m : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          sub_div, mul_div_cancel_left₀ _ hm_real_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hm_real_pos, le_div_iff₀ hm_real_pos, mul_comm] at hω
      rcases le_abs.mp hω with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ?_
        simpa [Finset.sum_neg_distrib] using h2
    have hexp_le : Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0))) ≤
        δ / (2 * (K : ℝ)) := by
      have harg : Real.log (2 * (K : ℝ) / δ) ≤
          ((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0)) := by
        have hident : ((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0)) =
            (m : ℝ) * ((Δ ^ 2 / 8) * smallestSingularValue W ^ 2 / (K : ℝ)) := by
          dsimp only [ε]
          simp only [NNReal.coe_one, mul_one]
          have hsqrt : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
          field_simp [hm_real_pos.ne', hK_pos.ne']
          rw [hsqrt]
          ring
        rw [hident]
        have hscale : 0 < (Δ ^ 2 / 8) * smallestSingularValue W ^ 2 / (K : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hm hscale.le
        have hcancel : (8 * (K : ℝ) * (smallestSingularValue W)⁻¹ ^ 2 * Δ⁻¹ ^ 2 *
            Real.log (2 * (K : ℝ) / δ)) *
            ((Δ ^ 2 / 8) * smallestSingularValue W ^ 2 / (K : ℝ)) =
            Real.log (2 * (K : ℝ) / δ) := by
          field_simp [hK_pos.ne', hσ_pos.ne', hΔ.ne']
        linarith
      calc
        Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0)))
            = Real.exp (-(((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0)))) := by ring_nf
        _ ≤ Real.exp (-Real.log (2 * (K : ℝ) / δ)) := Real.exp_le_exp.mpr (neg_le_neg harg)
        _ = (Real.exp (Real.log (2 * (K : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = (2 * (K : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = δ / (2 * (K : ℝ)) := inv_div _ _
    calc
      P.real (B i) ≤ P.real ({ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, (ω i s - (W *ᵥ μ) i)} ∪
          {ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, -(ω i s - (W *ᵥ μ) i)}) :=
        measureReal_mono hsub
      _ ≤ P.real {ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, (ω i s - (W *ᵥ μ) i)} +
          P.real {ω | (m : ℝ) * ε ≤ ∑ s ∈ Finset.range m, -(ω i s - (W *ᵥ μ) i)} :=
        measureReal_union_le _ _
      _ ≤ Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0))) +
          Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * (m : ℝ) * (1 : ℝ≥0))) :=
        add_le_add htail_pos htail_neg
      _ ≤ δ / (2 * (K : ℝ)) + δ / (2 * (K : ℝ)) := add_le_add hexp_le hexp_le
      _ = δ / (K : ℝ) := by ring
  have hunion : P.real (⋃ i : Fin K, B i) ≤ δ := by
    calc
      P.real (⋃ i : Fin K, B i) ≤ ∑ i : Fin K, P.real (B i) :=
        measureReal_iUnion_fintype_le B
      _ ≤ ∑ _i : Fin K, δ / (K : ℝ) := Finset.sum_le_sum fun i _ ↦ hB_prob i
      _ = δ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hK_pos.ne']
  have hcompl_sub : (⋃ i : Fin K, B i)ᶜ ⊆
      {ω : Fin K → ℕ → ℝ |
        ‖WithLp.toLp 2 ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ μtilde_hat ω - μ)‖ < Δ / 2} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, B, Set.mem_ofPred_eq, not_exists, not_le] at hω
    have hl2 : ‖WithLp.toLp 2 (μtilde_hat ω - W *ᵥ μ)‖ < Real.sqrt (K : ℝ) * ε :=
      norm_toLp_lt_sqrt_mul_of_forall_abs_lt hK hε_pos hω
    have hcalc : (smallestSingularValue W)⁻¹ * (Real.sqrt (K : ℝ) * ε) = Δ / 2 := by
      dsimp only [ε]
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hK_pos).ne']
    exact (unmixing_l2_error_le hK hW μ (μtilde_hat ω)).trans_lt
      ((mul_lt_mul_of_pos_left hl2 (inv_pos.mpr hσ_pos)).trans_eq hcalc)
  have hmeas_union : MeasurableSet (⋃ i : Fin K, B i) := MeasurableSet.iUnion hB_meas
  have hcompl_prob : 1 - δ ≤ P.real (⋃ i : Fin K, B i)ᶜ := by
    rw [probReal_compl_eq_one_sub hmeas_union]
    linarith
  exact hcompl_prob.trans (measureReal_mono hcompl_sub)

/-- High-probability best-arm identification via single-shot unmixing: if arm `aStar` has gap at
least `Δ` over every other arm, then with `m ≥ 8 K σ_min(W)⁻² Δ⁻² log(2K / δ)` samples per
command (`K * m` total pulls), the unmixed empirical mean strictly ranks `aStar` above all
suboptimal arms with probability at least `1 - δ`. -/
theorem unmixing_bai_identifies_best_arm_with_high_prob {K : ℕ} (hK : 0 < K)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsUnit W) (μ : Fin K → ℝ)
    (ν : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hsubG : ∀ i : Fin K, HasSubgaussianMGF (fun x : ℝ ↦ x - (W *ᵥ μ) i) 1 (ν i))
    {δ Δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hΔ : 0 < Δ)
    {aStar : Fin K} (hgap : ∀ a : Fin K, a ≠ aStar → Δ ≤ μ aStar - μ a)
    (m : ℕ)
    (hm : 8 * (K : ℝ) * (smallestSingularValue W)⁻¹ ^ 2 * Δ⁻¹ ^ 2 *
      Real.log (2 * (K : ℝ) / δ) ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.infinitePi
      (fun i : Fin K ↦ Measure.infinitePi (fun _ : ℕ ↦ ν i))).real
      {ω : Fin K → ℕ → ℝ |
        ∀ a : Fin K, a ≠ aStar →
          ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ
            (fun i ↦ (∑ s ∈ Finset.range m, ω i s) / (m : ℝ))) a <
          ((hW.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ
            (fun i ↦ (∑ s ∈ Finset.range m, ω i s) / (m : ℝ))) aStar} := by
  refine (unmixing_bai_correct_with_high_prob hK hW μ ν hsubG hδ₀ hδ₁ hΔ m hm).trans ?_
  refine measureReal_mono fun ω hω a ha ↦ ?_
  exact lt_of_norm_toLp_sub_lt_of_gap_le hω (hgap a ha)

end UnmixingAndSampleComplexity

/-! ### 3. One-Sided Typewriter Matrices and $C_5, C_6$ Conditioning Examples -/

section TypewriterConditioning

/-- The `K × K` cyclic shift permutation matrix `S` with `(S *ᵥ x) i = x (i + 1)`. -/
def cyclicShiftMatrix (K : ℕ) [NeZero K] : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Definitional unfolding of `cyclicShiftMatrix`. -/
lemma cyclicShiftMatrix_def (K : ℕ) [NeZero K] :
    cyclicShiftMatrix K = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `cyclicShiftMatrix`. -/
@[simp, grind =]
theorem cyclicShiftMatrix_apply (K : ℕ) [NeZero K] (i j : Fin K) :
    cyclicShiftMatrix K i j = if j = i + 1 then 1 else 0 := rfl

/-- Action of `cyclicShiftMatrix K` on a vector `x : Fin K → ℝ`. -/
@[simp]
theorem cyclicShiftMatrix_mulVec (K : ℕ) [NeZero K] (x : Fin K → ℝ) (i : Fin K) :
    (cyclicShiftMatrix K *ᵥ x) i = x (i + 1) := by
  simp [Matrix.mulVec, dotProduct, cyclicShiftMatrix_apply]

open Fin.NatCast in
/-- Entrywise formula for powers of `cyclicShiftMatrix K`. -/
theorem cyclicShiftMatrix_pow_apply (K : ℕ) [NeZero K] (r : ℕ) (i j : Fin K) :
    (cyclicShiftMatrix K ^ r) i j = if j = i + (r : Fin K) then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.natCast_zero, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : ¬ j = i := Ne.symm hij
      simp [hij, hij']
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, cyclicShiftMatrix_apply]
    rw [Finset.sum_eq_single (i + (r : Fin K))]
    · simp [Nat.cast_add, add_assoc]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h

open Fin.NatCast in
/-- Raising `cyclicShiftMatrix K` to the `K`-th power yields the identity matrix. -/
@[simp]
theorem cyclicShiftMatrix_pow_card (K : ℕ) [NeZero K] :
    cyclicShiftMatrix K ^ K = 1 := by
  ext i j
  rw [cyclicShiftMatrix_pow_apply, Fin.natCast_self, add_zero, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : ¬ j = i := Ne.symm hij
    simp [hij, hij']

/-- Transition matrix $W = (1 - \varepsilon) I + \varepsilon S$ of the one-sided typewriter
channel over `Fin K`, defined so that it coincides with `channelMatrix (typewriterChannel K ε ...)`
for every `K ≥ 1` (including `K = 1`). -/
def typewriterMatrix (K : ℕ) [NeZero K] (ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ (if j = i then 1 - ε else 0) + (if j = i + 1 then ε else 0)

/-- Definitional unfolding of `typewriterMatrix`. -/
lemma typewriterMatrix_def (K : ℕ) [NeZero K] (ε : ℝ) :
    typewriterMatrix K ε =
      Matrix.of fun i j ↦ (if j = i then 1 - ε else 0) + (if j = i + 1 then ε else 0) := rfl

/-- Entrywise evaluation of `typewriterMatrix`. -/
@[simp, grind =]
theorem typewriterMatrix_apply (K : ℕ) [NeZero K] (ε : ℝ) (i j : Fin K) :
    typewriterMatrix K ε i j = (if j = i then 1 - ε else 0) + (if j = i + 1 then ε else 0) := rfl

/-- Decomposition $W = (1 - \varepsilon) I + \varepsilon S$ of the typewriter matrix. -/
theorem typewriterMatrix_eq_smul_one_add_smul_shift (K : ℕ) [NeZero K] (ε : ℝ) :
    typewriterMatrix K ε =
      (1 - ε) • (1 : Matrix (Fin K) (Fin K) ℝ) + ε • cyclicShiftMatrix K := by
  ext i j
  simp only [typewriterMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    cyclicShiftMatrix_apply, smul_eq_mul]
  by_cases h1 : j = i
  · subst h1
    simp only [↓reduceIte, mul_one]
    by_cases h2 : j = j + 1
    · rw [ite_eq_left h2, ite_eq_left h2]; ring
    · rw [ite_eq_right h2, ite_eq_right h2]; ring
  · have h1' : ¬ i = j := Ne.symm h1
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : j = i + 1
    · rw [ite_eq_left h2, ite_eq_left h2]; ring
    · rw [ite_eq_right h2, ite_eq_right h2]; ring

/-- Action of `typewriterMatrix K ε` on a vector `x : Fin K → ℝ`. -/
@[simp]
theorem typewriterMatrix_mulVec (K : ℕ) [NeZero K] (ε : ℝ) (x : Fin K → ℝ) (i : Fin K) :
    (typewriterMatrix K ε *ᵥ x) i = (1 - ε) * x i + ε * x (i + 1) := by
  rw [typewriterMatrix_eq_smul_one_add_smul_shift, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

/-- For every `K ≥ 1` (`[NeZero K]`) and `ε ∈ [0, 1]`, `channelMatrix (typewriterChannel K ε ...)`
equals `typewriterMatrix K ε`. -/
theorem channelMatrix_typewriterChannel (K : ℕ) [NeZero K] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    channelMatrix (typewriterChannel K ε hε₀ hε₁) = typewriterMatrix K ε := by
  rcases K with _ | _ | m
  · exact absurd rfl (NeZero.ne 0)
  · ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    have hw : typewriterChannel 1 ε hε₀ hε₁ 0 0 = 1 := by
      change PMF.pure (0 : Fin 1) 0 = 1
      simp
    rw [channelMatrix_apply, hw, ENNReal.toReal_one, typewriterMatrix_apply]
    simp
  · ext i j
    rw [channelMatrix_apply, typewriterChannel_apply_succ_succ, typewriterMatrix_apply,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁), ENNReal.toReal_ofReal hε₀]
    by_cases h1 : j = i <;> by_cases h2 : j = i + 1 <;>
      simp [PMF.pure_apply, h1, h2]

/-- For every `ε ∈ [0, 1]`, `typewriterMatrix K ε` is row-stochastic. -/
theorem isRowStochastic_typewriterMatrix (K : ℕ) [NeZero K] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsRowStochastic (typewriterMatrix K ε) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [typewriterMatrix_apply]
    have h1 : 0 ≤ if j = i then 1 - ε else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ if j = i + 1 then ε else 0 := by split_ifs <;> linarith
    exact add_nonneg h1 h2
  · simp [typewriterMatrix_apply, Finset.sum_add_distrib]

/-- General `ℓ²` lower bound for the typewriter matrix: for all `ε ∈ [0, 1]` and `x : Fin K → ℝ`,
$|1 - 2\varepsilon| \|x\|_2 \le \|W x\|_2$. -/
theorem norm_typewriterMatrix_mulVec_ge (K : ℕ) [NeZero K] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (x : Fin K → ℝ) :
    |1 - 2 * ε| * ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 (typewriterMatrix K ε *ᵥ x)‖ := by
  let y : Fin K → ℝ := fun i ↦ x (i + 1)
  have hy_norm : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin K)) (fun i ↦ x i ^ 2)
  have hvec : WithLp.toLp 2 (typewriterMatrix K ε *ᵥ x) =
      (1 - ε) • WithLp.toLp 2 x + ε • WithLp.toLp 2 y := by
    ext i
    simp [y]
  have hrev := abs_norm_sub_norm_le ((1 - ε) • WithLp.toLp 2 x) (-(ε • WithLp.toLp 2 y))
  have hsub_eq : (1 - ε) • WithLp.toLp 2 x - (-(ε • WithLp.toLp 2 y)) =
      WithLp.toLp 2 (typewriterMatrix K ε *ᵥ x) := by
    rw [sub_neg_eq_add, ← hvec]
  have hnorm_u : ‖(1 - ε) • WithLp.toLp 2 x‖ = (1 - ε) * ‖WithLp.toLp 2 x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hε₁)]
  have hnorm_v : ‖-(ε • WithLp.toLp 2 y)‖ = ε * ‖WithLp.toLp 2 x‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε₀, hy_norm]
  have habs_diff : |‖(1 - ε) • WithLp.toLp 2 x‖ - ‖-(ε • WithLp.toLp 2 y)‖| =
      |1 - 2 * ε| * ‖WithLp.toLp 2 x‖ := by
    rw [hnorm_u, hnorm_v, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    ring_nf
  rw [hsub_eq, habs_diff] at hrev
  exact hrev

private lemma isUnit_of_mulVec_eq_zero {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hinj : ∀ x : Fin K → ℝ, A *ᵥ x = 0 → x = 0) :
    IsUnit A := by
  have hlin_inj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    exact hinj x hx
  have hlin_bij : Function.Bijective (Matrix.toLin' A) :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' A) hlin_bij
  have hcomp : e.symm.toLinearMap.comp (Matrix.toLin' A) = LinearMap.id :=
    LinearMap.ext fun x ↦ e.symm_apply_apply x
  have hmat : LinearMap.toMatrix' e.symm.toLinearMap * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  exact A.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_left_inverse hmat)

/-- General lower bound $\sigma_{\min}(W) \ge |1 - 2\varepsilon|$ on the smallest singular value
of `typewriterMatrix K ε` for all `K ≥ 1` and `ε ∈ [0, 1]`. -/
theorem smallestSingularValue_typewriterMatrix_ge (K : ℕ) [NeZero K] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    |1 - 2 * ε| ≤ smallestSingularValue (typewriterMatrix K ε) := by
  by_cases hhalf : ε = 1 / 2
  · subst hhalf
    norm_num [smallestSingularValue_nonneg]
  · have habs_pos : 0 < |1 - 2 * ε| := abs_pos.mpr (by intro h; apply hhalf; linarith)
    have hUnit : IsUnit (typewriterMatrix K ε) := by
      refine isUnit_of_mulVec_eq_zero fun x hx ↦ ?_
      have hge := norm_typewriterMatrix_mulVec_ge K hε₀ hε₁ x
      rw [hx, Pi.zero_def] at hge
      have h0 : ‖WithLp.toLp 2 (fun _ : Fin K ↦ (0 : ℝ))‖ = 0 := by
        change ‖(0 : EuclideanSpace ℝ (Fin K))‖ = 0
        exact norm_zero
      rw [h0] at hge
      have hnorm0 : ‖WithLp.toLp 2 x‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hge habs_pos) (norm_nonneg _)
      have hlp0 : WithLp.toLp 2 x = 0 := norm_eq_zero.mp hnorm0
      ext i
      exact congrFun (congrArg WithLp.ofLp hlp0) i
    have hK : 0 < K := NeZero.pos K
    have hσ_pos : 0 < smallestSingularValue (typewriterMatrix K ε) :=
      smallestSingularValue_pos_of_isUnit hK hUnit
    have hop_le :
        ‖Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ)
          ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1)‖ ≤ |1 - 2 * ε|⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr habs_pos.le) fun z ↦ ?_
      let y : Fin K → ℝ := (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 *ᵥ WithLp.ofLp z
      have hmul : typewriterMatrix K ε *ᵥ y = WithLp.ofLp z := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec]
        have h1 : typewriterMatrix K ε * (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 = 1 := by
          calc
            typewriterMatrix K ε * (hUnit.unit⁻¹ : GL (Fin K) ℝ).1
                = (hUnit.unit : GL (Fin K) ℝ).1 * (hUnit.unit⁻¹ : GL (Fin K) ℝ).1 := by
                  rw [IsUnit.unit_spec]
            _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [h1, Matrix.one_mulVec]
      have hge := norm_typewriterMatrix_mulVec_ge K hε₀ hε₁ y
      have hzy : WithLp.toLp 2 (typewriterMatrix K ε *ᵥ y) = z := by
        rw [hmul]
      have hclm :
          Matrix.toEuclideanCLM (n := Fin K) (𝕜 := ℝ)
            ((hUnit.unit⁻¹ : GL (Fin K) ℝ).1) z = WithLp.toLp 2 y := rfl
      rw [hzy, ← hclm] at hge
      exact (le_inv_mul_iff₀ habs_pos).mpr hge
    rw [← smallestSingularValue_inv_eq_l2OpNorm_inv hK hUnit] at hop_le
    exact (inv_le_inv₀ hσ_pos habs_pos).mp hop_le

private lemma typewriterMatrix_two_mul_alt_eigenvector {m : ℕ} [NeZero (2 * m)] (ε : ℝ) :
    typewriterMatrix (2 * m) ε *ᵥ (fun i : Fin (2 * m) ↦ (-1 : ℝ) ^ i.val) =
      (1 - 2 * ε) • (fun i : Fin (2 * m) ↦ (-1 : ℝ) ^ i.val) := by
  have hK : 0 < 2 * m := NeZero.pos (2 * m)
  ext i
  rw [typewriterMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsucc : (-1 : ℝ) ^ (i + 1).val = -((-1 : ℝ) ^ i.val) := by
    have h1_val : (1 : Fin (2 * m)).val = 1 % (2 * m) := Fin.val_one' (2 * m)
    by_cases hm1 : 2 * m = 1
    · omega
    · have h1 : (1 : Fin (2 * m)).val = 1 := by
        rw [h1_val, Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1]
      by_cases hwrap : i.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hwrap, pow_succ]
        ring
      · have heq : i.val + 1 = 2 * m := by omega
        rw [heq, Nat.mod_self, pow_zero]
        have hi_odd : Odd i.val := ⟨m - 1, by omega⟩
        rw [hi_odd.neg_one_pow]
        ring
  rw [hsucc]
  ring

/-- For even `K = 2 * m` (`1 ≤ m`) and `ε ∈ [0, 1]`, the smallest singular value of
`typewriterMatrix (2 * m) ε` is exactly $|1 - 2\varepsilon|$. -/
theorem smallestSingularValue_typewriterMatrix_two_mul {m : ℕ} (hm : 1 ≤ m)
    [NeZero (2 * m)] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    smallestSingularValue (typewriterMatrix (2 * m) ε) = |1 - 2 * ε| := by
  have hK : 0 < 2 * m := by omega
  let v : Fin (2 * m) → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  have hv_eig : typewriterMatrix (2 * m) ε *ᵥ v = (1 - 2 * ε) • v :=
    typewriterMatrix_two_mul_alt_eigenvector ε
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv0 : v ⟨0, hK⟩ = 0 := congrFun h0 ⟨0, hK⟩
    simp [v] at hv0
  refine le_antisymm ?_ (smallestSingularValue_typewriterMatrix_ge (2 * m) hε₀ hε₁)
  by_cases hhalf : ε = 1 / 2
  · subst hhalf
    have hnotUnit : ¬ IsUnit (typewriterMatrix (2 * m) (1 / 2)) := by
      intro hUnit
      have hv0 : typewriterMatrix (2 * m) (1 / 2) *ᵥ v = 0 := by
        simpa using hv_eig
      have hcontra : v = 0 := by
        calc
          v = ((hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *
                (hUnit.unit : GL (Fin (2 * m)) ℝ).1) *ᵥ v := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
          _ = (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ (typewriterMatrix (2 * m) (1 / 2) *ᵥ v) := by
              rw [IsUnit.unit_spec, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact hv_ne hcontra
    rw [smallestSingularValue_eq_zero_of_not_isUnit hK hnotUnit]
    norm_num
  · have habs_pos : 0 < |1 - 2 * ε| := abs_pos.mpr (by intro h; apply hhalf; linarith)
    have hne0 : 1 - 2 * ε ≠ 0 := abs_pos.mp habs_pos
    have hUnit : IsUnit (typewriterMatrix (2 * m) ε) := by
      refine isUnit_of_mulVec_eq_zero fun x hx ↦ ?_
      have hge := norm_typewriterMatrix_mulVec_ge (2 * m) hε₀ hε₁ x
      rw [hx, Pi.zero_def] at hge
      have h0 : ‖WithLp.toLp 2 (fun _ : Fin (2 * m) ↦ (0 : ℝ))‖ = 0 := by
        change ‖(0 : EuclideanSpace ℝ (Fin (2 * m)))‖ = 0
        exact norm_zero
      rw [h0] at hge
      have hnorm0 : ‖WithLp.toLp 2 x‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hge habs_pos) (norm_nonneg _)
      have hlp0 : WithLp.toLp 2 x = 0 := norm_eq_zero.mp hnorm0
      ext i
      exact congrFun (congrArg WithLp.ofLp hlp0) i
    have hσ_pos : 0 < smallestSingularValue (typewriterMatrix (2 * m) ε) :=
      smallestSingularValue_pos_of_isUnit hK hUnit
    have hinv_eig : (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ v = (1 - 2 * ε)⁻¹ • v := by
      have h1 : (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ (typewriterMatrix (2 * m) ε *ᵥ v) =
          (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ ((1 - 2 * ε) • v) :=
        congrArg _ hv_eig
      have hinv_mul :
          (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 * typewriterMatrix (2 * m) ε = 1 := by
        calc
          (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 * typewriterMatrix (2 * m) ε
              = (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *
                  (hUnit.unit : GL (Fin (2 * m)) ℝ).1 := by
                rw [IsUnit.unit_spec]
          _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      calc
        (hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ v
            = (1 - 2 * ε)⁻¹ • ((1 - 2 * ε) • ((hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ v)) := by
              rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
        _ = (1 - 2 * ε)⁻¹ • v := by rw [← h1]
    have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hv_ne
      ext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hnorm_le : |1 - 2 * ε|⁻¹ * ‖WithLp.toLp 2 v‖ ≤
        (smallestSingularValue (typewriterMatrix (2 * m) ε))⁻¹ * ‖WithLp.toLp 2 v‖ := by
      calc
        |1 - 2 * ε|⁻¹ * ‖WithLp.toLp 2 v‖
            = ‖(1 - 2 * ε)⁻¹ • WithLp.toLp 2 v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv]
        _ = ‖WithLp.toLp 2 ((1 - 2 * ε)⁻¹ • v)‖ := rfl
        _ = ‖WithLp.toLp 2 ((hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1 *ᵥ v)‖ := by
              rw [hinv_eig]
        _ = ‖Matrix.toEuclideanCLM (n := Fin (2 * m)) (𝕜 := ℝ)
              ((hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1) (WithLp.toLp 2 v)‖ := by
              rw [Matrix.toEuclideanCLM_toLp]
        _ ≤ ‖Matrix.toEuclideanCLM (n := Fin (2 * m)) (𝕜 := ℝ)
              ((hUnit.unit⁻¹ : GL (Fin (2 * m)) ℝ).1)‖ * ‖WithLp.toLp 2 v‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = (smallestSingularValue (typewriterMatrix (2 * m) ε))⁻¹ * ‖WithLp.toLp 2 v‖ := by
              rw [smallestSingularValue_inv_eq_l2OpNorm_inv hK hUnit]
    have hinv_le : |1 - 2 * ε|⁻¹ ≤ (smallestSingularValue (typewriterMatrix (2 * m) ε))⁻¹ :=
      le_of_mul_le_mul_right hnorm_le hv_norm_pos
    exact (inv_le_inv₀ habs_pos hσ_pos).mp hinv_le

/-- For any even `K = 2 * m` (`1 ≤ m`), the typewriter matrix at `ε = 1 / 2` is singular. -/
theorem not_isUnit_typewriterMatrix_two_mul_half {m : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] :
    ¬ IsUnit (typewriterMatrix (2 * m) (1 / 2)) := by
  intro hUnit
  have hK : 0 < 2 * m := by omega
  have hpos := smallestSingularValue_pos_of_isUnit hK hUnit
  rw [smallestSingularValue_typewriterMatrix_two_mul hm (by norm_num) (by norm_num)] at hpos
  norm_num at hpos

/-- For any even `K = 2 * m` (`1 ≤ m`) and `ε ∈ [0, 1]`, `typewriterMatrix (2 * m) ε` is
invertible if and only if `ε ≠ 1 / 2`. -/
theorem isUnit_typewriterMatrix_two_mul_iff {m : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsUnit (typewriterMatrix (2 * m) ε) ↔ ε ≠ 1 / 2 := by
  constructor
  · rintro hUnit rfl
    exact not_isUnit_typewriterMatrix_two_mul_half hm hUnit
  · intro hne
    by_contra hnot
    have h0 := smallestSingularValue_eq_zero_of_not_isUnit (by omega : 0 < 2 * m) hnot
    rw [smallestSingularValue_typewriterMatrix_two_mul hm hε₀ hε₁, abs_eq_zero] at h0
    apply hne
    linarith

/-- On $C_6$ (`K = 6`), the smallest singular value of `typewriterMatrix 6 ε` is
$|1 - 2\varepsilon|$ for all `ε ∈ [0, 1]`. -/
theorem smallestSingularValue_typewriterMatrix_six {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    smallestSingularValue (typewriterMatrix 6 ε) = |1 - 2 * ε| :=
  smallestSingularValue_typewriterMatrix_two_mul (m := 3) (by omega) hε₀ hε₁

/-- On $C_6$ (`K = 6`), `typewriterMatrix 6 (1 / 2)` is singular (`¬ IsUnit`). -/
theorem not_isUnit_typewriterMatrix_six_half :
    ¬ IsUnit (typewriterMatrix 6 (1 / 2)) :=
  not_isUnit_typewriterMatrix_two_mul_half (m := 3) (by omega)

/-- On $C_6$ (`K = 6`), `smallestSingularValue (typewriterMatrix 6 (1 / 2)) = 0`. -/
theorem smallestSingularValue_typewriterMatrix_six_half :
    smallestSingularValue (typewriterMatrix 6 (1 / 2)) = 0 := by
  rw [smallestSingularValue_typewriterMatrix_six (by norm_num) (by norm_num)]
  norm_num

/-- On $C_6$ (`K = 6`), `typewriterMatrix 6 ε` is invertible for `ε ∈ [0, 1]` iff `ε ≠ 1 / 2`. -/
theorem isUnit_typewriterMatrix_six_iff {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsUnit (typewriterMatrix 6 ε) ↔ ε ≠ 1 / 2 :=
  isUnit_typewriterMatrix_two_mul_iff (m := 3) (by omega) hε₀ hε₁

/-- Explicit telescoping polynomial identity in the cyclic shift `S = cyclicShiftMatrix (2 * m + 1)`
for odd `K = 2 * m + 1`:
$\bigl(\sum_{j=0}^{2m} (1-\varepsilon)^{2m-j}(-\varepsilon)^j S^j\bigr) W
  = \bigl((1-\varepsilon)^{2m+1} + \varepsilon^{2m+1}\bigr) I$. -/
theorem typewriterMatrix_odd_telescoping (m : ℕ) (ε : ℝ) :
    (∑ j ∈ Finset.range (2 * m + 1),
      ((1 - ε) ^ (2 * m - j) * (-ε) ^ j) • cyclicShiftMatrix (2 * m + 1) ^ j) *
      typewriterMatrix (2 * m + 1) ε =
      ((1 - ε) ^ (2 * m + 1) + ε ^ (2 * m + 1)) •
        (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) := by
  let S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := cyclicShiftMatrix (2 * m + 1)
  have hS_pow : S ^ (2 * m + 1) = 1 := cyclicShiftMatrix_pow_card (2 * m + 1)
  rw [typewriterMatrix_eq_smul_one_add_smul_shift, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range (2 * m + 1),
      (((1 - ε) ^ (2 * m - j) * (-ε) ^ j) • S ^ j) *
        ((1 - ε) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) + ε • S) =
      ((1 - ε) ^ (2 * m + 1 - j) * (-ε) ^ j) • S ^ j -
        ((1 - ε) ^ (2 * m + 1 - (j + 1)) * (-ε) ^ (j + 1)) • S ^ (j + 1) := by
    intro j hj
    have hj_le : j ≤ 2 * m := by
      rw [Finset.mem_range] at hj
      omega
    rw [mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← pow_succ, smul_smul]
    have hcoeff1 : ((1 - ε) ^ (2 * m - j) * (-ε) ^ j) * (1 - ε) =
        (1 - ε) ^ (2 * m + 1 - j) * (-ε) ^ j := by
      have hexp : 2 * m + 1 - j = (2 * m - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hcoeff2 : ((1 - ε) ^ (2 * m - j) * (-ε) ^ j) * ε =
        -((1 - ε) ^ (2 * m + 1 - (j + 1)) * (-ε) ^ (j + 1)) := by
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [hcoeff1, hcoeff2, neg_smul, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun j ↦ ((1 - ε) ^ (2 * m + 1 - j) * (-ε) ^ j) • S ^ j) (2 * m + 1)]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul, hS_pow]
  have hodd : (-ε) ^ (2 * m + 1) = -(ε ^ (2 * m + 1)) := by
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  rw [hodd, neg_smul, sub_neg_eq_add, ← add_smul]

/-- For every odd `K = 2 * m + 1` and `ε ∈ [0, 1]`, `typewriterMatrix (2 * m + 1) ε` is
invertible. -/
theorem isUnit_typewriterMatrix_odd (m : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (typewriterMatrix (2 * m + 1) ε) := by
  rcases hε with ⟨hε₀, hε₁⟩
  let c : ℝ := (1 - ε) ^ (2 * m + 1) + ε ^ (2 * m + 1)
  have hc_pos : 0 < c := by
    dsimp only [c]
    by_cases hhalf : ε ≤ 1 / 2
    · have h1 : 0 < (1 - ε) ^ (2 * m + 1) := pow_pos (by linarith) _
      have h2 : 0 ≤ ε ^ (2 * m + 1) := pow_nonneg hε₀ _
      linarith
    · have h1 : 0 ≤ (1 - ε) ^ (2 * m + 1) := pow_nonneg (sub_nonneg.mpr hε₁) _
      have h2 : 0 < ε ^ (2 * m + 1) := pow_pos (by linarith) _
      linarith
  let P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    ∑ j ∈ Finset.range (2 * m + 1),
      ((1 - ε) ^ (2 * m - j) * (-ε) ^ j) • cyclicShiftMatrix (2 * m + 1) ^ j
  have hleft : (c⁻¹ • P) * typewriterMatrix (2 * m + 1) ε = 1 := by
    rw [Algebra.smul_mul_assoc, typewriterMatrix_odd_telescoping m ε, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  exact (typewriterMatrix (2 * m + 1) ε).isUnit_iff_isUnit_det.mpr
    (Matrix.isUnit_det_of_left_inverse hleft)

/-- For every odd `K = 2 * m + 1` and `ε ∈ [0, 1]`, the smallest singular value of
`typewriterMatrix (2 * m + 1) ε` is strictly positive. -/
theorem smallestSingularValue_typewriterMatrix_odd_pos (m : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    0 < smallestSingularValue (typewriterMatrix (2 * m + 1) ε) :=
  smallestSingularValue_pos_of_isUnit (Nat.succ_pos _) (isUnit_typewriterMatrix_odd m hε)

/-- On $C_5$ (`K = 5`), `typewriterMatrix 5 ε` is invertible for every `ε ∈ [0, 1]`. -/
theorem isUnit_typewriterMatrix_five {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (typewriterMatrix 5 ε) :=
  isUnit_typewriterMatrix_odd 2 hε

/-- On $C_5$ (`K = 5`), `smallestSingularValue (typewriterMatrix 5 ε) > 0` for every
`ε ∈ [0, 1]`. -/
theorem smallestSingularValue_typewriterMatrix_five_pos {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    0 < smallestSingularValue (typewriterMatrix 5 ε) :=
  smallestSingularValue_typewriterMatrix_odd_pos 2 hε

end TypewriterConditioning

end Papers.arxiv_2604_02255
