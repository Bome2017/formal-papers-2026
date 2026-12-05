module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kiruluta, "Filtering Beats Fine
   Tuning: A Bayesian Kalman View of In Context Learning in LLMs", arXiv:2601.06100 (v1),
   https://arxiv.org/abs/2601.06100. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06100.ModelAndInformation

import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Minimum Mean-Square Error Identity and Singular Optimization Limits

Formalization of Sections 7.4 and 7.5 of Andrew J. Kiruluta,
*Filtering Beats Fine-Tuning: A Bayesian Kalman View of In-Context Learning in LLMs*
(`arXiv:2601.06100v1`):

1. Section 7.4 Theorem 3 (Mean-square error identity and bound): under a second-order (in
   particular, Gaussian) linear state-space realization, the Kalman estimation error
   $e_k = \hat{x}_{k|k} - x_k$ has zero mean, exact covariance matrix $\mathrm{Cov}(e_k) = P_{k|k}$,
   and exact mean-square error
   $$\mathbb{E}\!\left[\|\hat{x}_{k|k} - x_k\|_2^2\right] = \mathrm{tr}(P_{k|k}).$$
   Combining with a Loewner upper bound $P_{k|k} \preccurlyeq P_{\max}$ yields
   $\mathbb{E}[\|\hat{x}_{k|k} - x_k\|_2^2] \le \mathrm{tr}(P_{\max})$.
2. Section 7.5 Theorem 4 (Gradient descent and Gauss–Newton updates as singular limits):
   - In the small-noise regime $R_t = \epsilon I$ ($\epsilon \to 0^+$) with
     $H_t P_0 H_t^\top \succ 0$, the Kalman gain converges to the $P_0$-preconditioned
     Gauss–Newton / projection gain $P_0 H_t^\top (H_t P_0 H_t^\top)^{-1}$.
   - In the small-gain regime $R_t = \epsilon^{-1} I$ ($\epsilon \to 0^+$), the scaled Kalman
     mean increment $\epsilon^{-1}(\mu_t(\epsilon) - \mu_{t-1})$ converges to the exact
     $P_0$-preconditioned gradient descent step $P_0 H_t^\top (y_t - H_t \mu_{t-1})$.

## Main declarations

- `Papers.arxiv_2601_06100.kalmanEstimationError`,
  `Papers.arxiv_2601_06100.vecMean_kalmanEstimationError`,
  `Papers.arxiv_2601_06100.vecCov_kalmanEstimationError`,
  `Papers.arxiv_2601_06100.mse_filteredState_eq_trace_filteredCov`,
  `Papers.arxiv_2601_06100.mse_filteredState_le_trace_of_le`.
- `Papers.arxiv_2601_06100.tendsto_kalmanFilterGain_smallNoise`,
  `Papers.arxiv_2601_06100.tendsto_kalmanMeanUpdate_smallNoise`,
  `Papers.arxiv_2601_06100.tendsto_inv_smul_kalmanFilterGain_largeNoise`,
  `Papers.arxiv_2601_06100.tendsto_inv_smul_kalmanMeanUpdate_largeNoise`.

## Source correspondence

- Section 7.4 Theorem 3 (Mean-square error bound, eq. (41)): `kalmanEstimationError`,
  `vecMean_kalmanEstimationError`, `vecCov_kalmanEstimationError`,
  `mse_filteredState_eq_trace_filteredCov`, `mse_filteredState_le_trace_of_le`.
- Section 7.5 Theorem 4 (Gradient descent as a singular limit, eq. (42)):
  `tendsto_kalmanFilterGain_smallNoise`, `tendsto_kalmanMeanUpdate_smallNoise`,
  `tendsto_inv_smul_kalmanFilterGain_largeNoise`, `tendsto_inv_smul_kalmanMeanUpdate_largeNoise`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder BigOperators

namespace Papers.arxiv_2601_06100

section MeanSquareError

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]

/-- Kalman estimation error $e_k(\omega) = \hat{x}_{k|k}(\omega) - x_k(\omega)$ driven by the
measurement sequence $z_k = H_k x_{k+1} + v_k$. -/
noncomputable def kalmanEstimationError {nu Ω : Type*} [Fintype nu]
    [DecidableEq nx] [DecidableEq nz]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) : nx → ℝ :=
  filteredState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k -
    stateTrajectory F B u G x₀ w k ω

/-- Definitional unfolding of `kalmanEstimationError`. -/
lemma kalmanEstimationError_def {nu Ω : Type*} [Fintype nu] [DecidableEq nx] [DecidableEq nz]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) :
    kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω =
      filteredState m₀ P₀ F B u G Θ H R (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k -
        stateTrajectory F B u G x₀ w k ω := rfl

lemma kalmanEstimationError_succ {nu Ω : Type*} [Fintype nu]
    [DecidableEq nx] [DecidableEq nz]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ)
    (v : ℕ → Ω → nz → ℝ) (k : ℕ) (ω : Ω) :
    kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) ω =
      (1 - seqKalmanGain P₀ F G Θ H R k * H k) *ᵥ
        (F k *ᵥ kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω - G k *ᵥ w k ω) +
      seqKalmanGain P₀ F G Θ H R k *ᵥ v k ω := by
  set K := seqKalmanGain P₀ F G Θ H R k
  rw [kalmanEstimationError_def, filteredState_succ, seqInnovation_apply, predictedState_apply,
    measurementSeq_apply, stateTrajectory_succ]
  ext i
  simp only [kalmanEstimationError_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    sub_mulVec, Pi.add_apply, Pi.sub_apply, mulVec_mulVec, mulVec_add, mulVec_sub, K]
  ring

private lemma error_moments_and_uncorrelated {nu Ω : Type*} [Fintype nu]
    [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    (∀ i, MemLp (fun ω ↦ kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω i) 2 P) ∧
      vecMean P (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 ∧
      vecCov P (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) =
        filteredCov P₀ F G Θ H R k ∧
      (∀ m, k ≤ m → IsVecUncorrelated P
        (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) (w m)) ∧
      (∀ m, k ≤ m → IsVecUncorrelated P
        (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) (v m)) := by
  rcases hSO with ⟨hx₀, hw, hv, hm₀, hmw, hmv, hP₀, _, _, hx₀w, hx₀v, hwv, hww, hvv⟩
  induction k with
  | zero =>
    have he0 : kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v 0 = fun ω ↦ m₀ - x₀ ω := by
      ext ω i; simp [kalmanEstimationError_def]
    have hMem : ∀ i, MemLp (fun ω ↦ (m₀ - x₀ ω) i) 2 P :=
      fun i ↦ (memLp_const (m₀ i)).sub (hx₀ i)
    refine ⟨fun i ↦ by simpa [he0] using hMem i, ?_, ?_, ?_, ?_⟩
    · rw [he0, vecMean_sub (fun i ↦ integrable_const (m₀ i))
        (fun i ↦ (hx₀ i).integrable one_le_two), vecMean_const, hm₀, sub_self]
    · rw [he0]
      have hSub : (fun ω ↦ m₀ - x₀ ω) = fun ω ↦ (-x₀ ω) + m₀ := by
        ext ω i; simp [sub_eq_add_neg, add_comm]
      rw [hSub, vecCov_add_const (X := fun ω ↦ -x₀ ω)
        (fun i ↦ (hx₀ i).neg.integrable one_le_two) m₀]
      ext i j
      simp only [vecCov_apply, Pi.neg_apply, covariance_fun_neg_left, covariance_fun_neg_right,
        neg_neg]
      rw [← vecCov_apply, hP₀]
      rfl
    · intro m _
      rw [he0]
      exact isVecUncorrelated_sub_left (fun _ ↦ memLp_const _) hx₀ (hw m)
        (isVecUncorrelated_const_left m₀ (w m)) (hx₀w m)
    · intro m _
      rw [he0]
      exact isVecUncorrelated_sub_left (fun _ ↦ memLp_const _) hx₀ (hv m)
        (isVecUncorrelated_const_left m₀ (v m)) (hx₀v m)
  | succ k ih =>
    rcases ih with ⟨hMemk, hMeank, hCovk, hew, hev⟩
    set K := seqKalmanGain P₀ F G Θ H R k
    set A := (1 - K * H k)
    let ePred : Ω → nx → ℝ :=
      fun ω ↦ F k *ᵥ kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω - G k *ᵥ w k ω
    have hMemPred : ∀ i, MemLp (fun ω ↦ ePred ω i) 2 P :=
      fun i ↦ (memLp_mulVec (F k) hMemk i).sub (memLp_mulVec (G k) (hw k) i)
    have hMeanPred : vecMean P ePred = 0 := by
      rw [vecMean_sub (fun i ↦ (memLp_mulVec (F k) hMemk i).integrable one_le_two)
        (fun i ↦ (memLp_mulVec (G k) (hw k) i).integrable one_le_two),
        vecMean_mulVec (F k) (fun i ↦ (hMemk i).integrable one_le_two),
        vecMean_mulVec (G k) (fun i ↦ (hw k i).integrable one_le_two),
        hMeank, hmw k, mulVec_zero, mulVec_zero, sub_self]
    have hPredUncorrW : ∀ m, k + 1 ≤ m → IsVecUncorrelated P ePred (w m) := by
      intro m hm
      exact isVecUncorrelated_sub_left (memLp_mulVec (F k) hMemk) (memLp_mulVec (G k) (hw k))
        (hw m) (isVecUncorrelated_mulVec_left hMemk (hw m) (hew m (Nat.le_of_succ_le hm)) (F k))
        (isVecUncorrelated_mulVec_left (hw k) (hw m) (hww k m (Nat.ne_of_lt hm)) (G k))
    have hPredUncorrV : ∀ m, k ≤ m → IsVecUncorrelated P ePred (v m) := by
      intro m hm
      exact isVecUncorrelated_sub_left (memLp_mulVec (F k) hMemk) (memLp_mulVec (G k) (hw k))
        (hv m) (isVecUncorrelated_mulVec_left hMemk (hv m) (hev m hm) (F k))
        (isVecUncorrelated_mulVec_left (hw k) (hv m) (hwv k m) (G k))
    have hCovPred : vecCov P ePred = predictedCov P₀ F G Θ H R k := by
      have hSubNeg : ePred = fun ω ↦ (F k *ᵥ kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω) +
          (-(G k *ᵥ w k ω)) := by
        ext ω i; simp [ePred, sub_eq_add_neg]
      rw [hSubNeg, vecCov_add_of_isVecUncorrelated
        (X := fun ω ↦ F k *ᵥ kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω)
        (Y := fun ω ↦ -(G k *ᵥ w k ω))
        (memLp_mulVec (F k) hMemk)
        (fun i ↦ (memLp_mulVec (G k) (hw k) i).neg)
        (isVecUncorrelated_neg_right
          (isVecUncorrelated_mulVec_left hMemk (memLp_mulVec (G k) (hw k))
            (isVecUncorrelated_mulVec_right hMemk (hw k) (hew k le_rfl) (G k)) (F k))),
        vecCov_mulVec (F k) hMemk, hCovk]
      have hNegCov : vecCov P (fun ω ↦ -(G k *ᵥ w k ω)) =
          G k * vecCov P (w k) * (G k)ᵀ := by
        have h1 : vecCov P (fun ω ↦ -(G k *ᵥ w k ω)) = vecCov P (fun ω ↦ G k *ᵥ w k ω) := by
          ext i j
          simp only [vecCov_apply, Pi.neg_apply, covariance_fun_neg_left, covariance_fun_neg_right,
            neg_neg]
        rw [h1, vecCov_mulVec (G k) (hw k)]
      rw [hNegCov, ‹∀ k, vecCov P (w k) = Θ k› k, predictedCov_apply, kalmanTimeUpdateCov_def]
    have heSucc : kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v (k + 1) =
        fun ω ↦ A *ᵥ ePred ω + K *ᵥ v k ω := by
      ext ω i; exact congr_fun (kalmanEstimationError_succ m₀ P₀ F B u G Θ H R x₀ w v k ω) i
    have hMemAe : ∀ i, MemLp (fun ω ↦ (A *ᵥ ePred ω) i) 2 P := memLp_mulVec A hMemPred
    have hMemKv : ∀ i, MemLp (fun ω ↦ (K *ᵥ v k ω) i) 2 P := memLp_mulVec K (hv k)
    refine ⟨fun i ↦ by rw [heSucc]; exact (hMemAe i).add (hMemKv i), ?_, ?_, ?_, ?_⟩
    · rw [heSucc, vecMean_add (fun i ↦ (hMemAe i).integrable one_le_two)
        (fun i ↦ (hMemKv i).integrable one_le_two),
        vecMean_mulVec A (fun i ↦ (hMemPred i).integrable one_le_two),
        vecMean_mulVec K (fun i ↦ (hv k i).integrable one_le_two),
        hMeanPred, hmv k, mulVec_zero, mulVec_zero, add_zero]
    · rw [heSucc, vecCov_add_of_isVecUncorrelated hMemAe hMemKv
        (isVecUncorrelated_mulVec_left hMemPred hMemKv
          (isVecUncorrelated_mulVec_right hMemPred (hv k) (hPredUncorrV k le_rfl) K) A),
        vecCov_mulVec A hMemPred, hCovPred, vecCov_mulVec K (hv k),
        ‹∀ k, vecCov P (v k) = R k› k, filteredCov_succ,
        kalmanMeasUpdateCov_eq_joseph (H k) (posSemidef_predictedCov F G H hCov k) (hCov.2.2 k)]
      rfl
    · intro m hm
      rw [heSucc]
      exact isVecUncorrelated_add_left hMemAe hMemKv (hw m)
        (isVecUncorrelated_mulVec_left hMemPred (hw m) (hPredUncorrW m hm) A)
        (isVecUncorrelated_mulVec_left (hv k) (hw m) (hwv m k).symm K)
    · intro m hm
      rw [heSucc]
      exact isVecUncorrelated_add_left hMemAe hMemKv (hv m)
        (isVecUncorrelated_mulVec_left hMemPred (hv m)
          (hPredUncorrV m (Nat.le_of_succ_le hm)) A)
        (isVecUncorrelated_mulVec_left (hv k) (hv m) (hvv k m (Nat.ne_of_lt hm)) K)

/-- Exact zero-mean property of the Kalman estimation error under `IsSecondOrderRealization`. -/
theorem vecMean_kalmanEstimationError {nu Ω : Type*} [Fintype nu] [DecidableEq nx] [DecidableEq nz]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecMean P (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) = 0 :=
  (error_moments_and_uncorrelated m₀ F B u G H hCov hSO k).2.1

/-- Exact covariance matrix identity $\mathrm{Cov}(\hat{x}_{k|k} - x_k) = P_{k|k}$ under
`IsSecondOrderRealization`. -/
theorem vecCov_kalmanEstimationError {nu Ω : Type*} [Fintype nu] [DecidableEq nx] [DecidableEq nz]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    vecCov P (kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k) =
      filteredCov P₀ F G Θ H R k :=
  (error_moments_and_uncorrelated m₀ F B u G H hCov hSO k).2.2.1

/-- Exact MMSE trace identity:
$$\mathbb{E}\!\left[\|\hat{x}_{k|k} - x_k\|_2^2\right] = \mathrm{tr}(P_{k|k}).$$ -/
theorem mse_filteredState_eq_trace_filteredCov {nu Ω : Type*} [Fintype nu]
    [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ) :
    ∫ ω, kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω ⬝ᵥ
        kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω ∂P =
      (filteredCov P₀ F G Θ H R k).trace := by
  obtain ⟨hMem, hMean, hCovEq, _, _⟩ := error_moments_and_uncorrelated m₀ F B u G H hCov hSO k
  rw [integral_dotProduct_self_eq_vecMean_add_trace_vecCov hMem, hMean, hCovEq, dotProduct_zero,
    zero_add]

/-- Uniform mean-square error upper bound: whenever $P_{k|k} \preccurlyeq P_{\max}$,
$$\mathbb{E}\!\left[\|\hat{x}_{k|k} - x_k\|_2^2\right] \le \mathrm{tr}(P_{\max}).$$ -/
theorem mse_filteredState_le_trace_of_le {nu Ω : Type*} [Fintype nu]
    [DecidableEq nx] [DecidableEq nz] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hSO : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v) (k : ℕ)
    {P_max : Matrix nx nx ℝ} (hLe : filteredCov P₀ F G Θ H R k ≤ P_max) :
    ∫ ω, kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω ⬝ᵥ
        kalmanEstimationError m₀ P₀ F B u G Θ H R x₀ w v k ω ∂P ≤
      P_max.trace := by
  rw [mse_filteredState_eq_trace_filteredCov m₀ F B u G H hCov hSO k, ← sub_nonneg,
    ← Matrix.trace_sub]
  have hDiff : (P_max - filteredCov P₀ F G Θ H R k).PosSemidef := Matrix.le_iff.mp hLe
  exact Finset.sum_nonneg fun i _ ↦ hDiff.diag_nonneg

end MeanSquareError

section SingularLimits

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert b s, f i x) = fun x ↦ f b x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hb
    rw [hEq, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun X : Matrix n n ℝ ↦ X.det) := by
  simp_rw [Matrix.det_apply]
  refine continuous_sum_finset Finset.univ fun σ _ ↦ Continuous.const_smul ?_ _
  exact continuous_prod_finset Finset.univ fun i _ ↦
    (continuous_apply i).comp (continuous_apply (σ i))

private lemma continuous_matrix_adjugate {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun X : Matrix n n ℝ ↦ X.adjugate) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.adjugate_apply]
  refine continuous_matrix_det.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    have hEq : (fun X : Matrix n n ℝ ↦ X.updateRow r (Pi.single i (1 : ℝ)) r c) =
        fun _ : Matrix n n ℝ ↦ (Pi.single i (1 : ℝ) : n → ℝ) c := by
      funext X
      simp [Matrix.updateRow_apply]
    rw [hEq]
    exact continuous_const
  · have hEq : (fun X : Matrix n n ℝ ↦ X.updateRow j (Pi.single i (1 : ℝ)) r c) =
        fun X : Matrix n n ℝ ↦ X r c := by
      funext X
      simp [Matrix.updateRow_apply, hr]
    rw [hEq]
    exact (continuous_apply c).comp (continuous_apply r)

private lemma continuous_matrix_inv_at_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) :
    ContinuousAt (fun X : Matrix n n ℝ ↦ X⁻¹) M := by
  have hDet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hEq : (fun X : Matrix n n ℝ ↦ X⁻¹) = fun X ↦ X.det⁻¹ • X.adjugate := by
    ext X i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hEq]
  exact ((Continuous.continuousAt continuous_matrix_det).inv₀ hDet).smul
    (Continuous.continuousAt continuous_matrix_adjugate)

private lemma tendsto_const_matrix_mul {m k n : Type*} [Fintype k] {α : Type*}
    {l : Filter α} (A : Matrix m k ℝ) {B : α → Matrix k n ℝ} {B₀ : Matrix k n ℝ}
    (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun a ↦ A * B a) l (𝓝 (A * B₀)) := by
  have hB' : ∀ r j, Tendsto (fun a ↦ B a r j) l (𝓝 (B₀ r j)) := fun r j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB r) j
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_sum_finset Finset.univ fun r _ ↦ (hB' r j).const_mul (A i r)

/-- Small-noise singular limit of the Kalman gain: when $R(\epsilon) = \epsilon I$ with
$\epsilon \to 0$ and $H P_0 H^\top \succ 0$,
$$K(\epsilon) = P_0 H^\top (H P_0 H^\top + \epsilon I)^{-1} \longrightarrow
  P_0 H^\top (H P_0 H^\top)^{-1}.$$ -/
theorem tendsto_kalmanFilterGain_smallNoise (H : Matrix nz nx ℝ) (P₀ : Matrix nx nx ℝ)
    (hHPH : (H * P₀ * Hᵀ).PosDef) :
    Tendsto (fun ε : ℝ ↦ kalmanFilterGain H (ε • (1 : Matrix nz nz ℝ)) P₀) (𝓝 0)
      (𝓝 (P₀ * Hᵀ * (H * P₀ * Hᵀ)⁻¹)) := by
  have hConst1 : Tendsto (fun _ : ℝ ↦ (1 : Matrix nz nz ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  have hConstHPH : Tendsto (fun _ : ℝ ↦ H * P₀ * Hᵀ) (𝓝 0) (𝓝 (H * P₀ * Hᵀ)) :=
    tendsto_const_nhds
  have hS : Tendsto (fun ε : ℝ ↦ H * P₀ * Hᵀ + ε • (1 : Matrix nz nz ℝ)) (𝓝 0)
      (𝓝 (H * P₀ * Hᵀ)) := by
    simpa using hConstHPH.add ((continuous_id.tendsto (0 : ℝ)).smul hConst1)
  have hInv : Tendsto (fun ε : ℝ ↦ (H * P₀ * Hᵀ + ε • (1 : Matrix nz nz ℝ))⁻¹) (𝓝 0)
      (𝓝 (H * P₀ * Hᵀ)⁻¹) :=
    (continuous_matrix_inv_at_isUnit hHPH.isUnit).tendsto.comp hS
  simpa only [kalmanFilterGain_def] using tendsto_const_matrix_mul (P₀ * Hᵀ) hInv

/-- Small-noise singular limit of the Kalman posterior mean update: as $R(\epsilon) = \epsilon I$
with $\epsilon \to 0$ and $H P_0 H^\top \succ 0$,
$$\mu_{t-1} + K(\epsilon)(y_t - H \mu_{t-1}) \longrightarrow
\mu_{t-1} + P_0 H^\top (H P_0 H^\top)^{-1} (y_t - H \mu_{t-1}),$$
the $P_0$-preconditioned Gauss–Newton / projection step. -/
theorem tendsto_kalmanMeanUpdate_smallNoise (H : Matrix nz nx ℝ) (P₀ : Matrix nx nx ℝ)
    (hHPH : (H * P₀ * Hᵀ).PosDef) (μ : nx → ℝ) (y : nz → ℝ) :
    Tendsto (fun ε : ℝ ↦
        μ + kalmanFilterGain H (ε • (1 : Matrix nz nz ℝ)) P₀ *ᵥ (y - H *ᵥ μ)) (𝓝 0)
      (𝓝 (μ + (P₀ * Hᵀ * (H * P₀ * Hᵀ)⁻¹) *ᵥ (y - H *ᵥ μ))) := by
  have hGain := tendsto_kalmanFilterGain_smallNoise H P₀ hHPH
  have hGain' : ∀ i j,
      Tendsto (fun ε : ℝ ↦ kalmanFilterGain H (ε • (1 : Matrix nz nz ℝ)) P₀ i j) (𝓝 0)
        (𝓝 ((P₀ * Hᵀ * (H * P₀ * Hᵀ)⁻¹) i j)) := fun i j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGain i) j
  have hMul : Tendsto (fun ε : ℝ ↦
      kalmanFilterGain H (ε • (1 : Matrix nz nz ℝ)) P₀ *ᵥ (y - H *ᵥ μ)) (𝓝 0)
    (𝓝 ((P₀ * Hᵀ * (H * P₀ * Hᵀ)⁻¹) *ᵥ (y - H *ᵥ μ))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_sum_finset Finset.univ fun j _ ↦ (hGain' i j).mul_const _
  have hConstMu : Tendsto (fun _ : ℝ ↦ μ) (𝓝 0) (𝓝 μ) := tendsto_const_nhds
  exact hConstMu.add hMul

private lemma inv_real_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) {M : Matrix n n ℝ} (hM : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul M c ((Matrix.isUnit_iff_isUnit_det M).mp hM), invOf_eq_inv]

/-- Small-gain / large-noise singular limit of the rescaled Kalman gain: when
$R(\epsilon) = \epsilon^{-1} I$ ($\epsilon \to 0$, $\epsilon \neq 0$),
$$\epsilon^{-1} K(\epsilon) = P_0 H^\top (\epsilon H P_0 H^\top + I)^{-1} \longrightarrow
P_0 H^\top.$$ -/
theorem tendsto_inv_smul_kalmanFilterGain_largeNoise (H : Matrix nz nx ℝ) (P₀ : Matrix nx nx ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • kalmanFilterGain H (ε⁻¹ • (1 : Matrix nz nz ℝ)) P₀) (𝓝[≠] 0)
      (𝓝 (P₀ * Hᵀ)) := by
  have hCont1 : ContinuousAt (fun X : Matrix nz nz ℝ ↦ X⁻¹) (1 : Matrix nz nz ℝ) :=
    continuous_matrix_inv_at_isUnit isUnit_one
  have hOpen : {X : Matrix nz nz ℝ | IsUnit X} ∈ 𝓝 (1 : Matrix nz nz ℝ) := by
    have hDet : (1 : Matrix nz nz ℝ).det ≠ 0 := by simp
    have hPre : {X : Matrix nz nz ℝ | X.det ≠ 0} ∈ 𝓝 (1 : Matrix nz nz ℝ) :=
      (Continuous.continuousAt continuous_matrix_det).preimage_mem_nhds (isOpen_ne.mem_nhds hDet)
    filter_upwards [hPre] with X hX
    exact (Matrix.isUnit_iff_isUnit_det X).mpr (Ne.isUnit hX)
  have hConstHPH : Tendsto (fun _ : ℝ ↦ H * P₀ * Hᵀ) (𝓝 0) (𝓝 (H * P₀ * Hᵀ)) :=
    tendsto_const_nhds
  have hConst1 : Tendsto (fun _ : ℝ ↦ (1 : Matrix nz nz ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
  have hMap : Tendsto (fun ε : ℝ ↦ ε • (H * P₀ * Hᵀ) + 1) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using ((continuous_id.tendsto (0 : ℝ)).smul hConstHPH).add hConst1
  have hEq : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      ε⁻¹ • kalmanFilterGain H (ε⁻¹ • (1 : Matrix nz nz ℝ)) P₀ =
        P₀ * Hᵀ * (ε • (H * P₀ * Hᵀ) + 1)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, hMap hOpen] with ε (hε : ε ≠ 0) hUnit
    have hεInv : ε⁻¹ ≠ 0 := inv_ne_zero hε
    have hFactor : H * P₀ * Hᵀ + ε⁻¹ • (1 : Matrix nz nz ℝ) =
        ε⁻¹ • (ε • (H * P₀ * Hᵀ) + 1) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hε, one_smul, add_comm]
    rw [kalmanFilterGain_def, hFactor, inv_real_smul_of_isUnit hεInv hUnit, inv_inv,
      Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hε, one_smul]
  refine Tendsto.congr' (Filter.EventuallyEq.symm hEq) ?_
  have hLimit : Tendsto (fun ε : ℝ ↦ P₀ * Hᵀ * (ε • (H * P₀ * Hᵀ) + 1)⁻¹) (𝓝[≠] 0)
      (𝓝 (P₀ * Hᵀ * (1 : Matrix nz nz ℝ)⁻¹)) :=
    tendsto_const_matrix_mul (P₀ * Hᵀ) (hCont1.tendsto.comp hMap)
  simpa only [inv_one, Matrix.mul_one] using hLimit

/-- Small-gain / large-noise singular limit of the rescaled Kalman mean increment: as
$R(\epsilon) = \epsilon^{-1} I$ ($\epsilon \to 0$, $\epsilon \neq 0$),
$$\epsilon^{-1}\bigl(\mu_t(\epsilon) - \mu_{t-1}\bigr) \longrightarrow
P_0 H^\top (y_t - H \mu_{t-1}),$$
the exact $P_0$-preconditioned gradient descent step. -/
theorem tendsto_inv_smul_kalmanMeanUpdate_largeNoise (H : Matrix nz nx ℝ) (P₀ : Matrix nx nx ℝ)
    (μ : nx → ℝ) (y : nz → ℝ) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ • (kalmanFilterGain H (ε⁻¹ • (1 : Matrix nz nz ℝ)) P₀ *ᵥ (y - H *ᵥ μ))) (𝓝[≠] 0)
      (𝓝 ((P₀ * Hᵀ) *ᵥ (y - H *ᵥ μ))) := by
  have hGain := tendsto_inv_smul_kalmanFilterGain_largeNoise H P₀
  have hGain' : ∀ i j,
      Tendsto (fun ε : ℝ ↦ (ε⁻¹ • kalmanFilterGain H (ε⁻¹ • (1 : Matrix nz nz ℝ)) P₀) i j)
        (𝓝[≠] 0) (𝓝 ((P₀ * Hᵀ) i j)) := fun i j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGain i) j
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  refine tendsto_sum_finset Finset.univ fun j _ ↦ ?_
  have hTerm := (hGain' i j).mul_const ((y - H *ᵥ μ) j)
  simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hTerm

end SingularLimits

end Papers.arxiv_2601_06100
