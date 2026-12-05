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

public import Papers.arxiv_2601_06100.EstimationAndLimits

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Equivalence to Recursive Least Squares, Persistent Excitation, and Log-Regret Bounds

Formalization of Appendices A.1–A.3 of Andrew J. Kiruluta,
*Filtering Beats Fine-Tuning: A Bayesian Kalman View of In-Context Learning in LLMs*
(`arXiv:2601.06100v1`):

1. **Appendix A.1 (Exact equivalence to batch Recursive Least Squares)**:
   - Under static latent state ($A = I$, $Q = 0$), prior $\mathcal{N}(\hat{\alpha}_0, P_0)$
     ($P_0 \succ 0$), and linear observations $y_i = \phi_i^\top \alpha + v_i$ ($v_i \sim
     \mathcal{N}(0, R)$, $R > 0$), the sequential Kalman filter produces the exact batch
     Bayesian / RLS precision matrix, covariance matrix, information vector, and posterior mean:
     $$P_k^{-1} = P_0^{-1} + R^{-1} \sum_{i=0}^{k-1} \phi_i \phi_i^\top, \qquad
       \hat{\alpha}_k = P_k \left(P_0^{-1}\hat{\alpha}_0 +
         R^{-1}\sum_{i=0}^{k-1} \phi_i y_i\right).$$
   - Proof of the Sherman–Morrison rank-one matrix inversion identity
     $$(A + u u^\top)^{-1} = A^{-1} - \frac{A^{-1} u u^\top A^{-1}}{1 + u^\top A^{-1} u}$$
     and derivation of the rank-one RLS covariance update from it.
2. **Appendix A.2 (Convergence under persistent excitation)**:
   - When the cumulative regressor Gramian satisfies $\sum_{i=0}^{k-1} \phi_i \phi_i^\top \succeq
     c(k) I$ with $c(k) \to +\infty$, the posterior covariance satisfies
     $P_k \preccurlyeq (R / c(k)) I \to 0$ entrywise and the expected squared estimation error
     satisfies $\mathbb{E}[\|\hat{\alpha}_k - \alpha^\star\|_2^2] = \mathrm{tr}(P_k) \to 0$.
3. **Appendix A.3 (Elliptical potential and $\mathcal{O}(\log T)$ expected regret)**:
   - Determinant telescoping identity:
     $$\sum_{t=0}^{T-1} \log\!\left(1 + R^{-1} \phi_t^\top P_t \phi_t\right) =
       \log \det\!\left(I + R^{-1} P_0 \sum_{t=0}^{T-1} \phi_t \phi_t^\top\right).$$
   - Exact expected instantaneous regret $\mathbb{E}[(\phi_t^\top \hat{\alpha}_t -
     \phi_t^\top \alpha^\star)^2] = \phi_t^\top P_t \phi_t$ and the $\mathcal{O}(\log T)$
     cumulative expected regret upper bound when $\|\phi_t\|_2^2 \le L^2$.

## Main declarations

- `Papers.arxiv_2601_06100.rlsBatchPrecision`,
  `Papers.arxiv_2601_06100.rlsBatchInfoVec`,
  `Papers.arxiv_2601_06100.rlsBatchCov`,
  `Papers.arxiv_2601_06100.rlsBatchEstimate`.
- `Papers.arxiv_2601_06100.filteredPrecision_identity_noiseless_eq_rlsBatchPrecision`,
  `Papers.arxiv_2601_06100.filteredCov_identity_noiseless_eq_rlsBatchCov`,
  `Papers.arxiv_2601_06100.filteredInfoVec_identity_noiseless_eq_rlsBatchInfoVec`,
  `Papers.arxiv_2601_06100.filteredState_identity_noiseless_eq_rlsBatchEstimate`.
- `Papers.arxiv_2601_06100.sherman_morrison_rankOne`,
  `Papers.arxiv_2601_06100.rls_rankOne_cov_update`.
- `Papers.arxiv_2601_06100.filteredCov_le_smul_one_of_gramian_lower`,
  `Papers.arxiv_2601_06100.tendsto_filteredCov_zero_of_persistent_excitation`,
  `Papers.arxiv_2601_06100.tendsto_mse_zero_of_persistent_excitation`.
- `Papers.arxiv_2601_06100.sum_log_one_add_quad_eq_log_det`,
  `Papers.arxiv_2601_06100.expected_rls_prediction_regret_eq`,
  `Papers.arxiv_2601_06100.sum_expected_rls_regret_le_log_det`,
  `Papers.arxiv_2601_06100.sum_expected_rls_regret_le_card_mul_log`.

## Source correspondence

- Appendix A.1 (Proof of equivalence to Recursive Least Squares, eqs. (44)–(47)):
  `rlsBatchPrecision`, `rlsBatchInfoVec`, `rlsBatchCov`, `rlsBatchEstimate`,
  `filteredPrecision_identity_noiseless_eq_rlsBatchPrecision`,
  `filteredCov_identity_noiseless_eq_rlsBatchCov`,
  `filteredInfoVec_identity_noiseless_eq_rlsBatchInfoVec`,
  `filteredState_identity_noiseless_eq_rlsBatchEstimate`,
  `sherman_morrison_rankOne`, `rls_rankOne_cov_update`.
- Appendix A.2 (Convergence under persistent excitation, eq. (48)):
  `filteredCov_le_smul_one_of_gramian_lower`,
  `tendsto_filteredCov_zero_of_persistent_excitation`,
  `tendsto_mse_zero_of_persistent_excitation`.
- Appendix A.3 (Regret analysis, eqs. (49)–(50)):
  `sum_log_one_add_quad_eq_log_det`, `expected_rls_prediction_regret_eq`,
  `sum_expected_rls_regret_le_log_det`, `sum_expected_rls_regret_le_card_mul_log`.

## Formalization Notes

- In Appendix A.1 (eqs. (44)–(46)), the batch posterior formulas indexed at $t$ match the Kalman
  filter state after ingesting the $t$ observations $\{0, \dots, t-1\}$ (`filteredCov ... t`,
  `filteredState ... t`).
- In Appendix A.2 (eq. (48)), deterministic convergence $P_t \to 0$ requires the minimum eigenvalue
  of $\sum_{i=1}^t \phi_i \phi_i^\top$ to diverge to $+\infty$ (strict positive definiteness of
  the infinite sum $\sum_{t=1}^\infty \phi_t \phi_t^\top \succ 0$ is necessary rather than
  sufficient when $\sum_{t=1}^\infty \|\phi_t\|^2 < \infty$), and almost-sure convergence
  $\hat{\alpha}_t \to \alpha^\star$ is probabilistic rather than purely algebraic from
  $P_t \to 0$ alone; in expectation, $\mathbb{E}[\|\hat{\alpha}_t - \alpha^\star\|_2^2] =
  \mathrm{tr}(P_t) \to 0$ follows directly from Section 7.4 Theorem 3.
- In Appendix A.3 (eqs. (49)–(50)), the regret bound controls cumulative *expected* squared
  prediction error $\sum_{t=0}^{T-1} \mathbb{E}[(\phi_t^\top \hat{\alpha}_t -
  \phi_t^\top \alpha^\star)^2]$ (indexed at the pre-observation estimate `filteredState ... t`
  before ingesting observation $t$, which corresponds to $\hat{\alpha}_{t-1}$ in 1-based indexing)
  under bounded regressors $\|\phi_t\|_2^2 \le L^2$ (see `Counterexamples.lean` and
  `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder BigOperators

namespace Papers.arxiv_2601_06100

section BatchRLSEquivalence

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Batch RLS posterior precision matrix after $k$ scalar observations with features $\phi_i$ and
noise variance $R$:
$$P_k^{-1} = P_0^{-1} + R^{-1} \sum_{i=0}^{k-1} \phi_i \phi_i^\top.$$ -/
noncomputable def rlsBatchPrecision (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ) (R : ℝ) (k : ℕ) :
    Matrix nx nx ℝ :=
  P₀⁻¹ + R⁻¹ • ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)

/-- Definitional unfolding of `rlsBatchPrecision`. -/
lemma rlsBatchPrecision_def (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ) (R : ℝ) (k : ℕ) :
    rlsBatchPrecision P₀ φ R k =
      P₀⁻¹ + R⁻¹ • ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i) := rfl

/-- Batch RLS information vector after $k$ scalar observations:
$$\eta_k = P_0^{-1} \hat{\alpha}_0 + R^{-1} \sum_{i=0}^{k-1} y_i \phi_i.$$ -/
noncomputable def rlsBatchInfoVec (α₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ)
    (R : ℝ) (y : ℕ → ℝ) (k : ℕ) : nx → ℝ :=
  P₀⁻¹ *ᵥ α₀ + R⁻¹ • ∑ i ∈ Finset.range k, y i • φ i

/-- Definitional unfolding of `rlsBatchInfoVec`. -/
lemma rlsBatchInfoVec_def (α₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ)
    (R : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsBatchInfoVec α₀ P₀ φ R y k =
      P₀⁻¹ *ᵥ α₀ + R⁻¹ • ∑ i ∈ Finset.range k, y i • φ i := rfl

/-- Batch RLS posterior covariance matrix $P_k = (P_k^{-1})^{-1}$. -/
noncomputable def rlsBatchCov (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ) (R : ℝ) (k : ℕ) :
    Matrix nx nx ℝ :=
  (rlsBatchPrecision P₀ φ R k)⁻¹

/-- Definitional unfolding of `rlsBatchCov`. -/
lemma rlsBatchCov_def (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ) (R : ℝ) (k : ℕ) :
    rlsBatchCov P₀ φ R k = (rlsBatchPrecision P₀ φ R k)⁻¹ := rfl

/-- Batch RLS posterior mean estimate
$$\hat{\alpha}_k = P_k \left(P_0^{-1} \hat{\alpha}_0 +
  R^{-1} \sum_{i=0}^{k-1} y_i \phi_i\right).$$ -/
noncomputable def rlsBatchEstimate (α₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ)
    (R : ℝ) (y : ℕ → ℝ) (k : ℕ) : nx → ℝ :=
  rlsBatchCov P₀ φ R k *ᵥ rlsBatchInfoVec α₀ P₀ φ R y k

/-- Definitional unfolding of `rlsBatchEstimate`. -/
lemma rlsBatchEstimate_def (α₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (φ : ℕ → nx → ℝ)
    (R : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    rlsBatchEstimate α₀ P₀ φ R y k =
      rlsBatchCov P₀ φ R k *ᵥ rlsBatchInfoVec α₀ P₀ φ R y k := rfl

private lemma dotProduct_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec).mp hM
  simpa [star_trivial] using h.2 v

private lemma scalarObs_infoTerm {nx : Type*} (φ : nx → ℝ) (R : ℝ) :
    (Matrix.replicateRow Unit φ)ᵀ * (Matrix.diagonal fun _ : Unit ↦ R)⁻¹ *
        Matrix.replicateRow Unit φ =
      R⁻¹ • Matrix.vecMulVec φ φ := by
  ext i j
  have hInvDiag : (Matrix.diagonal fun _ : Unit ↦ R)⁻¹ =
      Matrix.diagonal fun _ : Unit ↦ R⁻¹ := by
    by_cases hR0 : R = 0
    · subst hR0; simp
    · let _ : Invertible (fun _ : Unit ↦ R) :=
        ⟨fun _ ↦ R⁻¹, funext fun _ ↦ inv_mul_cancel₀ hR0,
          funext fun _ ↦ mul_inv_cancel₀ hR0⟩
      rw [Matrix.inv_diagonal, Ring.inverse_invertible]
      rfl
  rw [hInvDiag]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateRow_apply,
    Matrix.diagonal_apply_eq, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private lemma scalarObs_infoVecTerm {nx : Type*} (φ : nx → ℝ) (R y : ℝ) :
    ((Matrix.replicateRow Unit φ)ᵀ * (Matrix.diagonal fun _ : Unit ↦ R)⁻¹) *ᵥ
        (fun _ : Unit ↦ y) =
      R⁻¹ • (y • φ) := by
  ext i
  have hInvDiag : (Matrix.diagonal fun _ : Unit ↦ R)⁻¹ =
      Matrix.diagonal fun _ : Unit ↦ R⁻¹ := by
    by_cases hR0 : R = 0
    · subst hR0; simp
    · let _ : Invertible (fun _ : Unit ↦ R) :=
        ⟨fun _ ↦ R⁻¹, funext fun _ ↦ inv_mul_cancel₀ hR0,
          funext fun _ ↦ mul_inv_cancel₀ hR0⟩
      rw [Matrix.inv_diagonal, Ring.inverse_invertible]
      rfl
  rw [hInvDiag]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.replicateRow_apply, Matrix.diagonal_apply_eq, Fintype.univ_punit, Finset.sum_singleton,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma posDef_scalarNoise {R : ℝ} (hR : 0 < R) :
    (Matrix.diagonal fun _ : Unit ↦ R).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro _; exact hR

/-- The Kalman filter precision matrix in the static noiseless regime ($A = I$, $Q = 0$) with
scalar observations $y_i = \phi_i^\top \alpha + v_i$ ($R > 0$) coincides identically with the batch
RLS precision $P_0^{-1} + R^{-1} \sum_{i=0}^{k-1} \phi_i \phi_i^\top$. -/
theorem filteredPrecision_identity_noiseless_eq_rlsBatchPrecision {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k =
      rlsBatchPrecision P₀ φ R k := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have h0 := filteredPrecision_add_gramian_of_identity_noiseless hP₀
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos 0 k
  rw [Nat.zero_add] at h0
  rw [h0, filteredPrecision_def, filteredCov_zero, finiteHorizonObsGramian_def,
    rlsBatchPrecision_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.zero_add, one_pow, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    scalarObs_infoTerm]

/-- The Kalman filter posterior covariance matrix $P_k$ in the static noiseless regime coincides
identically with the batch RLS covariance matrix
$(P_0^{-1} + R^{-1} \sum_{i=0}^{k-1} \phi_i \phi_i^\top)^{-1}$. -/
theorem filteredCov_identity_noiseless_eq_rlsBatchCov {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k =
      rlsBatchCov P₀ φ R k := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have hPk := posDef_filteredCov_of_identity_noiseless hP₀
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos k
  have hPrec := filteredPrecision_identity_noiseless_eq_rlsBatchPrecision hP₀ φ hR k
  rw [rlsBatchCov_def, ← hPrec, filteredPrecision_def]
  exact (nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)).symm

/-- The Kalman information vector $\eta_k = P_k^{-1} \hat{\alpha}_k$ in the static noiseless
regime coincides identically with the batch RLS information vector
$P_0^{-1} \hat{\alpha}_0 + R^{-1} \sum_{i=0}^{k-1} y_i \phi_i$. -/
theorem filteredInfoVec_identity_noiseless_eq_rlsBatchInfoVec (α₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (y : ℕ → ℝ) (k : ℕ) :
    filteredInfoVec α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
        (fun i _ ↦ y i) k =
      rlsBatchInfoVec α₀ P₀ φ R y k := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hRpos⟩
  induction k with
  | zero =>
    simp [filteredInfoVec_def, filteredPrecision_def, rlsBatchInfoVec_def]
  | succ k ih =>
    have hPk := posDef_filteredCov_of_identity_noiseless hP₀
      (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos k
    have hPred :
        predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k =
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k := by
      simp [predictedCov_apply, kalmanTimeUpdateCov_def]
    have hPredPos :
        (predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k).PosDef := by
      rw [hPred]; exact hPk
    have hPredInfo :
        predictedInfoVec α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun i _ ↦ y i) k =
        filteredInfoVec α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun i _ ↦ y i) k := by
      rw [predictedInfoVec_def, predictedPrecision_def, hPred, predictedState_apply,
        one_mulVec, mulVec_zero, add_zero, filteredInfoVec_def, filteredPrecision_def]
    rw [filteredInfoVec_succ_eq_add α₀ (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i _ ↦ y i) hCov hPredPos,
      hPredInfo, ih, scalarObs_infoVecTerm, rlsBatchInfoVec_def, rlsBatchInfoVec_def,
      Finset.sum_range_succ, smul_add, add_assoc]

/-- The sequential Kalman state estimate $\hat{\alpha}_k$ in the static noiseless regime equals
the exact batch RLS / Bayesian posterior mean estimate
$$P_k \left(P_0^{-1} \hat{\alpha}_0 + R^{-1} \sum_{i=0}^{k-1} y_i \phi_i\right).$$ -/
theorem filteredState_identity_noiseless_eq_rlsBatchEstimate (α₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (y : ℕ → ℝ) (k : ℕ) :
    filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
        (fun i _ ↦ y i) k =
      rlsBatchEstimate α₀ P₀ φ R y k := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have hPk := posDef_filteredCov_of_identity_noiseless hP₀
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos k
  have hCancel :
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k *
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k = 1 := by
    rw [filteredPrecision_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)
  calc
    filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
        (fun i _ ↦ y i) k
      = (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k) *ᵥ
        filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun i _ ↦ y i) k := by rw [hCancel, one_mulVec]
    _ = filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k *ᵥ
        filteredInfoVec α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun i _ ↦ y i) k := by
        rw [filteredInfoVec_def, mulVec_mulVec]
    _ = rlsBatchEstimate α₀ P₀ φ R y k := by
        rw [rlsBatchEstimate_def,
          filteredCov_identity_noiseless_eq_rlsBatchCov hP₀ φ hR k,
          filteredInfoVec_identity_noiseless_eq_rlsBatchInfoVec α₀ hP₀ φ hR y k]

/-- Sherman–Morrison rank-one matrix inversion formula:
$$(A + u u^\top)^{-1} = A^{-1} - \frac{A^{-1} u u^\top A^{-1}}{1 + u^\top A^{-1} u}.$$ -/
theorem sherman_morrison_rankOne {A : Matrix nx nx ℝ} (hA : IsUnit A) (u : nx → ℝ)
    (hDenom : 1 + u ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u u)⁻¹ =
      A⁻¹ - (1 + u ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ •
        Matrix.vecMulVec (A⁻¹ *ᵥ u) ((A⁻¹)ᵀ *ᵥ u) := by
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hDet
  set M := A⁻¹ - (1 + u ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) ((A⁻¹)ᵀ *ᵥ u)
  have hMulVec : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, hAAinv, one_mulVec]
  have hAVecMul : A * Matrix.vecMulVec (A⁻¹ *ᵥ u) ((A⁻¹)ᵀ *ᵥ u) =
      Matrix.vecMulVec u ((A⁻¹)ᵀ *ᵥ u) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hFactor : ∑ x, A i x * ((A⁻¹ *ᵥ u) x * ((A⁻¹)ᵀ *ᵥ u) j) =
        (∑ x, A i x * (A⁻¹ *ᵥ u) x) * ((A⁻¹)ᵀ *ᵥ u) j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hFactor]
    congr 1
    simpa [Matrix.mulVec, dotProduct] using congr_fun hMulVec i
  have hUVecMul : Matrix.vecMulVec u u * Matrix.vecMulVec (A⁻¹ *ᵥ u) ((A⁻¹)ᵀ *ᵥ u) =
      (u ⬝ᵥ (A⁻¹ *ᵥ u)) • Matrix.vecMulVec u ((A⁻¹)ᵀ *ᵥ u) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hUVecAinv : Matrix.vecMulVec u u * A⁻¹ = Matrix.vecMulVec u ((A⁻¹)ᵀ *ᵥ u) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hProd : (A + Matrix.vecMulVec u u) * M = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAAinv, Matrix.mul_smul, Matrix.mul_smul,
      hAVecMul, hUVecMul, hUVecAinv]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    set c : ℝ := (1 + u ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹
    set d : ℝ := u ⬝ᵥ (A⁻¹ *ᵥ u)
    set v : ℝ := Matrix.vecMulVec u ((A⁻¹)ᵀ *ᵥ u) i j
    have hc : 1 - c + (1 - c * d) = 1 := by
      have hId : c + c * d = c * (1 + d) := by ring
      have hcd : c * (1 + d) = 1 := inv_mul_cancel₀ hDenom
      linarith
    calc
      (1 : Matrix nx nx ℝ) i j - c * v + (v - c * (d * v)) =
          (1 : Matrix nx nx ℝ) i j + (1 - (c + c * d)) * v := by ring
      _ = (1 : Matrix nx nx ℝ) i j + (1 - c * (1 + d)) * v := by
          have hId : c + c * d = c * (1 + d) := by ring
          rw [hId]
      _ = (1 : Matrix nx nx ℝ) i j := by
          rw [inv_mul_cancel₀ hDenom, sub_self, zero_mul, add_zero]
  exact Matrix.inv_eq_right_inv hProd

/-- One-step RLS covariance update derived from `sherman_morrison_rankOne` applied to
$P_k^{-1} = P_{k-1}^{-1} + (R^{-1/2}\phi_k)(R^{-1/2}\phi_k)^\top$. -/
theorem rls_rankOne_cov_update {P : Matrix nx nx ℝ} (hP : P.PosDef) (φ : nx → ℝ)
    {R : ℝ} (hR : 0 < R) :
    (P⁻¹ + R⁻¹ • Matrix.vecMulVec φ φ)⁻¹ =
      P - (R + φ ⬝ᵥ (P *ᵥ φ))⁻¹ • Matrix.vecMulVec (P *ᵥ φ) (P *ᵥ φ) := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hPinvPos : P⁻¹.PosDef := hP.inv
  have hPinvInv : (P⁻¹)⁻¹ = P :=
    nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hQuadNonneg : 0 ≤ φ ⬝ᵥ (P *ᵥ φ) := dotProduct_nonneg_of_posSemidef hP.posSemidef φ
  have hDenomPos : 0 < R + φ ⬝ᵥ (P *ᵥ φ) := add_pos_of_pos_of_nonneg hR hQuadNonneg
  set s : ℝ := Real.sqrt R⁻¹
  have hsSq : s ^ 2 = R⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hR))
  have hRank1 : R⁻¹ • Matrix.vecMulVec φ φ = Matrix.vecMulVec (s • φ) (s • φ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc
      R⁻¹ * (φ i * φ j) = s ^ 2 * (φ i * φ j) := by rw [hsSq]
      _ = s * φ i * (s * φ j) := by ring
  have hDot : (s • φ) ⬝ᵥ ((P⁻¹)⁻¹ *ᵥ (s • φ)) = R⁻¹ * (φ ⬝ᵥ (P *ᵥ φ)) := by
    rw [hPinvInv]
    simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      s * φ i * (P i j * (s * φ j)) = s ^ 2 * (φ i * (P i j * φ j)) := by ring
      _ = R⁻¹ * (φ i * (P i j * φ j)) := by rw [hsSq]
  have hDenom1 : 1 + (s • φ) ⬝ᵥ ((P⁻¹)⁻¹ *ᵥ (s • φ)) ≠ 0 := by
    rw [hDot]
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) hQuadNonneg))
  rw [hRank1, sherman_morrison_rankOne hPinvPos.isUnit (s • φ) hDenom1]
  rw [hDot, hPinvInv, hPsymm.eq]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  have hVecMul :
      (∑ k, P i k * (s * φ k)) * (∑ k, P j k * (s * φ k)) =
        R⁻¹ * ((∑ k, P i k * φ k) * (∑ k, P j k * φ k)) := by
    have h1 : (∑ k, P i k * (s * φ k)) = s * ∑ k, P i k * φ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k, P j k * (s * φ k)) = s * ∑ k, P j k * φ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]
    calc
      s * (∑ k, P i k * φ k) * (s * ∑ k, P j k * φ k)
        = s ^ 2 * ((∑ k, P i k * φ k) * (∑ k, P j k * φ k)) := by ring
      _ = R⁻¹ * ((∑ k, P i k * φ k) * (∑ k, P j k * φ k)) := by rw [hsSq]
  rw [hVecMul, ← mul_assoc]
  congr 1
  have hInv : (1 + R⁻¹ * (φ ⬝ᵥ (P *ᵥ φ)))⁻¹ * R⁻¹ = (R + φ ⬝ᵥ (P *ᵥ φ))⁻¹ := by
    have hEq : (1 + R⁻¹ * (φ ⬝ᵥ (P *ᵥ φ))) * R = R + φ ⬝ᵥ (P *ᵥ φ) := by
      rw [add_mul, one_mul, mul_comm (R⁻¹ * _) R, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    rw [← mul_inv, hEq]
  exact hInv

end BatchRLSEquivalence

section PersistentExcitation

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Loewner covariance upper bound under Gramian coercivity: if the cumulative feature Gramian
satisfies $\sum_{i=0}^{k-1} \phi_i \phi_i^\top \succeq c I$ with $c > 0$ and $R > 0$, then
$P_k \preccurlyeq (R c^{-1}) I$. -/
theorem filteredCov_le_smul_one_of_gramian_lower {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → nx → ℝ) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (k : ℕ)
    (hGram : c • (1 : Matrix nx nx ℝ) ≤ ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)) :
    filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k ≤
      (R * c⁻¹) • (1 : Matrix nx nx ℝ) := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have hPk := posDef_filteredCov_of_identity_noiseless hP₀
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos k
  have hPrecEq := filteredPrecision_identity_noiseless_eq_rlsBatchPrecision hP₀ φ hR k
  have hLowerPos : ((R⁻¹ * c) • (1 : Matrix nx nx ℝ)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos (inv_pos.mpr hR) hc)
  have hPrecLower : (R⁻¹ * c) • (1 : Matrix nx nx ℝ) ≤
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k := by
    rw [hPrecEq, rlsBatchPrecision_def, ← smul_smul]
    have hGramScaled := smul_le_smul_of_nonneg_left hGram (inv_nonneg.mpr (le_of_lt hR))
    have hP0Nonneg : (0 : Matrix nx nx ℝ) ≤ P₀⁻¹ := by
      rw [Matrix.le_iff, sub_zero]; exact hP₀.inv.posSemidef
    exact hGramScaled.trans (by
      simpa using add_le_add_right hP0Nonneg
        (R⁻¹ • ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)))
  have hInv := hLowerPos.inv_le_inv hPrecLower
  have hInvL : ((R⁻¹ * c) • (1 : Matrix nx nx ℝ))⁻¹ = (R * c⁻¹) • (1 : Matrix nx nx ℝ) := by
    let _ : Invertible (R⁻¹ * c) := invertibleOfNonzero (mul_ne_zero (inv_ne_zero hR.ne') hc.ne')
    rw [Matrix.inv_smul (1 : Matrix nx nx ℝ) (R⁻¹ * c) (by simp), invOf_eq_inv, inv_one,
      mul_inv, inv_inv]
  have hInvR :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k)⁻¹ =
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k := by
    rw [filteredPrecision_def]
    exact nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)
  rwa [hInvL, hInvR] at hInv

end PersistentExcitation

section MatrixEntryBound

private lemma abs_entry_le_of_posSemidef_le_smul_one {ny : Type*} [Finite ny]
    [DecidableEq ny] {M : Matrix ny ny ℝ} (hM : M.PosSemidef)
    {s : ℝ} (hLe : M ≤ s • (1 : Matrix ny ny ℝ)) (i j : ny) :
    |M i j| ≤ s := by
  let _ : Fintype ny := Fintype.ofFinite ny
  have hDiag : ∀ a : ny, 0 ≤ M a a ∧ M a a ≤ s := by
    intro a
    refine ⟨hM.diag_nonneg, ?_⟩
    have hDiff : (s • (1 : Matrix ny ny ℝ) - M).PosSemidef := Matrix.le_iff.mp hLe
    have hNonneg := hDiff.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      sub_nonneg] at hNonneg
    exact hNonneg
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hDiag i).1]
    exact (hDiag i).2
  · have hQuad := dotProduct_nonneg_of_posSemidef hM (Pi.single i (1 : ℝ) + Pi.single j (-1 : ℝ))
    have hQuad2 := dotProduct_nonneg_of_posSemidef hM (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have hSymm : M j i = M i j := by
      have := congr_fun (congr_fun hM.isHermitian.isSymm.eq i) j
      simpa using this
    have hExpand : ∀ a b : ℝ,
        (Pi.single i a + Pi.single j b) ⬝ᵥ (M *ᵥ (Pi.single i a + Pi.single j b)) =
          a ^ 2 * M i i + b ^ 2 * M j j + 2 * a * b * M i j := by
      intro a b
      have hMulVec : ∀ r : ny, (M *ᵥ (Pi.single i a + Pi.single j b)) r =
          a * M r i + b * M r j := by
        intro r
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply,
          mul_comm]
      have hDot :
          (Pi.single i a + Pi.single j b) ⬝ᵥ (M *ᵥ (Pi.single i a + Pi.single j b)) =
            ∑ x, ((Pi.single i a : ny → ℝ) x + (Pi.single j b : ny → ℝ) x) *
              (a * M x i + b * M x j) := by
        simp only [dotProduct, Pi.add_apply]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hMulVec x]
      rw [hDot]
      simp [mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, hSymm]
      ring
    have hQ1 := hExpand 1 (-1)
    have hQ2 := hExpand 1 1
    rw [hQ1] at hQuad
    rw [hQ2] at hQuad2
    rw [abs_le]
    constructor <;> linarith [(hDiag i).2, (hDiag j).2]

end MatrixEntryBound

section PersistentExcitation

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Posterior covariance convergence under persistent excitation: when
$\sum_{i=0}^{k-1} \phi_i \phi_i^\top \succeq c(k) I$ with $c(k) \to +\infty$ and $R > 0$,
$P_k \to 0$ entrywise as $k \to \infty$. -/
theorem tendsto_filteredCov_zero_of_persistent_excitation {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (c : ℕ → ℝ) (hcTendsto : Tendsto c atTop atTop)
    (hGram : ∀ k : ℕ, c k • (1 : Matrix nx nx ℝ) ≤
      ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)) :
    Tendsto (fun k ↦ filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k)
      atTop (𝓝 0) := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hBoundTendsto : Tendsto (fun k ↦ R * (c k)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcTendsto)
  refine squeeze_zero_norm' ?_ hBoundTendsto
  filter_upwards [hcTendsto.eventually (eventually_gt_atTop (0 : ℝ))] with k hck
  have hPk := posDef_filteredCov_of_identity_noiseless hP₀
    (fun m ↦ Matrix.replicateRow Unit (φ m)) hRpos k
  have hLe := filteredCov_le_smul_one_of_gramian_lower hP₀ φ hR hck k (hGram k)
  simpa [Real.norm_eq_abs] using
    abs_entry_le_of_posSemidef_le_smul_one hPk.posSemidef hLe i j

/-- Mean-square parameter estimation error convergence under persistent excitation ($c(k) \to
+\infty$) and a second-order realization of $y_i = \phi_i^\top \alpha^\star + v_i$:
$$\mathbb{E}\!\left[\|\hat{\alpha}_k - \alpha^\star\|_2^2\right] \longrightarrow 0
\quad \text{as } k \to \infty.$$ -/
theorem tendsto_mse_zero_of_persistent_excitation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R)
    {x₀ : Ω → nx → ℝ} {v : ℕ → Ω → Unit → ℝ}
    (hSO : IsSecondOrderRealization α₀ P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) P x₀ (fun _ _ ↦ 0) v)
    (c : ℕ → ℝ) (hcTendsto : Tendsto c atTop atTop)
    (hGram : ∀ k : ℕ, c k • (1 : Matrix nx nx ℝ) ≤
      ∑ i ∈ Finset.range k, Matrix.vecMulVec (φ i) (φ i)) :
    Tendsto (fun k ↦ ∫ ω,
        kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v k ω ⬝ᵥ
        kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v k ω ∂P)
      atTop (𝓝 0) := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hRpos⟩
  have hTraceTendsto :
      Tendsto (fun k ↦ (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k).trace) atTop (𝓝 0) := by
    have hCov0 := tendsto_filteredCov_zero_of_persistent_excitation hP₀ φ hR c hcTendsto hGram
    have hDiag0 : ∀ i : nx,
        Tendsto (fun k ↦ filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k i i) atTop (𝓝 0) :=
      fun i ↦ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hCov0 i) i)
    simpa [Matrix.trace, Matrix.diag_apply] using
      tendsto_finsetSum Finset.univ fun i _ ↦ hDiag0 i
  simpa only [mse_filteredState_eq_trace_filteredCov α₀ (fun _ ↦ 1)
    (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ))
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hCov hSO] using hTraceTendsto

end PersistentExcitation

section EllipticalPotentialAndRegret

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

private lemma det_precision_step_rls {P : Matrix nx nx ℝ} (hP : P.PosDef) (φ : nx → ℝ)
    (R : ℝ) :
    (P⁻¹ + R⁻¹ • Matrix.vecMulVec φ φ).det =
      P⁻¹.det * (1 + R⁻¹ * (φ ⬝ᵥ (P *ᵥ φ))) := by
  have hPinvP : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hFactor :
      P⁻¹ + R⁻¹ • Matrix.vecMulVec φ φ =
        P⁻¹ * (1 + Matrix.replicateCol Unit (R⁻¹ • (P *ᵥ φ)) * Matrix.replicateRow Unit φ) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.univ_punit,
      Finset.sum_singleton, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    have hAssoc :
        ∑ a, P⁻¹ i a * (R⁻¹ * ∑ b, P a b * φ b) =
          R⁻¹ * ∑ b, (∑ a, P⁻¹ i a * P a b) * φ b := by
      have h1 :
          ∑ a, P⁻¹ i a * (R⁻¹ * ∑ b, P a b * φ b) =
            R⁻¹ * ∑ a, ∑ b, (P⁻¹ i a * P a b) * φ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        calc
          P⁻¹ i a * (R⁻¹ * ∑ b, P a b * φ b)
            = P⁻¹ i a * ∑ b, R⁻¹ * (P a b * φ b) := by
                congr 1
                exact Finset.mul_sum ..
          _ = ∑ b, P⁻¹ i a * (R⁻¹ * (P a b * φ b)) := Finset.mul_sum ..
          _ = ∑ b, R⁻¹ * ((P⁻¹ i a * P a b) * φ b) :=
                Finset.sum_congr rfl fun b _ ↦ by ring
          _ = R⁻¹ * ∑ b, (P⁻¹ i a * P a b) * φ b := (Finset.mul_sum ..).symm
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
    have hEntry : ∀ b, (∑ a, P⁻¹ i a * P a b) = (1 : Matrix nx nx ℝ) i b := fun b ↦
      congr_fun (congr_fun hPinvP i) b
    have hCollapsed : ∑ b, (∑ a, P⁻¹ i a * P a b) * φ b = φ i := by
      simp_rw [hEntry, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      simp
    have hGoal :
        ∑ x, P⁻¹ i x * (R⁻¹ * (∑ x_1, P x x_1 * φ x_1) * φ j) =
          (∑ x, P⁻¹ i x * (R⁻¹ * ∑ x_1, P x x_1 * φ x_1)) * φ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hGoal, hAssoc, hCollapsed]
    ring
  rw [hFactor, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hDot : φ ⬝ᵥ (R⁻¹ • (P *ᵥ φ)) = R⁻¹ * (φ ⬝ᵥ (P *ᵥ φ)) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ x, φ x * (R⁻¹ * (P *ᵥ φ) x)
        = ∑ x, R⁻¹ * (φ x * (P *ᵥ φ) x) := Finset.sum_congr rfl fun x _ ↦ by ring
      _ = R⁻¹ * ∑ x, φ x * (P *ᵥ φ) x := (Finset.mul_sum ..).symm
  rw [hDot]

/-- Elliptical potential identity: for $P_0 \succ 0$ and $R > 0$, the cumulative
log-innovation ratio telescopes into the log-determinant potential:
$$\sum_{t=0}^{T-1} \log\!\left(1 + R^{-1} \phi_t^\top P_t \phi_t\right) =
  \log \det\!\left(I + R^{-1} P_0 \sum_{t=0}^{T-1} \phi_t \phi_t^\top\right).$$ -/
theorem sum_log_one_add_quad_eq_log_det {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      Real.log (1 + R⁻¹ * (φ t ⬝ᵥ
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t))) =
    Real.log (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))).det := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef :=
    fun _ ↦ posDef_scalarNoise hR
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hRpos⟩
  have hProd :
      (∏ t ∈ Finset.range T,
        (1 + R⁻¹ * (φ t ⬝ᵥ
          (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t)))) * P₀⁻¹.det =
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) T).det := by
    induction T with
    | zero =>
      simp [filteredPrecision_def]
    | succ T ih =>
      have hPt := posDef_filteredCov_of_identity_noiseless hP₀
        (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos T
      have hpred :
          predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) T =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) T := by
        simp [predictedCov_apply, kalmanTimeUpdateCov_def]
      have hPredPos :
          (predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) T).PosDef := by
        rw [hpred]; exact hPt
      rw [Finset.prod_range_succ, mul_right_comm, ih,
        filteredPrecision_succ_eq_add hCov hPredPos, predictedPrecision_def, hpred,
        scalarObs_infoTerm, filteredPrecision_def, det_precision_step_rls hPt (φ T) R, mul_comm]
  have hDetEq :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) T).det =
      P₀⁻¹.det * (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))).det := by
    rw [filteredPrecision_identity_noiseless_eq_rlsBatchPrecision hP₀ φ hR T,
      rlsBatchPrecision_def]
    have hP0P0inv : P₀⁻¹ * P₀ = 1 :=
      Matrix.nonsing_inv_mul P₀ ((Matrix.isUnit_iff_isUnit_det P₀).mp hP₀.isUnit)
    have hMat :
        P₀⁻¹ + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t) =
          P₀⁻¹ * (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hP0P0inv,
        Matrix.one_mul]
    rw [hMat, Matrix.det_mul]
  have hP0invDetPos : 0 < P₀⁻¹.det := hP₀.inv.det_pos
  have hProdEq :
      ∏ t ∈ Finset.range T,
        (1 + R⁻¹ * (φ t ⬝ᵥ
          (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t))) =
      (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))).det := by
    have h1 := hProd.trans hDetEq
    rw [mul_comm P₀⁻¹.det] at h1
    exact mul_right_cancel₀ hP0invDetPos.ne' h1
  have hTermsPos : ∀ t ∈ Finset.range T,
      1 + R⁻¹ * (φ t ⬝ᵥ
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t)) ≠ 0 := by
    intro t _
    have hPt := posDef_filteredCov_of_identity_noiseless hP₀
      (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos t
    have hQuad : 0 ≤ φ t ⬝ᵥ
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t) :=
      dotProduct_nonneg_of_posSemidef hPt.posSemidef (φ t)
    exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) hQuad))
  rw [← hProdEq, Real.log_prod hTermsPos]

/-- Under a second-order realization of $y_t = \phi_t^\top \alpha^\star + v_t$, the expected
instantaneous prediction regret at step $t$ equals $\phi_t^\top P_t \phi_t$:
$$\mathbb{E}\!\left[\left(\phi_t^\top \hat{\alpha}_t - \phi_t^\top \alpha^\star\right)^2\right]
  = \phi_t^\top P_t \phi_t.$$ -/
theorem expected_rls_prediction_regret_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R : ℝ} (hR : 0 < R)
    {x₀ : Ω → nx → ℝ} {v : ℕ → Ω → Unit → ℝ}
    (hSO : IsSecondOrderRealization α₀ P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) P x₀ (fun _ _ ↦ 0) v) (t : ℕ) :
    ∫ ω, (φ t ⬝ᵥ
        filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun j ↦ measurementSeq (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
            x₀ (fun _ _ ↦ 0) v j ω) t -
        φ t ⬝ᵥ stateTrajectory (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) x₀ (fun _ _ ↦ 0) t ω) ^ 2 ∂P =
      φ t ⬝ᵥ
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t) := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef :=
    fun _ ↦ posDef_scalarNoise hR
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hRpos⟩
  have hMemSeq : ∀ k i,
      MemLp (fun ω ↦ kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun j ↦ Matrix.replicateRow Unit (φ j))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v k ω i) 2 P := by
    intro k
    rcases hSO with ⟨hx₀, _, hv, _, _, _, _, _, _, _, _, _, _, _⟩
    induction k with
    | zero =>
      intro i
      have he0 : ∀ ω, kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
          (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun j ↦ Matrix.replicateRow Unit (φ j))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v 0 ω i =
          α₀ i - x₀ ω i := fun ω ↦ rfl
      simp_rw [he0]
      exact (memLp_const (α₀ i)).sub (hx₀ i)
    | succ k ih =>
      intro i
      have hStep := fun ω ↦ congr_fun (kalmanEstimationError_succ α₀ P₀ (fun _ ↦ 1)
        (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun j ↦ Matrix.replicateRow Unit (φ j))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v k ω) i
      have hSub : ∀ ω,
          kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
            (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun j ↦ Matrix.replicateRow Unit (φ j))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v (k + 1) ω i =
          (((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
            (fun _ ↦ 0) (fun j ↦ Matrix.replicateRow Unit (φ j))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k * Matrix.replicateRow Unit (φ k)) *ᵥ
            (kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
              (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
              (fun j ↦ Matrix.replicateRow Unit (φ j))
              (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v k ω)) i +
          (seqKalmanGain P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun j ↦ Matrix.replicateRow Unit (φ j))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) k *ᵥ v k ω) i := by
        intro ω; simpa [one_mulVec, zero_mulVec, sub_zero] using hStep ω
      simp_rw [hSub]
      exact (memLp_mulVec _ ih i).add (memLp_mulVec _ (hv k) i)
  set e := kalmanEstimationError α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
    (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
    (fun i ↦ Matrix.replicateRow Unit (φ i))
    (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) x₀ (fun _ _ ↦ 0) v t
  have hMem : ∀ i, MemLp (fun ω ↦ e ω i) 2 P := hMemSeq t
  have hMean := vecMean_kalmanEstimationError α₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
    (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
    hCov hSO t
  have hCovEq := vecCov_kalmanEstimationError α₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
    (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
    hCov hSO t
  have hDiffEq :
      (fun ω ↦ (φ t ⬝ᵥ
        filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun j ↦ measurementSeq (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
            x₀ (fun _ _ ↦ 0) v j ω) t -
        φ t ⬝ᵥ stateTrajectory (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) x₀ (fun _ _ ↦ 0) t ω) ^ 2) =
      fun ω ↦
        (Matrix.replicateRow Unit (φ t) *ᵥ e ω) ⬝ᵥ
          (Matrix.replicateRow Unit (φ t) *ᵥ e ω) := by
    ext ω
    have h1 :
        φ t ⬝ᵥ
            filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
              (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
              (fun i ↦ Matrix.replicateRow Unit (φ i))
              (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
              (fun j ↦ measurementSeq (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
                (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
                x₀ (fun _ _ ↦ 0) v j ω) t -
          φ t ⬝ᵥ stateTrajectory (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun _ ↦ (0 : Matrix nx nx ℝ)) x₀ (fun _ _ ↦ 0) t ω =
        φ t ⬝ᵥ e ω := by
      rw [← dotProduct_sub]; rfl
    rw [h1, sq]
    simp [Matrix.mulVec, dotProduct]
  have hPtSymm :
      (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t).IsSymm :=
    (posSemidef_filteredCov (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun i ↦ Matrix.replicateRow Unit (φ i)) hCov t).isHermitian.isSymm
  rw [hDiffEq,
    integral_dotProduct_self_eq_vecMean_add_trace_vecCov (memLp_mulVec _ hMem),
    vecMean_mulVec _ (fun i ↦ (hMem i).integrable one_le_two), hMean, mulVec_zero,
    dotProduct_zero, zero_add, vecCov_mulVec _ hMem, hCovEq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij := congr_fun (congr_fun hPtSymm.eq i) j
  simp only [Matrix.transpose_apply] at hij
  rw [hij]; ring

private lemma real_le_div_log_mul_log {B x : ℝ} (hB : 0 < B) (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    x ≤ (B / Real.log (1 + B)) * Real.log (1 + x) := by
  have hLogPos : 0 < Real.log (1 + B) := Real.log_pos (by linarith)
  set t : ℝ := x / B
  have ht0 : 0 ≤ t := div_nonneg hx0 (le_of_lt hB)
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hB).mpr hxB)
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hConc : (1 - t) * Real.log 1 + t * Real.log (1 + B) ≤
      Real.log ((1 - t) * 1 + t * (1 + B)) := by
    have hStrict : ConcaveOn ℝ (Set.Ioi 0) Real.log :=
      StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
    simpa [smul_eq_mul] using hStrict.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) ht1 ht0 hsum
  have hComb : (1 - t) * (1 : ℝ) + t * (1 + B) = 1 + x := by
    simp only [t]
    have hMul : (x / B) * B = x := div_mul_cancel₀ x hB.ne'
    linarith
  rw [hComb, Real.log_one, mul_zero, zero_add] at hConc
  have hMul := mul_le_mul_of_nonneg_left hConc (div_nonneg (le_of_lt hB) (le_of_lt hLogPos))
  have hCancel : (B / Real.log (1 + B)) * (t * Real.log (1 + B)) = x := by
    simp only [t]
    field_simp [hB.ne', hLogPos.ne']
  rwa [hCancel] at hMul

/-- Log-determinant cumulative expected regret bound: if $\|\phi_t\|_2^2 \le L^2$ ($L > 0$) and
$P_0 \preccurlyeq p_{\max} I$ ($p_{\max} > 0$), then setting $B = R^{-1} L^2 p_{\max}$, the
cumulative expected squared prediction regret over $T$ rounds satisfies
$$\sum_{t=0}^{T-1} \mathbb{E}\!\left[\left(\phi_t^\top \hat{\alpha}_t -
    \phi_t^\top \alpha^\star\right)^2\right]
  \le \frac{R B}{\log(1 + B)}
    \log \det\!\left(I + R^{-1} P_0 \sum_{t=0}^{T-1} \phi_t \phi_t^\top\right).$$ -/
theorem sum_expected_rls_regret_le_log_det {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (φ : ℕ → nx → ℝ) {R L p_max : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hp : 0 < p_max) (hP₀Le : P₀ ≤ p_max • (1 : Matrix nx nx ℝ))
    (hPhi : ∀ t : ℕ, φ t ⬝ᵥ φ t ≤ L ^ 2)
    {x₀ : Ω → nx → ℝ} {v : ℕ → Ω → Unit → ℝ}
    (hSO : IsSecondOrderRealization α₀ P₀ (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) P x₀ (fun _ _ ↦ 0) v) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∫ ω, (φ t ⬝ᵥ
        filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun j ↦ measurementSeq (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
            x₀ (fun _ _ ↦ 0) v j ω) t -
        φ t ⬝ᵥ stateTrajectory (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) x₀ (fun _ _ ↦ 0) t ω) ^ 2 ∂P ≤
      (R * ((R⁻¹ * L ^ 2 * p_max) / Real.log (1 + R⁻¹ * L ^ 2 * p_max))) *
        Real.log (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))).det := by
  have hRpos : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ R).PosDef := fun _ ↦ posDef_scalarNoise hR
  set B : ℝ := R⁻¹ * L ^ 2 * p_max
  have hB : 0 < B := mul_pos (mul_pos (inv_pos.mpr hR) (sq_pos_of_pos hL)) hp
  have hStep : ∀ t : ℕ,
      φ t ⬝ᵥ
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t) ≤
      (R * (B / Real.log (1 + B))) *
        Real.log (1 + R⁻¹ * (φ t ⬝ᵥ
          (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t))) := by
    intro t
    let Pt : Matrix nx nx ℝ :=
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t
    have hPtDef :
        Pt =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t := rfl
    have hPt : Pt.PosDef := posDef_filteredCov_of_identity_noiseless hP₀
      (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos t
    have hPtLeP₀ : Pt ≤ P₀ := by
      have hGram := posSemidef_finiteHorizonObsGramian (1 : Matrix nx nx ℝ)
        (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos 0 t
      have hObs : (0 : ℝ) • (1 : Matrix nx nx ℝ) ≤
          finiteHorizonObsGramian (1 : Matrix nx nx ℝ)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) 0 t := by
        rw [zero_smul, Matrix.le_iff, sub_zero]; exact hGram
      have hC := covariance_contraction_loewner hP₀
        (fun i ↦ Matrix.replicateRow Unit (φ i)) hRpos (t := 0) (T := t) le_rfl hObs
      rw [Nat.zero_add, zero_smul, add_zero, filteredPrecision_def, filteredCov_zero,
        nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP₀.isUnit)] at hC
      simpa only [← hPtDef] using hC
    clear_value Pt
    have hPtLe : Pt ≤ p_max • (1 : Matrix nx nx ℝ) := hPtLeP₀.trans hP₀Le
    have hQuadNonneg : 0 ≤ φ t ⬝ᵥ (Pt *ᵥ φ t) :=
      dotProduct_nonneg_of_posSemidef hPt.posSemidef (φ t)
    have hDiffSem : (p_max • (1 : Matrix nx nx ℝ) - Pt).PosSemidef := Matrix.le_iff.mp hPtLe
    have hQuadLe : φ t ⬝ᵥ (Pt *ᵥ φ t) ≤ L ^ 2 * p_max := by
      have hNonneg := dotProduct_nonneg_of_posSemidef hDiffSem (φ t)
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hNonneg
      have hRhs : p_max * (φ t ⬝ᵥ φ t) ≤ L ^ 2 * p_max := by
        rw [mul_comm (L ^ 2) p_max]
        exact mul_le_mul_of_nonneg_left (hPhi t) (le_of_lt hp)
      exact hNonneg.trans hRhs
    set x := R⁻¹ * (φ t ⬝ᵥ (Pt *ᵥ φ t))
    have hx0 : 0 ≤ x := mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) hQuadNonneg
    have hxB : x ≤ B := by
      dsimp only [x, B]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hQuadLe (inv_nonneg.mpr (le_of_lt hR))
    have hLog := real_le_div_log_mul_log hB hx0 hxB
    have hMulR := mul_le_mul_of_nonneg_left hLog (le_of_lt hR)
    have hRx : R * x = φ t ⬝ᵥ (Pt *ᵥ φ t) := by
      dsimp only [x]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    rw [hRx, ← mul_assoc] at hMulR
    simpa only [← hPtDef, x] using hMulR
  simp_rw [expected_rls_prediction_regret_eq α₀ hP₀ φ hR hSO]
  calc
    ∑ t ∈ Finset.range T,
        φ t ⬝ᵥ
          (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun i ↦ Matrix.replicateRow Unit (φ i))
            (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t)
      ≤ ∑ t ∈ Finset.range T,
          (R * (B / Real.log (1 + B))) *
            Real.log (1 + R⁻¹ * (φ t ⬝ᵥ
              (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
                (fun i ↦ Matrix.replicateRow Unit (φ i))
                (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t))) :=
        Finset.sum_le_sum fun t _ ↦ hStep t
    _ = (R * (B / Real.log (1 + B))) *
          ∑ t ∈ Finset.range T,
            Real.log (1 + R⁻¹ * (φ t ⬝ᵥ
              (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
                (fun i ↦ Matrix.replicateRow Unit (φ i))
                (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) t *ᵥ φ t))) := by
        rw [← Finset.mul_sum]
    _ = (R * (B / Real.log (1 + B))) *
          Real.log (1 + R⁻¹ • (P₀ * ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t))).det := by
        rw [sum_log_one_add_quad_eq_log_det hP₀ φ hR T]

/-- Explicit $\mathcal{O}(\log T)$ cumulative expected regret bound: for isotropic prior $P_0 = I$
and bounded features $\|\phi_t\|_2^2 \le L^2$, the cumulative expected regret is bounded by
$$\frac{R L^2 \dim(nx)}{\log(1 + R^{-1} L^2)} \log\!\left(1 + R^{-1} L^2 T\right) =
  \mathcal{O}(\log T).$$ -/
theorem sum_expected_rls_regret_le_card_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α₀ : nx → ℝ)
    (φ : ℕ → nx → ℝ) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hPhi : ∀ t : ℕ, φ t ⬝ᵥ φ t ≤ L ^ 2)
    {x₀ : Ω → nx → ℝ} {v : ℕ → Ω → Unit → ℝ}
    (hSO : IsSecondOrderRealization α₀ (1 : Matrix nx nx ℝ) (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R) P x₀ (fun _ _ ↦ 0) v) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∫ ω, (φ t ⬝ᵥ
        filteredState α₀ (1 : Matrix nx nx ℝ) (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
          (fun _ ↦ 0) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ R)
          (fun j ↦ measurementSeq (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
            (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun i ↦ Matrix.replicateRow Unit (φ i))
            x₀ (fun _ _ ↦ 0) v j ω) t -
        φ t ⬝ᵥ stateTrajectory (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix nx nx ℝ)) x₀ (fun _ _ ↦ 0) t ω) ^ 2 ∂P ≤
      (R * ((R⁻¹ * L ^ 2) / Real.log (1 + R⁻¹ * L ^ 2))) *
        ((Fintype.card nx : ℝ) * Real.log (1 + R⁻¹ * L ^ 2 * (T : ℝ))) := by
  have hBase := sum_expected_rls_regret_le_log_det α₀ Matrix.PosDef.one φ hR hL zero_lt_one
    (by simp) hPhi hSO T
  simp only [mul_one, Matrix.one_mul] at hBase
  set B : ℝ := R⁻¹ * L ^ 2
  have hB : 0 < B := mul_pos (inv_pos.mpr hR) (sq_pos_of_pos hL)
  have hLogBPos : 0 < Real.log (1 + B) := Real.log_pos (by linarith)
  have hCoeffNonneg : 0 ≤ R * (B / Real.log (1 + B)) :=
    mul_nonneg (le_of_lt hR) (div_nonneg (le_of_lt hB) (le_of_lt hLogBPos))
  have hQuadDot : ∀ (u x : nx → ℝ),
      star x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
    intro u x
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hGramPos :
      (∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)).PosSemidef := by
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
      fun t _ ↦ ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    · rw [hQuadDot]; exact sq_nonneg _
  have hGramLe :
      ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t) ≤
        ((T : ℝ) * L ^ 2) • (1 : Matrix nx nx ℝ) := by
    have hTermLe : ∀ t : ℕ, Matrix.vecMulVec (φ t) (φ t) ≤ (L ^ 2) • (1 : Matrix nx nx ℝ) := by
      intro t
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · ext i j
        by_cases hij : i = j <;>
          simp [hij, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            mul_comm, eq_comm]
      · have hEq :
            star x ⬝ᵥ (((L ^ 2) • (1 : Matrix nx nx ℝ) - Matrix.vecMulVec (φ t) (φ t)) *ᵥ x) =
              L ^ 2 * (x ⬝ᵥ x) - (φ t ⬝ᵥ x) ^ 2 := by
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          congr 1
          simpa [star_trivial] using hQuadDot (φ t) x
        rw [hEq, sub_nonneg]
        have hAbs := abs_real_inner_le_norm (WithLp.toLp 2 (φ t)) (WithLp.toLp 2 x)
        have hSq : |@inner ℝ (EuclideanSpace ℝ nx) _ (WithLp.toLp 2 (φ t)) (WithLp.toLp 2 x)| ^ 2 ≤
            (‖WithLp.toLp 2 (φ t)‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
          sq_le_sq.mpr (by
            rwa [abs_of_nonneg (abs_nonneg _),
              abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
        rw [sq_abs] at hSq
        have hInner : @inner ℝ (EuclideanSpace ℝ nx) _ (WithLp.toLp 2 (φ t)) (WithLp.toLp 2 x) =
            φ t ⬝ᵥ x := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        have hNormPhi : ‖WithLp.toLp 2 (φ t)‖ ^ 2 = φ t ⬝ᵥ φ t := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq]
        have hNormX : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq]
        rw [hInner, mul_pow, hNormPhi, hNormX] at hSq
        have hxNonneg : 0 ≤ x ⬝ᵥ x := by
          simpa [star_trivial] using dotProduct_star_self_nonneg x
        exact hSq.trans (mul_le_mul_of_nonneg_right (hPhi t) hxNonneg)
    calc
      ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)
        ≤ ∑ _t ∈ Finset.range T, (L ^ 2) • (1 : Matrix nx nx ℝ) :=
          Finset.sum_le_sum fun t _ ↦ hTermLe t
      _ = ((T : ℝ) * L ^ 2) • (1 : Matrix nx nx ℝ) := by
          rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hDetPos : 0 < (1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)).det := by
    have hOneLe := (hGramPos.smul (inv_nonneg.mpr (le_of_lt hR))).one_le_det_one_add
    exact lt_of_lt_of_le zero_lt_one hOneLe
  have hDetLe :
      (1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)).det ≤
        (1 + B * (T : ℝ)) ^ Fintype.card nx := by
    have hPsd : (1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)).PosSemidef :=
      Matrix.PosSemidef.one.add (hGramPos.smul (inv_nonneg.mpr (le_of_lt hR)))
    have hMatLe :
        1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t) ≤
          (1 + B * (T : ℝ)) • (1 : Matrix nx nx ℝ) := by
      have h1 := add_le_add_left
        (smul_le_smul_of_nonneg_left hGramLe (inv_nonneg.mpr (le_of_lt hR)))
        (1 : Matrix nx nx ℝ)
      rw [smul_smul] at h1
      have hRhs :
          (R⁻¹ * ((T : ℝ) * L ^ 2)) • (1 : Matrix nx nx ℝ) + (1 : Matrix nx nx ℝ) =
            (1 + B * (T : ℝ)) • (1 : Matrix nx nx ℝ) := by
        have hOne : (1 : Matrix nx nx ℝ) = (1 : ℝ) • (1 : Matrix nx nx ℝ) := (one_smul ℝ _).symm
        conv_lhs => rhs; rw [hOne]
        rw [← add_smul]
        congr 1
        dsimp only [B]
        ring
      have hLhs :
          1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t) =
            R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t) + 1 := add_comm _ _
      rw [hLhs]
      exact h1.trans_eq hRhs
    have hDet := hPsd.det_le_det hMatLe
    simpa [Matrix.det_smul, Fintype.card_fin] using hDet
  have hLogLe :
      Real.log (1 + R⁻¹ • ∑ t ∈ Finset.range T, Matrix.vecMulVec (φ t) (φ t)).det ≤
        (Fintype.card nx : ℝ) * Real.log (1 + B * (T : ℝ)) := by
    have h1 := Real.log_le_log hDetPos hDetLe
    rwa [Real.log_pow] at h1
  exact hBase.trans (mul_le_mul_of_nonneg_left hLogLe hCoeffNonneg)

end EllipticalPotentialAndRegret

end Papers.arxiv_2601_06100
