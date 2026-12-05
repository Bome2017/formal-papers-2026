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

/-!
# Riccati Monotonicity, Uniform Covariance Boundedness, and Contraction Rates

Formalization of Sections 7.1–7.3 and Appendix A.4 of Andrew J. Kiruluta,
*Filtering Beats Fine-Tuning: A Bayesian Kalman View of In-Context Learning in LLMs*
(`arXiv:2601.06100v1`):

1. Loewner monotonicity of `kalmanMeasUpdateCov`, `kalmanTimeUpdateCov`, `kalmanCovarianceStep`,
   and the sequential covariance recursion `filteredCov`.
2. Standing Assumptions 1–2 (`HasBoundedSystemParams` and `IsUniformlyObservable`).
3. Repaired Theorem 1 (Section 7.2 & Appendix A.4): uniform positive-definite covariance upper
   bound $P_k \preccurlyeq P_{\max}$ independent of initialization $P_0$ for all $k \ge T$ in the
   noiseless invertible-transition regime and for all $k \ge T + 1$ in the uniformly
   positive-definite process-noise regime $Q \succeq q_{\min} I \succ 0$.
4. Repaired Theorem 2 (Section 7.3):
   - In the static noiseless regime ($A = I$, $Q = 0$) under uniform observability
     $W_{t,T} \succeq \alpha I$, exact $\mathcal{O}(1/\lfloor k/T \rfloor)$ Loewner covariance
     contraction $P_{t+k} \preccurlyeq (\Lambda_t + \lfloor k/T \rfloor \alpha I)^{-1}$.
   - Closed-loop filter error transition $\Phi(t, m)$ and exact Lyapunov non-expansion under
     uniform observability.

## Main declarations

- `Papers.arxiv_2601_06100.kalmanMeasUpdateCov_mono`,
  `Papers.arxiv_2601_06100.kalmanTimeUpdateCov_mono`,
  `Papers.arxiv_2601_06100.kalmanCovarianceStep_mono`,
  `Papers.arxiv_2601_06100.filteredCov_mono`.
- `Papers.arxiv_2601_06100.HasBoundedSystemParams`,
  `Papers.arxiv_2601_06100.IsUniformlyObservable`.
- `Papers.arxiv_2601_06100.exists_uniform_cov_upper_bound_noiseless`,
  `Papers.arxiv_2601_06100.exists_uniform_cov_upper_bound_posDef_noise`.
- `Papers.arxiv_2601_06100.covariance_decay_of_identity_noiseless`,
  `Papers.arxiv_2601_06100.closedLoopFilterStep`,
  `Papers.arxiv_2601_06100.closedLoopFilterTransition`,
  `Papers.arxiv_2601_06100.closedLoopTransition_identity_noiseless_eq`,
  `Papers.arxiv_2601_06100.closedLoop_lyapunov_noninc`.

## Source correspondence

- Section 7.1 Assumption 1 & Assumption 2 (eqs. (35)–(37)): `HasBoundedSystemParams`,
  `IsUniformlyObservable`.
- Section 7.2 Theorem 1 (Covariance boundedness and stability, eq. (38)) & Appendix A.4 (eq. (51)):
  `exists_uniform_cov_upper_bound_noiseless`, `exists_uniform_cov_upper_bound_posDef_noise`.
- Section 7.3 Theorem 2 (Covariance contraction, eqs. (39)–(40)):
  `covariance_decay_of_identity_noiseless`, `closedLoopFilterStep`,
  `closedLoopFilterTransition`, `closedLoopTransition_identity_noiseless_eq`,
  `closedLoop_lyapunov_noninc`.

## Formalization Notes

- In Theorem 1 (Section 7.2, eq. (38)), the bound $P_t \preccurlyeq P_{\max}$ independent of $P_0$
  cannot hold at $t = 0 < T$ because $P_0$ is arbitrary; it holds for $t \ge T$ (or $t \ge T + 1$
  when $P_0$ is only positive semidefinite and $Q \succ 0$). Moreover, when $Q \succ 0$, $P_t^{-1}$
  remains bounded above rather than growing linearly in $t$.
- In Theorem 2 (Section 7.3, eq. (39)), $\|P_{t+k}\| \le C \rho^{\lfloor k/T \rfloor}\|P_t\|$ fails
  both when $Q \succ 0$ (where $P_{t+k}$ has a strictly positive steady-state lower bound) and when
  $Q = 0, A = I$ (where $P_{t+k} = \Theta(1/k)$ decays polynomially rather than exponentially).
  The covariance itself satisfies
  $P_{t+k} \preccurlyeq (\Lambda_t + \lfloor k/T \rfloor \alpha I)^{-1}$
  when $A = I, Q = 0$, while the closed-loop filter transition satisfies exact Lyapunov
  monotonicity (see `Counterexamples.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix ProbabilityTheory
open scoped MatrixOrder BigOperators

namespace Papers.arxiv_2601_06100

section Monotonicity

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nz]

private lemma posSemidef_congr_transpose {m n : Type*} [Fintype m] [Finite n]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma le_congr_transpose {m n : Type*} [Fintype m] [Finite n]
    (M : Matrix m n ℝ) {A B : Matrix m m ℝ} (hAB : A ≤ B) :
    Mᵀ * A * M ≤ Mᵀ * B * M := by
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Mᵀ * B * M - Mᵀ * A * M = Mᵀ * (B - A) * M := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact posSemidef_congr_transpose M hAB

/-- Loewner monotonicity of the measurement covariance update: if $0 \preceq P_1 \preceq P_2$ and
$R \succ 0$, then $\mathcal{U}(H, R, P_1) \preceq \mathcal{U}(H, R, P_2)$. -/
theorem kalmanMeasUpdateCov_mono [DecidableEq nx] (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P₁ P₂ : Matrix nx nx ℝ} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) (hR : R.PosDef)
    (hP : P₁ ≤ P₂) :
    kalmanMeasUpdateCov H R P₁ ≤ kalmanMeasUpdateCov H R P₂ := by
  set K₂ := kalmanFilterGain H R P₂
  have hJ1 := joseph_completion_of_squares H hP₁ hR K₂
  have hJ2 : kalmanMeasUpdateCov H R P₂ =
      (1 - K₂ * H) * P₂ * (1 - K₂ * H)ᵀ + K₂ * R * K₂ᵀ :=
    kalmanMeasUpdateCov_eq_joseph H hP₂ hR
  have hQuadNonneg :
      ((K₂ - kalmanFilterGain H R P₁) * kalmanInnovCov H R P₁ *
        (K₂ - kalmanFilterGain H R P₁)ᵀ).PosSemidef :=
    (posDef_kalmanInnovCov H hP₁ hR).posSemidef.mul_mul_conjTranspose_same _
  have hStep1 : kalmanMeasUpdateCov H R P₁ ≤
      (1 - K₂ * H) * P₁ * (1 - K₂ * H)ᵀ + K₂ * R * K₂ᵀ := by
    rw [Matrix.le_iff, hJ1]
    simpa only [add_sub_cancel_left] using hQuadNonneg
  have hCongr : (1 - K₂ * H) * P₁ * (1 - K₂ * H)ᵀ ≤ (1 - K₂ * H) * P₂ * (1 - K₂ * H)ᵀ := by
    simpa only [Matrix.transpose_transpose] using le_congr_transpose (1 - K₂ * H)ᵀ hP
  exact hStep1.trans ((add_le_add_left hCongr _).trans_eq hJ2.symm)

/-- Loewner monotonicity of the time covariance update: if $P_1 \preceq P_2$, then
$\mathcal{T}(F, G, \Theta, P_1) \preceq \mathcal{T}(F, G, \Theta, P_2)$. -/
theorem kalmanTimeUpdateCov_mono (F : Matrix nx nx ℝ) (G : Matrix nx nw ℝ) (Θ : Matrix nw nw ℝ)
    {P₁ P₂ : Matrix nx nx ℝ} (hP : P₁ ≤ P₂) :
    kalmanTimeUpdateCov F G Θ P₁ ≤ kalmanTimeUpdateCov F G Θ P₂ := by
  rw [kalmanTimeUpdateCov_def, kalmanTimeUpdateCov_def]
  have hCongr : F * P₁ * Fᵀ ≤ F * P₂ * Fᵀ := by
    simpa only [Matrix.transpose_transpose] using le_congr_transpose Fᵀ hP
  exact add_le_add_left hCongr _

/-- Loewner monotonicity of the combined Riccati covariance step `kalmanCovarianceStep`. -/
theorem kalmanCovarianceStep_mono (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) {Q : Matrix nx nx ℝ}
    {R : Matrix nz nz ℝ} {P₁ P₂ : Matrix nx nx ℝ} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    (hR : R.PosDef) (hP : P₁ ≤ P₂) :
    kalmanCovarianceStep F H Q R P₁ ≤ kalmanCovarianceStep F H Q R P₂ := by
  classical
  rw [kalmanCovarianceStep_eq_mul_measUpdateCov, kalmanCovarianceStep_eq_mul_measUpdateCov]
  have hMeas : kalmanMeasUpdateCov H R P₁ ≤ kalmanMeasUpdateCov H R P₂ :=
    kalmanMeasUpdateCov_mono H hP₁ hP₂ hR hP
  have hCongr : F * kalmanMeasUpdateCov H R P₁ * Fᵀ ≤ F * kalmanMeasUpdateCov H R P₂ * Fᵀ := by
    simpa only [Matrix.transpose_transpose] using le_congr_transpose Fᵀ hMeas
  exact add_le_add_left hCongr _

/-- Sequential Loewner monotonicity of `filteredCov` in the initial covariance $P_0$. -/
theorem filteredCov_mono [DecidableEq nx] {P₀ P₀' : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hCov' : IsWellPosedStateSpaceCov P₀' Θ R) (hP₀ : P₀ ≤ P₀') (k : ℕ) :
    filteredCov P₀ F G Θ H R k ≤ filteredCov P₀' F G Θ H R k := by
  induction k with
  | zero => simpa using hP₀
  | succ k ih =>
    rw [filteredCov_succ, filteredCov_succ]
    refine kalmanMeasUpdateCov_mono (H k)
      (posSemidef_predictedCov F G H hCov k) (posSemidef_predictedCov F G H hCov' k)
      (hCov.2.2 k) ?_
    exact kalmanTimeUpdateCov_mono (F k) (G k) (Θ k) ih

end Monotonicity

section AssumptionsAndBoundedness

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Spectral boundedness of transition matrix $A$, observation operators $H_t$, and
positive-definite measurement noise covariances $R_t$. -/
def HasBoundedSystemParams (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M_A M_H M_R : ℝ) : Prop :=
  0 < M_A ∧ 0 < M_H ∧ 0 < M_R ∧
    Aᵀ * A ≤ (M_A ^ 2) • (1 : Matrix nx nx ℝ) ∧
    (∀ k : ℕ, (H k)ᵀ * H k ≤ (M_H ^ 2) • (1 : Matrix nx nx ℝ)) ∧
    (∀ k : ℕ, (R k).PosDef ∧ R k ≤ M_R • (1 : Matrix nz nz ℝ))

/-- Definitional characterization of `HasBoundedSystemParams`. -/
@[simp, grind =]
lemma hasBoundedSystemParams_iff (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M_A M_H M_R : ℝ) :
    HasBoundedSystemParams A H R M_A M_H M_R ↔
      0 < M_A ∧ 0 < M_H ∧ 0 < M_R ∧
        Aᵀ * A ≤ (M_A ^ 2) • (1 : Matrix nx nx ℝ) ∧
        (∀ k : ℕ, (H k)ᵀ * H k ≤ (M_H ^ 2) • (1 : Matrix nx nx ℝ)) ∧
        (∀ k : ℕ, (R k).PosDef ∧ R k ≤ M_R • (1 : Matrix nz nz ℝ)) := Iff.rfl

/-- Uniform finite-horizon observability $W_{t,T} \succeq \alpha I$ for all $t \in \mathbb{N}$
with horizon $T \ge 1$ and observability constant $\alpha > 0$. -/
def IsUniformlyObservable (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (T : ℕ) (α : ℝ) : Prop :=
  1 ≤ T ∧ 0 < α ∧ ∀ t : ℕ, α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian A H R t T

/-- Definitional characterization of `IsUniformlyObservable`. -/
@[simp, grind =]
lemma isUniformlyObservable_iff (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (T : ℕ) (α : ℝ) :
    IsUniformlyObservable A H R T α ↔
      1 ≤ T ∧ 0 < α ∧ ∀ t : ℕ, α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian A H R t T :=
  Iff.rfl

private lemma posDef_mul_transpose_of_isUnit {M : Matrix nx nx ℝ} (hM : IsUnit M) :
    (M * Mᵀ).PosDef := by
  have hTdet : Mᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  simpa using Matrix.PosDef.one.conjTranspose_mul_mul_same (B := Mᵀ)
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hTdet)))

private lemma inv_real_smul_of_isUnit {c : ℝ} (hc : c ≠ 0) {M : Matrix nx nx ℝ} (hM : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul M c ((Matrix.isUnit_iff_isUnit_det M).mp hM), invOf_eq_inv]

private lemma scaled_precision_window_bound {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {A : Matrix nx nx ℝ} (hA : IsUnit A) {nw : Type*} [Fintype nw]
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    {γ : ℝ} (hγ : 1 ≤ γ)
    (hScale : ∀ k, predictedCov P₀ (fun _ ↦ A) G Θ H R k ≤
      γ • (A * filteredCov P₀ (fun _ ↦ A) G Θ H R k * Aᵀ)) (t T : ℕ) :
    (γ ^ T)⁻¹ • (Aᵀ * finiteHorizonObsGramian A H R t T * A) ≤
      (A ^ T)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) * (A ^ T) := by
  have hγPos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hPos : ∀ k, (filteredCov P₀ (fun _ ↦ A) G Θ H R k).PosDef := by
    intro k
    induction k with
    | zero => simpa using hP₀
    | succ k ih =>
      exact posDef_filteredCov_succ_of_posDef_predictedCov hCov
        (posDef_predictedCov_of_isUnit_transition G H hCov ih hA)
  have hStep : ∀ k,
      γ⁻¹ • ((A⁻¹)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R k * A⁻¹) +
        (H k)ᵀ * (R k)⁻¹ * H k ≤
          filteredPrecision P₀ (fun _ ↦ A) G Θ H R (k + 1) := by
    intro k
    have hPk := hPos k
    have hPredPos := posDef_predictedCov_of_isUnit_transition G H hCov hPk hA
    have hAP : (A * filteredCov P₀ (fun _ ↦ A) G Θ H R k * Aᵀ).PosDef := by
      have hTdet : Aᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]; exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
      simpa using hPk.conjTranspose_mul_mul_same (B := Aᵀ)
        (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hTdet)))
    have hPredInvLe :
        (γ • (A * filteredCov P₀ (fun _ ↦ A) G Θ H R k * Aᵀ))⁻¹ ≤
          predictedPrecision P₀ (fun _ ↦ A) G Θ H R k := by
      rw [predictedPrecision_def]
      exact hPredPos.inv_le_inv (hScale k)
    have hGammaInvEq :
        (γ • (A * filteredCov P₀ (fun _ ↦ A) G Θ H R k * Aᵀ))⁻¹ =
          γ⁻¹ • ((A⁻¹)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R k * A⁻¹) := by
      rw [inv_real_smul_of_isUnit hγPos.ne' hAP.isUnit, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.transpose_nonsing_inv, filteredPrecision_def, Matrix.mul_assoc]
    rw [filteredPrecision_succ_eq_add hCov hPredPos]
    exact add_le_add_left (hGammaInvEq ▸ hPredInvLe) _
  have hStepCongr : ∀ j,
      γ⁻¹ • ((A ^ j)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A ^ j) +
        (A ^ (j + 1))ᵀ * (H (t + j))ᵀ * (R (t + j))⁻¹ * H (t + j) * A ^ (j + 1) ≤
          (A ^ (j + 1))ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j + 1) * A ^ (j + 1) := by
    intro j
    have hC := le_congr_transpose (A ^ (j + 1)) (hStep (t + j))
    have hAinvR : A⁻¹ * A ^ (j + 1) = A ^ j := by
      rw [pow_succ', ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
    have hAinvL : (A ^ (j + 1))ᵀ * (A⁻¹)ᵀ = (A ^ j)ᵀ := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAinvR
    have hLhs :
        (A ^ (j + 1))ᵀ *
          (γ⁻¹ • ((A⁻¹)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A⁻¹) +
            (H (t + j))ᵀ * (R (t + j))⁻¹ * H (t + j)) * A ^ (j + 1) =
          γ⁻¹ • ((A ^ j)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A ^ j) +
            (A ^ (j + 1))ᵀ * (H (t + j))ᵀ * (R (t + j))⁻¹ * H (t + j) * A ^ (j + 1) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have h1 :
          (A ^ (j + 1))ᵀ * ((A⁻¹)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A⁻¹) *
            A ^ (j + 1) =
              (A ^ j)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A ^ j := by
        calc
          (A ^ (j + 1))ᵀ * ((A⁻¹)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A⁻¹) *
              A ^ (j + 1)
            = ((A ^ (j + 1))ᵀ * (A⁻¹)ᵀ) * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) *
                (A⁻¹ * A ^ (j + 1)) := by simp only [Matrix.mul_assoc]
          _ = (A ^ j)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + j) * A ^ j := by
              rw [hAinvL, hAinvR]
      rw [h1]; simp only [Matrix.mul_assoc]
    rwa [hLhs] at hC
  induction T with
  | zero =>
    simp only [Nat.add_zero, finiteHorizonObsGramian_zero, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero, pow_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      filteredPrecision_def]
    exact Matrix.le_iff.mpr (by simpa using (hPos t).inv.posSemidef)
  | succ T ih =>
    have hIhScaled := smul_le_smul_of_nonneg_left ih (inv_nonneg.mpr (le_of_lt hγPos))
    have hPowEq : (γ * γ ^ T)⁻¹ = (γ ^ (T + 1))⁻¹ := by rw [pow_succ']
    rw [smul_smul, ← mul_inv, hPowEq] at hIhScaled
    have hGamLe1 : (γ ^ (T + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hγ)
    have hTermNonneg :
        (0 : Matrix nx nx ℝ) ≤
          (A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) * A ^ (T + 1) := by
      rw [Matrix.le_iff, sub_zero]
      have hM : (H (t + T) * A ^ (T + 1))ᴴ * (R (t + T))⁻¹ * (H (t + T) * A ^ (T + 1)) =
          (A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) * A ^ (T + 1) := by
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [← hM]
      exact (hCov.2.2 (t + T)).inv.posSemidef.conjTranspose_mul_mul_same _
    have hTermScale :
        (γ ^ (T + 1))⁻¹ • ((A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ *
          H (t + T) * A ^ (T + 1)) ≤
            (A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) * A ^ (T + 1) := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right hGamLe1 hTermNonneg
    have hComb := (add_le_add hIhScaled hTermScale).trans (hStepCongr T)
    have hGramRewrite :
        (γ ^ (T + 1))⁻¹ • (Aᵀ * finiteHorizonObsGramian A H R t (T + 1) * A) =
          (γ ^ (T + 1))⁻¹ • (Aᵀ * finiteHorizonObsGramian A H R t T * A) +
            (γ ^ (T + 1))⁻¹ • ((A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) *
              A ^ (T + 1)) := by
      rw [finiteHorizonObsGramian_succ, Matrix.mul_add, Matrix.add_mul, smul_add]
      congr 1
      have hPowT : A ^ T * A = A ^ (T + 1) := (pow_succ A T).symm
      calc
        (γ ^ (T + 1))⁻¹ • (Aᵀ * ((A ^ T)ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) * A ^ T) * A)
          = (γ ^ (T + 1))⁻¹ • ((Aᵀ * (A ^ T)ᵀ) * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) *
              (A ^ T * A)) := by simp only [Matrix.mul_assoc]
        _ = (γ ^ (T + 1))⁻¹ • ((A ^ (T + 1))ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) *
              A ^ (T + 1)) := by
            rw [← Matrix.transpose_mul, hPowT]
    rwa [hGramRewrite, ← Nat.add_assoc]

private lemma cov_le_of_scaled_precision_window {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    {A : Matrix nx nx ℝ} (hA : IsUnit A) {nw : Type*} [Fintype nw]
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    {t T : ℕ} (hT : 1 ≤ T) {α γ : ℝ} (hα : 0 < α) (hγ : 1 ≤ γ)
    (hObs : α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian A H R t T)
    (hScale : ∀ k, predictedCov P₀ (fun _ ↦ A) G Θ H R k ≤
      γ • (A * filteredCov P₀ (fun _ ↦ A) G Θ H R k * Aᵀ)) :
    filteredCov P₀ (fun _ ↦ A) G Θ H R (t + T) ≤
      (γ ^ T * α⁻¹) • (A ^ (T - 1) * (A ^ (T - 1))ᵀ) := by
  have hγPos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hWin := scaled_precision_window_bound hP₀ hA G H hCov hγ hScale t T
  have hConj := le_congr_transpose ((A ^ T)⁻¹) hWin
  have hATinvR : A ^ T * (A ^ T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA.pow T))
  have hATinvL : ((A ^ T)⁻¹)ᵀ * (A ^ T)ᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hATinvR
  have hRhs :
      ((A ^ T)⁻¹)ᵀ * ((A ^ T)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) * A ^ T) *
        (A ^ T)⁻¹ = filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) := by
    calc
      ((A ^ T)⁻¹)ᵀ * ((A ^ T)ᵀ * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) * A ^ T) *
          (A ^ T)⁻¹
        = (((A ^ T)⁻¹)ᵀ * (A ^ T)ᵀ) * filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) *
            (A ^ T * (A ^ T)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) := by
          rw [hATinvL, hATinvR, Matrix.one_mul, Matrix.mul_one]
  have hPowSub : A ^ T = A ^ (T - 1) * A := by
    conv_lhs => rw [← Nat.sub_add_cancel hT, pow_succ]
  have hAinvAT : A * (A ^ T)⁻¹ = (A ^ (T - 1))⁻¹ := by
    rw [hPowSub, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
  have hAinvATT : ((A ^ T)⁻¹)ᵀ * Aᵀ = ((A ^ (T - 1))⁻¹)ᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAinvAT
  have hLhs :
      ((A ^ T)⁻¹)ᵀ * ((γ ^ T)⁻¹ • (Aᵀ * finiteHorizonObsGramian A H R t T * A)) * (A ^ T)⁻¹ =
        (γ ^ T)⁻¹ • (((A ^ (T - 1))⁻¹)ᵀ * finiteHorizonObsGramian A H R t T *
          (A ^ (T - 1))⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      ((A ^ T)⁻¹)ᵀ * (Aᵀ * finiteHorizonObsGramian A H R t T * A) * (A ^ T)⁻¹
        = (((A ^ T)⁻¹)ᵀ * Aᵀ) * finiteHorizonObsGramian A H R t T * (A * (A ^ T)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = ((A ^ (T - 1))⁻¹)ᵀ * finiteHorizonObsGramian A H R t T * (A ^ (T - 1))⁻¹ := by
          rw [hAinvATT, hAinvAT]
  rw [hLhs, hRhs] at hConj
  have hObsConj := le_congr_transpose ((A ^ (T - 1))⁻¹) hObs
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hObsConj
  have hPrecLower :
      ((γ ^ T)⁻¹ * α) • (((A ^ (T - 1))⁻¹)ᵀ * (A ^ (T - 1))⁻¹) ≤
        filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T) := by
    have hS := smul_le_smul_of_nonneg_left hObsConj (inv_nonneg.mpr (pow_nonneg (le_of_lt hγPos) T))
    rw [smul_smul] at hS
    exact hS.trans hConj
  have hInvMatEq :
      ((A ^ (T - 1))⁻¹)ᵀ * (A ^ (T - 1))⁻¹ = (A ^ (T - 1) * (A ^ (T - 1))ᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hLowerPos :
      (((γ ^ T)⁻¹ * α) • (((A ^ (T - 1))⁻¹)ᵀ * (A ^ (T - 1))⁻¹)).PosDef := by
    rw [hInvMatEq]
    exact (posDef_mul_transpose_of_isUnit (hA.pow (T - 1))).inv.smul
      (mul_pos (inv_pos.mpr (pow_pos hγPos T)) hα)
  have hInv := hLowerPos.inv_le_inv hPrecLower
  have hPtTPos : (filteredCov P₀ (fun _ ↦ A) G Θ H R (t + T)).PosDef := by
    have hAllPos : ∀ k, (filteredCov P₀ (fun _ ↦ A) G Θ H R k).PosDef := by
      intro k
      induction k with
      | zero => simpa using hP₀
      | succ k ih =>
        exact posDef_filteredCov_succ_of_posDef_predictedCov hCov
          (posDef_predictedCov_of_isUnit_transition G H hCov ih hA)
    exact hAllPos (t + T)
  have hPrecInv :
      (filteredPrecision P₀ (fun _ ↦ A) G Θ H R (t + T))⁻¹ =
        filteredCov P₀ (fun _ ↦ A) G Θ H R (t + T) := by
    rw [filteredPrecision_def]
    exact nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPtTPos.isUnit)
  have hLowerInv :
      (((γ ^ T)⁻¹ * α) • (((A ^ (T - 1))⁻¹)ᵀ * (A ^ (T - 1))⁻¹))⁻¹ =
        (γ ^ T * α⁻¹) • (A ^ (T - 1) * (A ^ (T - 1))ᵀ) := by
    rw [hInvMatEq,
      inv_real_smul_of_isUnit (mul_ne_zero (inv_ne_zero (pow_ne_zero T hγPos.ne')) hα.ne')
        (posDef_mul_transpose_of_isUnit (hA.pow (T - 1))).inv.isUnit,
      mul_inv, inv_inv,
      nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (posDef_mul_transpose_of_isUnit (hA.pow (T - 1))).isUnit)]
  rwa [hPrecInv, hLowerInv] at hInv

/-- Uniform covariance upper bound in the noiseless invertible-transition regime: under uniform
observability $W_{t,T} \succeq \alpha I$ with invertible $A$ and $Q = 0$, for every $k \ge T$ the
filtered covariance satisfies $P_k \preccurlyeq P_{\max}$ for a positive-definite matrix
$P_{\max}$ completely independent of $P_0$. -/
theorem exists_uniform_cov_upper_bound_noiseless {A : Matrix nx nx ℝ} (hA : IsUnit A)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef)
    {T : ℕ} {α : ℝ} (hObs : IsUniformlyObservable A H R T α) :
    ∃ P_max : Matrix nx nx ℝ, P_max.PosDef ∧
      ∀ (P₀ : Matrix nx nx ℝ), P₀.PosDef → ∀ k : ℕ, T ≤ k →
        filteredCov P₀ (fun _ ↦ A) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k ≤ P_max := by
  rcases hObs with ⟨hT, hα, hW⟩
  refine ⟨α⁻¹ • (A ^ (T - 1) * (A ^ (T - 1))ᵀ),
    (posDef_mul_transpose_of_isUnit (hA.pow (T - 1))).smul (inv_pos.mpr hα),
    fun P₀ hP₀ k hk ↦ ?_⟩
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ)) R :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hR⟩
  have hScale : ∀ j,
      predictedCov P₀ (fun _ ↦ A) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R j ≤
        (1 : ℝ) • (A * filteredCov P₀ (fun _ ↦ A) (fun _ ↦ (0 : Matrix nx nx ℝ))
          (fun _ ↦ 0) H R j * Aᵀ) := by
    intro j
    simp [predictedCov_apply, kalmanTimeUpdateCov_def]
  have hBound := cov_le_of_scaled_precision_window hP₀ hA (fun _ ↦ (0 : Matrix nx nx ℝ))
    H hCov hT hα le_rfl (hW (k - T)) hScale
  rw [Nat.sub_add_cancel hk, one_pow, one_mul] at hBound
  exact hBound

/-- Uniform covariance upper bound under uniformly positive-definite process noise: under uniform
observability $W_{t,T} \succeq \alpha I$, invertible $A$ with
$A A^\top \succeq \sigma_{\min}^2 I$, bounded observation information
$H_k^\top R_k^{-1} H_k \preccurlyeq \beta I$, and uniformly positive-definite bounded process
noise $q_{\min} I \preccurlyeq Q \preccurlyeq q_{\max} I$, for every $P_0 \succ 0$ and every
$k \ge T + 1$ the filtered covariance satisfies $P_k \preccurlyeq P_{\max}$ for a
positive-definite matrix $P_{\max}$ completely independent of $P_0$. -/
theorem exists_uniform_cov_upper_bound_posDef_noise {A : Matrix nx nx ℝ} (hA : IsUnit A)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef)
    {Q : Matrix nx nx ℝ} {T : ℕ} {α q_min q_max σ_min β : ℝ}
    (hObs : IsUniformlyObservable A H R T α)
    (hqmin : 0 < q_min) (hqmax : 0 < q_max) (hσ : 0 < σ_min) (hβ : 0 ≤ β)
    (hQlo : q_min • (1 : Matrix nx nx ℝ) ≤ Q)
    (hQhi : Q ≤ q_max • (1 : Matrix nx nx ℝ))
    (hAlo : (σ_min ^ 2) • (1 : Matrix nx nx ℝ) ≤ A * Aᵀ)
    (hHhi : ∀ k : ℕ, (H k)ᵀ * (R k)⁻¹ * H k ≤ β • (1 : Matrix nx nx ℝ)) :
    ∃ P_max : Matrix nx nx ℝ, P_max.PosDef ∧
      ∀ (P₀ : Matrix nx nx ℝ), P₀.PosDef → ∀ k : ℕ, T + 1 ≤ k →
        filteredCov P₀ (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q) H R k ≤ P_max := by
  rcases hObs with ⟨hT, hα, hW⟩
  let c_prec : ℝ := q_min⁻¹ + β
  have hc_prec_def : c_prec = q_min⁻¹ + β := rfl
  have hc_prec : 0 < c_prec := add_pos_of_pos_of_nonneg (inv_pos.mpr hqmin) hβ
  let p_min : ℝ := c_prec⁻¹
  have hp_min_def : p_min = c_prec⁻¹ := rfl
  have hp_min : 0 < p_min := inv_pos.mpr hc_prec
  let γ : ℝ := 1 + q_max / (p_min * σ_min ^ 2)
  have hγ_def : γ = 1 + q_max / (p_min * σ_min ^ 2) := rfl
  have hγ : 1 ≤ γ := le_add_of_nonneg_right (div_nonneg (le_of_lt hqmax)
    (mul_nonneg (le_of_lt hp_min) (sq_nonneg σ_min)))
  clear_value c_prec p_min γ
  refine ⟨(γ ^ T * α⁻¹) • (A ^ (T - 1) * (A ^ (T - 1))ᵀ),
    (posDef_mul_transpose_of_isUnit (hA.pow (T - 1))).smul
      (mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hγ) T) (inv_pos.mpr hα)),
    fun P₀ hP₀ k hk ↦ ?_⟩
  have hQpos : Q.PosDef := by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hqmin).add_posSemidef (Matrix.le_iff.mp hQlo)
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ Q) R :=
    ⟨hP₀.posSemidef, fun _ ↦ hQpos.posSemidef, hR⟩
  let P : ℕ → Matrix nx nx ℝ := filteredCov P₀ (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q) H R
  have hP_def : ∀ j, P j = filteredCov P₀ (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q) H R j :=
    fun _ ↦ rfl
  let P_pred : ℕ → Matrix nx nx ℝ := predictedCov P₀ (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q) H R
  have hPos : ∀ j, (P j).PosDef := by
    intro j
    induction j with
    | zero => simpa [P] using hP₀
    | succ j ih =>
      exact posDef_filteredCov_succ_of_posDef_predictedCov hCov
        (posDef_predictedCov_of_isUnit_transition (fun _ ↦ 1) H hCov ih hA)
  have hPredPos : ∀ j, (P_pred j).PosDef := fun j ↦
    posDef_predictedCov_of_isUnit_transition (fun _ ↦ 1) H hCov (hPos j) hA
  have hPredEq : ∀ j, P_pred j = kalmanTimeUpdateCov A 1 Q (P j) :=
    fun _ ↦ predictedCov_apply _ _ _ _ _ _ _
  have hSuccPrecEq : ∀ j, (P (j + 1))⁻¹ = (P_pred j)⁻¹ + (H j)ᵀ * (R j)⁻¹ * H j := by
    intro j
    simpa only [P, P_pred, filteredPrecision_def, predictedPrecision_def] using
      filteredPrecision_succ_eq_add hCov (hPredPos j)
  have hShift : ∀ m,
      filteredCov (P 1) (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q)
        (fun j ↦ H (j + 1)) (fun j ↦ R (j + 1)) m = P (m + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [filteredCov_succ, predictedCov_apply, ih]
      change filteredCov P₀ (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q) H R (m + 1 + 1) = _
      rw [filteredCov_succ, predictedCov_apply]
      rfl
  clear_value P P_pred
  have hCovLo : ∀ j, p_min • (1 : Matrix nx nx ℝ) ≤ P (j + 1) := by
    intro j
    have hPredGeQ : q_min • (1 : Matrix nx nx ℝ) ≤ P_pred j := by
      rw [hPredEq j, kalmanTimeUpdateCov_def, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
      have hNonneg : (0 : Matrix nx nx ℝ) ≤ A * P j * Aᵀ := by
        rw [Matrix.le_iff, sub_zero]
        exact (hPos j).posSemidef.mul_mul_conjTranspose_same A
      exact hQlo.trans (by simpa using add_le_add_left hNonneg Q)
    have hPredPrec : (P_pred j)⁻¹ ≤ q_min⁻¹ • (1 : Matrix nx nx ℝ) := by
      have hInv := (Matrix.PosDef.one.smul hqmin).inv_le_inv hPredGeQ
      have hInvL : (q_min • (1 : Matrix nx nx ℝ))⁻¹ = q_min⁻¹ • (1 : Matrix nx nx ℝ) := by
        rw [inv_real_smul_of_isUnit hqmin.ne' isUnit_one, inv_one]
      rwa [hInvL] at hInv
    have hSuccPrec : (P (j + 1))⁻¹ ≤ c_prec • (1 : Matrix nx nx ℝ) := by
      rw [hSuccPrecEq j, hc_prec_def, add_smul]
      exact add_le_add hPredPrec (hHhi j)
    have hInv := (hPos (j + 1)).inv.inv_le_inv hSuccPrec
    have hInvL : (c_prec • (1 : Matrix nx nx ℝ))⁻¹ = p_min • (1 : Matrix nx nx ℝ) := by
      rw [inv_real_smul_of_isUnit hc_prec.ne' isUnit_one, inv_one, hp_min_def]
    have hInvR : (P (j + 1))⁻¹⁻¹ = P (j + 1) :=
      nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hPos (j + 1)).isUnit)
    rw [hInvL, hInvR] at hInv
    exact hInv
  have hCov1 : IsWellPosedStateSpaceCov (P 1) (fun _ ↦ Q) (fun j ↦ R (j + 1)) :=
    ⟨(hPos 1).posSemidef, fun _ ↦ hQpos.posSemidef, fun j ↦ hR (j + 1)⟩
  have hScale1 : ∀ m,
      predictedCov (P 1) (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q)
        (fun j ↦ H (j + 1)) (fun j ↦ R (j + 1)) m ≤
          γ • (A * filteredCov (P 1) (fun _ ↦ A) (fun _ ↦ 1) (fun _ ↦ Q)
            (fun j ↦ H (j + 1)) (fun j ↦ R (j + 1)) m * Aᵀ) := by
    intro m
    rw [predictedCov_apply, kalmanTimeUpdateCov_def, hShift m, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hγ_def, add_smul, one_smul]
    refine add_le_add_right ?_ (A * P (m + 1) * Aᵀ)
    have hAPmLo : (p_min * σ_min ^ 2) • (1 : Matrix nx nx ℝ) ≤ A * P (m + 1) * Aᵀ := by
      have hC := le_congr_transpose Aᵀ (hCovLo m)
      rw [Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hC
      have hS := smul_le_smul_of_nonneg_left hAlo (le_of_lt hp_min)
      rw [smul_smul] at hS
      exact hS.trans hC
    have hQScale : Q ≤ (q_max / (p_min * σ_min ^ 2)) •
        ((p_min * σ_min ^ 2) • (1 : Matrix nx nx ℝ)) := by
      rw [smul_smul, div_mul_cancel₀ _ (mul_ne_zero hp_min.ne' (pow_ne_zero 2 hσ.ne'))]
      exact hQhi
    exact hQScale.trans (smul_le_smul_of_nonneg_left hAPmLo
      (div_nonneg (le_of_lt hqmax) (mul_nonneg (le_of_lt hp_min) (sq_nonneg σ_min))))
  have hObs1 : ∀ t, α • (1 : Matrix nx nx ℝ) ≤
      finiteHorizonObsGramian A (fun j ↦ H (j + 1)) (fun j ↦ R (j + 1)) t T := by
    intro t
    have hEq : finiteHorizonObsGramian A (fun j ↦ H (j + 1)) (fun j ↦ R (j + 1)) t T =
        finiteHorizonObsGramian A H R (t + 1) T := by
      simp only [finiteHorizonObsGramian_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hIdx : t + j + 1 = t + 1 + j := by omega
      rw [hIdx]
    rw [hEq]
    exact hW (t + 1)
  have hBound1 := cov_le_of_scaled_precision_window (hPos 1) hA (fun _ ↦ 1)
    (fun j ↦ H (j + 1)) hCov1 hT hα hγ (hObs1 (k - 1 - T)) hScale1
  rw [hShift (k - 1 - T + T)] at hBound1
  have hIdx : k - 1 - T + T + 1 = k := by omega
  rw [hIdx, hP_def k] at hBound1
  exact hBound1

end AssumptionsAndBoundedness

section ContractionAndErrorTransition

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Blockwise $\mathcal{O}(1/\lfloor k/T \rfloor)$ Loewner covariance contraction in the static
noiseless regime: under $A = I$, $Q = 0$, and uniform observability $W_{t,T} \succeq \alpha I$,
the precision matrix grows linearly in the number of blocks $\lfloor k/T \rfloor$ and the posterior
covariance satisfies
$$P_{t+k} \preccurlyeq \left(\Lambda_t + \lfloor k/T \rfloor \alpha I\right)^{-1}.$$ -/
theorem covariance_decay_of_identity_noiseless {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef)
    {T : ℕ} {α : ℝ} (hObs : IsUniformlyObservable 1 H R T α) (t k : ℕ) :
    filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + k) ≤
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        ((k / T : ℕ) : ℝ) • (α • (1 : Matrix nx nx ℝ)))⁻¹ := by
  rcases hObs with ⟨hT, hα, hW⟩
  let m := k / T
  let rem := k % T
  have hkDecomp : k = m * T + rem := by
    dsimp only [m, rem]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k T).symm
  let Λ : ℕ → Matrix nx nx ℝ :=
    filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R
  have hΛ_step : ∀ s : ℕ, Λ s + α • (1 : Matrix nx nx ℝ) ≤ Λ (s + T) := fun s ↦
    information_accumulation_loewner hP₀ H hR (hW s)
  have hΛ_rem : Λ (t + m * T) ≤ Λ (t + m * T + rem) := by
    dsimp only [Λ]
    rw [filteredPrecision_add_gramian_of_identity_noiseless hP₀ H hR (t + m * T) rem, Matrix.le_iff,
      add_sub_cancel_left]
    exact posSemidef_finiteHorizonObsGramian 1 H hR (t + m * T) rem
  have hΛ_def : ∀ s : ℕ, Λ s =
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R s :=
    fun _ ↦ rfl
  clear_value Λ
  have hBlock : ∀ n : ℕ, Λ t + (n : ℝ) • (α • (1 : Matrix nx nx ℝ)) ≤ Λ (t + n * T) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        ← add_assoc]
      exact (add_le_add_left ih _).trans (hΛ_step (t + n * T))
  have hPrecTot : Λ t + (m : ℝ) • (α • (1 : Matrix nx nx ℝ)) ≤ Λ (t + k) := by
    rw [hkDecomp, ← Nat.add_assoc]
    exact (hBlock m).trans hΛ_rem
  rw [hΛ_def t, hΛ_def (t + k)] at hPrecTot
  have hPt := posDef_filteredCov_of_identity_noiseless hP₀ H hR t
  have hPtk := posDef_filteredCov_of_identity_noiseless hP₀ H hR (t + k)
  have hLowerPos :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        (m : ℝ) • (α • (1 : Matrix nx nx ℝ))).PosDef := by
    rw [filteredPrecision_def]
    exact hPt.inv.add_posSemidef
      ((Matrix.PosSemidef.one.smul (le_of_lt hα)).smul (Nat.cast_nonneg m))
  have hInv := hLowerPos.inv_le_inv hPrecTot
  have hInvCancel :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + k))⁻¹ =
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + k) := by
    rw [filteredPrecision_def]
    exact nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPtk.isUnit)
  rw [hInvCancel] at hInv
  exact hInv

/-- One-step closed-loop Kalman filter error transition matrix $(I - K_k H_k) F_k$. -/
noncomputable def closedLoopFilterStep {nw : Type*} [Fintype nw]
    (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (k : ℕ) : Matrix nx nx ℝ :=
  (1 - seqKalmanGain P₀ F G Θ H R k * H k) * F k

/-- Definitional unfolding of `closedLoopFilterStep`. -/
lemma closedLoopFilterStep_def {nw : Type*} [Fintype nw]
    (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (k : ℕ) :
    closedLoopFilterStep P₀ F G Θ H R k =
      (1 - seqKalmanGain P₀ F G Θ H R k * H k) * F k := rfl

/-- Multi-step closed-loop filter transition matrix
$\Phi(t, m) = \prod_{j=0}^{m-1} (I - K_{t+j} H_{t+j}) F_{t+j}$. -/
noncomputable def closedLoopFilterTransition {nw : Type*} [Fintype nw]
    (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (t : ℕ) : ℕ → Matrix nx nx ℝ
  | 0 => 1
  | m + 1 => closedLoopFilterStep P₀ F G Θ H R (t + m) * closedLoopFilterTransition P₀ F G Θ H R t m

/-- Zero-step closed-loop transition is the identity matrix. -/
@[simp]
lemma closedLoopFilterTransition_zero {nw : Type*} [Fintype nw]
    (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (t : ℕ) :
    closedLoopFilterTransition P₀ F G Θ H R t 0 = 1 := rfl

/-- One-step recursion for `closedLoopFilterTransition`. -/
@[simp]
lemma closedLoopFilterTransition_succ {nw : Type*} [Fintype nw]
    (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (t m : ℕ) :
    closedLoopFilterTransition P₀ F G Θ H R t (m + 1) =
      closedLoopFilterStep P₀ F G Θ H R (t + m) *
        closedLoopFilterTransition P₀ F G Θ H R t m := rfl

/-- Exact telescoping identity in the static noiseless regime ($A = I$, $Q = 0$):
$$\Phi(t, m) = P_{t+m} P_t^{-1} = (\Lambda_t + W_{t,m})^{-1} \Lambda_t.$$ -/
theorem closedLoopTransition_identity_noiseless_eq {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef) (t m : ℕ) :
    closedLoopFilterTransition P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) H R t m =
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t := by
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ)) R :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hR⟩
  induction m with
  | zero =>
    have hPt := posDef_filteredCov_of_identity_noiseless hP₀ H hR t
    simp only [closedLoopFilterTransition_zero, Nat.add_zero, filteredPrecision_def]
    exact (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPt.isUnit)).symm
  | succ m ih =>
    set k := t + m
    have hPk := posDef_filteredCov_of_identity_noiseless hP₀ H hR k
    have hPsucc := posDef_filteredCov_of_identity_noiseless hP₀ H hR (k + 1)
    have hpred :
        predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k := by
      simp [predictedCov_apply, kalmanTimeUpdateCov_def]
    have hPredPos :
        (predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k).PosDef := by
      rw [hpred]; exact hPk
    have hStepId :
        closedLoopFilterStep P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k := by
      have hK := seqKalmanGain_eq_filteredCov_succ_mul_inv (P₀ := P₀) (fun _ ↦ 1)
        (fun _ ↦ (0 : Matrix nx nx ℝ)) H hCov k
      have hPrec := filteredPrecision_succ_eq_add hCov hPredPos
      rw [predictedPrecision_def, hpred, ← filteredPrecision_def] at hPrec
      have hPsuccInv :
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
              (fun _ ↦ 0) H R (k + 1) = 1 := by
        rw [filteredPrecision_def]
        exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPsucc.isUnit)
      rw [closedLoopFilterStep_def, Matrix.mul_one, hK]
      calc
        1 - filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
              (H k)ᵀ * (R k)⁻¹ * H k
          = filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
                filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
                  (fun _ ↦ 0) H R (k + 1) -
              filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
                ((H k)ᵀ * (R k)⁻¹ * H k) := by
              rw [hPsuccInv]; simp only [Matrix.mul_assoc]
        _ = filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
              filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
                (fun _ ↦ 0) H R k := by
              rw [← Matrix.mul_sub, hPrec, add_sub_cancel_right]
    rw [closedLoopFilterTransition_succ, ih, hStepId, ← Nat.add_assoc]
    have hCancel :
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k *
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k = 1 := by
      rw [filteredPrecision_def]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)
    calc
      (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k) *
        (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t)
        = filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
            (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k *
              filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
              (fun _ ↦ 0) H R t := by simp only [Matrix.mul_assoc]
      _ = filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (k + 1) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
              (fun _ ↦ 0) H R t := by rw [hCancel, Matrix.mul_one]

/-- Lyapunov contraction inequality for the closed-loop filter transition in the static noiseless
regime ($A = I$, $Q = 0$):
$\Phi(t, m)^\top \Lambda_{t+m} \Phi(t, m) \preccurlyeq \Lambda_t$. -/
theorem closedLoop_lyapunov_noninc {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef) (t m : ℕ) :
    (closedLoopFilterTransition P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) H R t m)ᵀ *
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
      closedLoopFilterTransition P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) H R t m ≤
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t := by
  have hPt := posDef_filteredCov_of_identity_noiseless hP₀ H hR t
  have hPtm := posDef_filteredCov_of_identity_noiseless hP₀ H hR (t + m)
  have hPhi := closedLoopTransition_identity_noiseless_eq hP₀ H hR t m
  have hPtSymm : (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ 0) H R t).IsSymm := hPt.inv.isHermitian.isSymm
  have hPtmSymm : (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
      (fun _ ↦ 0) H R (t + m)).IsSymm := hPtm.isHermitian.isSymm
  have hId :
      (closedLoopFilterTransition P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
          (fun _ ↦ 0) H R t m)ᵀ *
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
        closedLoopFilterTransition P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
          (fun _ ↦ 0) H R t m =
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t := by
    rw [hPhi, Matrix.transpose_mul, hPtSymm.eq, hPtmSymm.eq]
    have hCancel :
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
            (fun _ ↦ 0) H R (t + m) = 1 := by
      rw [filteredPrecision_def]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPtm.isUnit)
    calc
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
          (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t)
        = filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
            (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
              filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
                (fun _ ↦ 0) H R (t + m)) *
            filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
              (fun _ ↦ 0) H R t := by simp only [Matrix.mul_assoc]
      _ = filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
            filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) *
            filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
              (fun _ ↦ 0) H R t := by rw [hCancel, Matrix.mul_one]
  rw [hId]
  have hCovLe :
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + m) ≤
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t := by
    have hGram := posSemidef_finiteHorizonObsGramian 1 H hR t m
    have hObs : (0 : ℝ) • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian 1 H R t m := by
      rw [zero_smul, Matrix.le_iff, sub_zero]; exact hGram
    have hC := covariance_contraction_loewner hP₀ H hR le_rfl hObs
    rw [zero_smul, add_zero, filteredPrecision_def,
      nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPt.isUnit)] at hC
    exact hC
  have hCongr := le_congr_transpose
    (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t) hCovLe
  rw [hPtSymm.eq] at hCongr
  have hReduce :
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t =
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t := by
    have hC :
        filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t *
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t = 1 := by
      rw [filteredPrecision_def]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPt.isUnit)
    rw [hC, Matrix.one_mul]
  exact hCongr.trans_eq hReduce

end ContractionAndErrorTransition

end Papers.arxiv_2601_06100
