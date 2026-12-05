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

public import Papers.arxiv_2601_06100.RiccatiStability
public import Papers.arxiv_2601_06100.RecursiveLeastSquares

/-!
# Joint Non-Vacuity Witness and Counterexamples to Unrepaired Claims

1. **Joint Non-Vacuity Witness (`joint_standing_assumptions_nonvacuous_2d`)**:
   Constructs an explicit non-diagonal 2D (`Fin 2` state, `Fin 1` observation) linear dynamical
   system with shear transition matrix
   $$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad
     H_t = \begin{pmatrix} 1 & 0 \end{pmatrix}, \qquad R_t = (1),$$
   proving that `HasBoundedSystemParams A H R 2 1 1` (Standing Assumption 1) and
   `IsUniformlyObservable A H R 2 (1 / 4)` (Standing Assumption 2) hold **jointly** on a
   non-degenerate partially observed system.
2. **Compiling Counterexamples to Unrepaired Source Claims (`README.md#formalization-notes`)**:
   - `counterexample_info_accumulation_general_AQ`: Section 4.4 eqs. (22)–(24) fails when
     $Q \succ 0$ ($\Lambda_1 = \frac{5}{3} I < 3 I = \Lambda_0 + \alpha I$).
   - `counterexample_thm1_at_time_zero`: Section 7.2 Theorem 1 eq. (38) cannot hold at $t = 0 < T$
     with $P_{\max}$ independent of $P_0$.
   - `counterexample_thm1_linear_precision_growth`: Section 7.2 Theorem 1's proof sketch claim
     that $P_t^{-1}$ grows linearly in $t$ fails when $Q = I \succ 0$ ($P_k^{-1} \le 2 I$ for all
     $k \ge 1$).
   - `counterexample_thm2_exponential_contraction_posDef_Q`: Section 7.3 Theorem 2 eqs. (39)–(40)
     fails when $Q = I \succ 0$ ($P_k \ge \frac{1}{2} I$ for all $k$).
   - `counterexample_thm2_exponential_contraction_static_noiseless`: Section 7.3 Theorem 2
     eqs. (39)–(40) fails even when $A = I, Q = 0$ ($P_k = \frac{1}{1+k} I$ decays as
     $\Theta(1/k)$, not exponentially).
   - `counterexample_thm4_small_noise_curvature_factor`: Section 7.5 Theorem 4 eq. (42) omits the
     inverse curvature factor $(H_t P_0 H_t^\top)^{-1}$ in the small-noise limit $R_t = \epsilon I$
     ($\epsilon \to 0$).
   - `counterexample_appA2_summable_features`: Appendix A.2 eq. (48) fails when
     $\sum_{t=0}^\infty \phi_t \phi_t^\top \succ 0$ is finite ($\phi_t = 2^{-t}$,
     $P_k \ge \frac{3}{7} I$).
   - `counterexample_appA3_pathwise_vs_expected_regret`: Appendix A.3 eqs. (49)–(50) cannot hold
     pathwise without taking expectation over Gaussian observation noise.

## Main declarations

- `Papers.arxiv_2601_06100.joint_standing_assumptions_nonvacuous_2d`.
- `Papers.arxiv_2601_06100.counterexample_info_accumulation_general_AQ`,
  `Papers.arxiv_2601_06100.counterexample_thm1_at_time_zero`,
  `Papers.arxiv_2601_06100.counterexample_thm1_linear_precision_growth`,
  `Papers.arxiv_2601_06100.counterexample_thm2_exponential_contraction_posDef_Q`,
  `Papers.arxiv_2601_06100.counterexample_thm2_exponential_contraction_static_noiseless`,
  `Papers.arxiv_2601_06100.counterexample_thm4_small_noise_curvature_factor`,
  `Papers.arxiv_2601_06100.counterexample_appA2_summable_features`,
  `Papers.arxiv_2601_06100.counterexample_appA3_pathwise_vs_expected_regret`.

## Source correspondence

- Joint non-vacuity of Section 7.1 Assumptions 1–2 (eqs. (35)–(37)):
  `joint_standing_assumptions_nonvacuous_2d`.
- Errata counterexamples: see `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix ProbabilityTheory Filter Topology
open scoped MatrixOrder BigOperators

namespace Papers.arxiv_2601_06100

section NonVacuityWitness

/-- Non-diagonal 2D shear state-transition matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
for the joint non-vacuity witness. -/
def witnessA2D : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 1]

/-- Rank-1 partial observation matrix $\begin{pmatrix} 1 & 0 \end{pmatrix}$ for the 2D joint
non-vacuity witness. -/
def witnessH2D : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 0]

/-- Unit $1 \times 1$ observation noise covariance $(1)$ for the 2D joint non-vacuity witness. -/
def witnessR1D : Matrix (Fin 1) (Fin 1) ℝ :=
  1

private lemma posSemidef_fin2_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M 0 1 = M 1 0) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1)
    (hDet : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hSymm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, hSymm]
    have hId :
        (M 0 0 + M 1 1) * (x 0 * (M 0 0 * x 0 + M 1 0 * x 1) +
            x 1 * (M 1 0 * x 0 + M 1 1 * x 1)) =
          (M 0 0 * x 0 + M 1 0 * x 1) ^ 2 +
            (M 0 0 * M 1 1 - M 1 0 ^ 2) * x 1 ^ 2 +
            (M 1 1 * x 1 + M 1 0 * x 0) ^ 2 +
            (M 0 0 * M 1 1 - M 1 0 ^ 2) * x 0 ^ 2 := by ring
    by_cases hTr : M 0 0 + M 1 1 = 0
    · have h00_zero : M 0 0 = 0 := by linarith
      have h11_zero : M 1 1 = 0 := by linarith
      rw [h00_zero, h11_zero] at hDet
      have h01_zero : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1)]
      have h10_zero : M 1 0 = 0 := by linarith
      simp [h00_zero, h10_zero, h11_zero]
    · have hTrPos : 0 < M 0 0 + M 1 1 :=
        lt_of_le_of_ne (add_nonneg h00 h11) (Ne.symm hTr)
      rw [← hSymm] at hId
      have hRhsNonneg :
          0 ≤ (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 +
            (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 +
            (M 1 1 * x 1 + M 0 1 * x 0) ^ 2 +
            (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 0 ^ 2 := by
        nlinarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1),
          sq_nonneg (M 1 1 * x 1 + M 0 1 * x 0), sq_nonneg (x 0), sq_nonneg (x 1)]
      have hProd :
          0 ≤ (M 0 0 + M 1 1) * (x 0 * (M 0 0 * x 0 + M 0 1 * x 1) +
            x 1 * (M 0 1 * x 0 + M 1 1 * x 1)) := hId.symm ▸ hRhsNonneg
      have hQuad : 0 ≤ x 0 * (M 0 0 * x 0 + M 0 1 * x 1) +
          x 1 * (M 0 1 * x 0 + M 1 1 * x 1) :=
        nonneg_of_mul_nonneg_right hProd hTrPos
      simpa [hSymm] using hQuad

/-- Joint non-vacuity witness: on a non-diagonal 2D shear dynamical system (`Fin 2` state,
`Fin 1` rank-1 partial observation), spectral boundedness (`HasBoundedSystemParams`) and uniform
finite-horizon observability (`IsUniformlyObservable`) hold **jointly**. -/
theorem joint_standing_assumptions_nonvacuous_2d :
    HasBoundedSystemParams witnessA2D (fun _ ↦ witnessH2D) (fun _ ↦ witnessR1D) 2 1 1 ∧
      IsUniformlyObservable witnessA2D (fun _ ↦ witnessH2D) (fun _ ↦ witnessR1D) 2 (1 / 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩,
    ⟨by norm_num, by norm_num, fun t ↦ ?_⟩⟩
  · rw [Matrix.le_iff]
    refine posSemidef_fin2_of_entries ?_ ?_ ?_ ?_ <;>
      simp [witnessA2D, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  · intro _
    rw [Matrix.le_iff]
    refine posSemidef_fin2_of_entries ?_ ?_ ?_ ?_ <;>
      simp [witnessH2D, Matrix.sub_apply, Matrix.mul_apply]
  · intro _
    refine ⟨Matrix.PosDef.one, ?_⟩
    simp [witnessR1D]
  · rw [Matrix.le_iff]
    refine posSemidef_fin2_of_entries ?_ ?_ ?_ ?_ <;>
      simp [finiteHorizonObsGramian_def, witnessA2D, witnessH2D, witnessR1D,
        Finset.sum_range_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num

end NonVacuityWitness

section ErrataCounterexamples

private lemma scalar_kalman_step_formula (p q r : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hr : 0 < r) :
    filteredCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 =
    (((p + q)⁻¹ + r⁻¹)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hCov : IsWellPosedStateSpaceCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    ⟨Matrix.PosSemidef.one.smul (le_of_lt hp),
     fun _ ↦ Matrix.PosSemidef.one.smul hq,
     fun _ ↦ Matrix.PosDef.one.smul hr⟩
  have hPredEq :
      predictedCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 =
      (p + q) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [predictedCov_apply, kalmanTimeUpdateCov_def, add_smul]
  have hpq : 0 < p + q := add_pos_of_pos_of_nonneg hp hq
  have hPredPos :
      (predictedCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          0).PosDef := by
    rw [hPredEq]; exact Matrix.PosDef.one.smul hpq
  have hInv :
      filteredCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 =
      ((predictedCov (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0)⁻¹ +
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
          (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * 1)⁻¹ :=
    filteredCov_succ_eq_inv_precision (P₀ := p • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (F := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (G := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Θ := fun _ ↦ q • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (H := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (R := fun _ ↦ r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hCov hPredPos
  rw [hInv, hPredEq]
  have hS :
      ((p + q) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ +
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * 1 =
      ((p + q)⁻¹ + r⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Ring.inverse_eq_inv]
  rw [hS]
  ext i j
  fin_cases i; fin_cases j
  simp [Ring.inverse_eq_inv]

/-- Counterexample to unconditioned information accumulation for general $Q \succ 0$: on `Fin 1`
with $A = H_k = R_k = Q = 1$, $T = 1$, $\alpha = 1$, and $P_0 = \frac{1}{2} I$, uniform
observability $W_{0,1} = I \succeq I$ holds, yet $\Lambda_1 = \frac{5}{3} I < 3 I = \Lambda_0 +
\alpha I$ and $P_1 = \frac{3}{5} I > \frac{1}{3} I = (\Lambda_0 + \alpha I)^{-1}$. -/
theorem counterexample_info_accumulation_general_AQ :
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    IsUniformlyObservable 1 H R 1 1 ∧
      ¬ (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R 0 + 1 ≤
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R 1) ∧
      ¬ (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R 1 ≤
          (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R 0 + 1)⁻¹) := by
  intro P₀ Q H R
  have hP1 :
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R 1 =
        (3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := scalar_kalman_step_formula (1 / 2) 1 1 (by norm_num) zero_le_one zero_lt_one
    norm_num at h
    simpa [P₀, Q, H, R] using h
  refine ⟨⟨le_rfl, zero_lt_one, fun t ↦ ?_⟩, fun hLe1 ↦ ?_, fun hLe2 ↦ ?_⟩
  · simp [H, R, finiteHorizonObsGramian_def]
  · have hDiff := (Matrix.le_iff.mp hLe1).diag_nonneg (i := (0 : Fin 1))
    rw [filteredPrecision_def, filteredPrecision_def, filteredCov_zero, hP1] at hDiff
    simp [P₀, Ring.inverse_eq_inv] at hDiff
    norm_num at hDiff
  · have hDiff := (Matrix.le_iff.mp hLe2).diag_nonneg (i := (0 : Fin 1))
    rw [filteredPrecision_def, filteredCov_zero, hP1] at hDiff
    simp [P₀, Ring.inverse_eq_inv] at hDiff
    norm_num at hDiff

/-- Counterexample to $P_0$-independent covariance boundedness at $t = 0 < T$: for any candidate
uniform upper bound $P_{\max}$, choosing $P_0 = (|P_{\max}(0,0)| + 1) I \succ 0$ satisfies
boundedness and uniform observability yet violates $P_0 \preccurlyeq P_{\max}$. -/
theorem counterexample_thm1_at_time_zero (P_max : Matrix (Fin 1) (Fin 1) ℝ) :
    ∃ P₀ : Matrix (Fin 1) (Fin 1) ℝ, P₀.PosDef ∧
      HasBoundedSystemParams (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 1 1 ∧
      IsUniformlyObservable (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 1 ∧
      ¬ (filteredCov P₀ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 ≤ P_max) := by
  refine ⟨(|P_max 0 0| + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ),
    Matrix.PosDef.one.smul (by linarith [abs_nonneg (P_max 0 0)]),
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, by simp, fun _ ↦ by simp,
      fun _ ↦ ⟨Matrix.PosDef.one, by simp⟩⟩,
    ⟨le_rfl, zero_lt_one, fun _ ↦ by simp [finiteHorizonObsGramian_def]⟩,
    fun hLe ↦ ?_⟩
  have hDiff := (Matrix.le_iff.mp hLe).diag_nonneg (i := (0 : Fin 1))
  simp only [filteredCov_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, sub_nonneg] at hDiff
  linarith [le_abs_self (P_max 0 0)]

/-- Counterexample to linear precision growth under positive-definite process noise: when
$Q = I \succ 0$ ($A = H_k = R_k = P_0 = I$), the precision matrix satisfies $P_k^{-1} \preccurlyeq
2 I$ for every $k \ge 1$ rather than growing linearly in $k$. -/
theorem counterexample_thm1_linear_precision_growth (k : ℕ) (hk : 1 ≤ k) :
    filteredPrecision (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k ≤
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have hCov : IsWellPosedStateSpaceCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.PosDef.one⟩
  have hPredGe1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) m := by
    have hFmPsd : (filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) m).PosSemidef :=
      posSemidef_filteredCov (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) hCov m
    rw [predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.le_iff, Matrix.one_mul, Matrix.mul_one, add_sub_cancel_right]
    exact hFmPsd
  have hPredPos :
      (predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          m).PosDef := by
    have hSub : (predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) m) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) m - 1) :=
      (add_sub_cancel 1 _).symm
    rw [hSub]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hPredGe1)
  rw [filteredPrecision_succ_eq_add hCov hPredPos, predictedPrecision_def]
  have hInv :
      (predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          m)⁻¹ ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv hPredGe1
  have hSum := add_le_add_left hInv
    ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1)
  simpa [two_smul] using hSum

/-- Counterexample to exponential covariance contraction when $Q = I \succ 0$: on `Fin 1` with
$A = H_k = R_k = Q = P_0 = I$, $P_k \succeq \frac{1}{2} I$ for all $k$, so no constants $C > 0$
and $0 < \rho < 1$ can satisfy $P_k(0,0) \le C \rho^k P_0(0,0)$ for all $k$. -/
theorem counterexample_thm2_exponential_contraction_posDef_Q :
    ¬ ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k 0 0 ≤
        C * ρ ^ k * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  rintro ⟨C, ρ, hC, hρ0, hρ1, hBound⟩
  have hHalfLe : ∀ k : ℕ, (1 / 2 : ℝ) ≤
      filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k 0 0 := by
    intro k
    cases k with
    | zero => simp; norm_num
    | succ m =>
      have hPrec :=
        counterexample_thm1_linear_precision_growth (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      have hCov : IsWellPosedStateSpaceCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
        ⟨Matrix.PosSemidef.one, fun _ ↦ Matrix.PosSemidef.one, fun _ ↦ Matrix.PosDef.one⟩
      have hPredPos :
          (predictedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              m).PosDef :=
        posDef_predictedCov_of_posDef_noise (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) hCov (by simpa using Matrix.PosDef.one)
      have hPos := posDef_filteredCov_succ_of_posDef_predictedCov hCov hPredPos
      have hInv := hPos.inv.inv_le_inv hPrec
      have hDiff := (Matrix.le_iff.mp hInv).diag_nonneg (i := (0 : Fin 1))
      change 0 ≤
        ((filteredPrecision (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (m + 1))⁻¹ -
          ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) 0 0 at hDiff
      rw [filteredPrecision_def,
        nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit)] at hDiff
      have hTwoInv : (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) 0 0 = 1 / 2 := by
        simp
      rw [Matrix.sub_apply, hTwoInv, sub_nonneg] at hDiff
      exact hDiff
  have hTendsto : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1)
  have hEv := hTendsto.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨k, hk⟩ := hEv.exists
  have h1 := hHalfLe k
  have h2 := hBound k
  simp only [Matrix.one_apply_eq, mul_one] at h2
  linarith

/-- Counterexample to exponential covariance contraction even in the static noiseless case $A = I,
Q = 0$: on `Fin 1` with $H_k = R_k = P_0 = I$, $P_k = \frac{1}{1 + k} I$ decays as
$\Theta(1/k)$, not exponentially ($C \rho^k$ with $0 < \rho < 1$). -/
theorem counterexample_thm2_exponential_contraction_static_noiseless :
    (∀ k : ℕ,
      filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k =
      ((1 + (k : ℝ))⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    ¬ ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k 0 0 ≤
        C * ρ ^ k * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have hExact : ∀ k : ℕ,
      filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k =
      ((1 + (k : ℝ))⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro k
    have hR : ∀ j : ℕ, (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
    have hPk := posDef_filteredCov_of_identity_noiseless (Matrix.PosDef.one (n := Fin 1))
      (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) hR k
    have hPrec := filteredPrecision_add_gramian_of_identity_noiseless
      (Matrix.PosDef.one (n := Fin 1)) (fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) hR 0 k
    rw [Nat.zero_add, filteredPrecision_def, filteredPrecision_def, filteredCov_zero, inv_one,
      finiteHorizonObsGramian_def] at hPrec
    simp only [one_pow, Matrix.transpose_one, inv_one, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hPrec
    have hScalar :
        (1 : Matrix (Fin 1) (Fin 1) ℝ) + (k : Matrix (Fin 1) (Fin 1) ℝ) =
          (1 + (k : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_natCast]
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [hScalar] at hPrec
    have hInv := congrArg Inv.inv hPrec
    rw [nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)] at hInv
    rw [hInv]
    ext i j
    fin_cases i; fin_cases j
    simp [Ring.inverse_eq_inv]
  refine ⟨hExact, ?_⟩
  rintro ⟨C, ρ, hC, hρ0, hρ1, hBound⟩
  have hRatioTendsto : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) + 1) * ρ ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ρ ^ k) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (le_of_lt hρ0) hρ1
    have h2 : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1
    have hSum : Tendsto (fun k : ℕ ↦ C * ((k : ℝ) * ρ ^ k + ρ ^ k)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h1.add h2)
    refine hSum.congr fun k ↦ by ring
  obtain ⟨k, hk⟩ := (hRatioTendsto.eventually (eventually_lt_nhds zero_lt_one)).exists
  have hBk := hBound k
  rw [hExact k] at hBk
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hBk
  have hkPos : 0 < 1 + (k : ℝ) := by positivity
  have hMul := mul_le_mul_of_nonneg_left hBk (le_of_lt hkPos)
  rw [mul_inv_cancel₀ hkPos.ne'] at hMul
  linarith

/-- Counterexample showing the inverse curvature factor $(H P_0 H^\top)^{-1}$ cannot be omitted in
the small-noise limit: for $H = (2)$, $P_0 = (1)$, $\mu = 0$, $y = 1$, the small-noise
($R(\epsilon) = \epsilon I$, $\epsilon \to 0$) Kalman mean update converges to $\frac{1}{2}$,
whereas the unnormalized $P_0$-preconditioned gradient step $\mu + P_0 H^\top (y - H \mu)$
equals $2 \neq \frac{1}{2}$. -/
theorem counterexample_thm4_small_noise_curvature_factor :
    let H : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let P₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ : Fin 1 → ℝ := 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    (μ + (P₀ * Hᵀ * (H * P₀ * Hᵀ)⁻¹) *ᵥ (y - H *ᵥ μ)) 0 = 1 / 2 ∧
      (μ + (P₀ * Hᵀ) *ᵥ (y - H *ᵥ μ)) 0 = 2 := by
  intro H P₀ μ y
  constructor
  · simp [H, P₀, μ, y, Matrix.mulVec, dotProduct, Ring.inverse_eq_inv]
  · simp [H, P₀, μ, y, Matrix.mulVec, dotProduct]

/-- Counterexample showing positive definiteness of the infinite Gramian sum does not imply
$P_k \to 0$: when $\phi_t = (1/2)^t$, $\sum_{t=0}^\infty \phi_t \phi_t^\top = \frac{4}{3} I
\succ 0$, yet $P_k \succeq \frac{3}{7} I$ for every $k \ge 0$ and never converges to $0$. -/
theorem counterexample_appA2_summable_features (k : ℕ) :
    let φ : ℕ → Fin 1 → ℝ := fun t _ ↦ (1 / 2 : ℝ) ^ t
    (3 / 7 : ℝ) ≤
      filteredCov (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ 0) (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ (1 : ℝ)) k 0 0 := by
  intro φ
  have hR : ∀ j : ℕ, (Matrix.diagonal fun _ : Unit ↦ (1 : ℝ)).PosDef := by
    intro _
    rw [Matrix.posDef_diagonal_iff]; intro _; exact zero_lt_one
  have hPk := posDef_filteredCov_of_identity_noiseless (Matrix.PosDef.one (n := Fin 1))
    (fun i ↦ Matrix.replicateRow Unit (φ i)) hR k
  have hPrec := filteredPrecision_identity_noiseless_eq_rlsBatchPrecision
    (Matrix.PosDef.one (n := Fin 1)) φ zero_lt_one k
  have hGeom : ∑ i ∈ Finset.range k, ((1 / 4 : ℝ) ^ i) ≤ 4 / 3 := by
    have hId : (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i) * (3 / 4 : ℝ) = 1 - (1 / 4 : ℝ) ^ k := by
      clear hPk hPrec
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have hNonneg : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    linarith
  have hPrecLe :
      filteredPrecision (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ (1 : ℝ)) k ≤
      (7 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hPrec, rlsBatchPrecision_def, inv_one, inv_one, one_smul, Matrix.le_iff]
    refine posSemidef_fin2_or_fin1 ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, φ]
    have hSq : ∀ i : ℕ, (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = (1 / 4 : ℝ) ^ i := fun i ↦ by
      rw [← mul_pow]; norm_num
    simp_rw [hSq]
    linarith
  have hInv := hPk.inv.inv_le_inv hPrecLe
  have hDiff := (Matrix.le_iff.mp hInv).diag_nonneg (i := (0 : Fin 1))
  change 0 ≤
    ((filteredPrecision (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
      (fun i ↦ Matrix.replicateRow Unit (φ i))
      (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ (1 : ℝ)) k)⁻¹ -
      ((7 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹) 0 0 at hDiff
  rw [filteredPrecision_def,
    nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPk.isUnit)] at hDiff
  have hTwo3 : ((7 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0 = 3 / 7 := by
    simp [Ring.inverse_eq_inv]
  rw [Matrix.sub_apply, hTwo3, sub_nonneg] at hDiff
  exact hDiff
where
  posSemidef_fin2_or_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h00 : 0 ≤ M 0 0) : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton]
    nlinarith [sq_nonneg (x 0)]

/-- Counterexample to a pathwise (unaveraged) logarithmic regret bound: for any claimed
deterministic bound $M \in \mathbb{R}$, a realization with sufficiently large observation noise
$v_0$ yields instantaneous prediction error $r_1 = (\phi_1^\top \hat{\alpha}_1 -
\phi_1^\top \alpha^\star)^2 > M$. -/
theorem counterexample_appA3_pathwise_vs_expected_regret (M : ℝ) :
    ∃ v₀ : ℝ,
      let φ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
      let r1 := (φ 1 ⬝ᵥ
        filteredState (0 : Fin 1 → ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
          (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
          (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
          (fun i ↦ Matrix.replicateRow Unit (φ i))
          (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ (1 : ℝ))
          (fun j _ ↦ if j = 0 then v₀ else 0) 1 -
        φ 1 ⬝ᵥ (0 : Fin 1 → ℝ)) ^ 2
      M < r1 := by
  refine ⟨2 * (|M| + 1), ?_⟩
  intro φ r1
  have hEst :
      filteredState (0 : Fin 1 → ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
        (fun i ↦ Matrix.replicateRow Unit (φ i))
        (fun _ ↦ Matrix.diagonal fun _ : Unit ↦ (1 : ℝ))
        (fun j _ ↦ if j = 0 then 2 * (|M| + 1) else 0) 1 =
      rlsBatchEstimate (0 : Fin 1 → ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) φ 1
        (fun j ↦ if j = 0 then 2 * (|M| + 1) else 0) 1 :=
    filteredState_identity_noiseless_eq_rlsBatchEstimate _ Matrix.PosDef.one φ zero_lt_one _ 1
  dsimp only [r1]
  rw [hEst]
  simp only [rlsBatchEstimate_def, rlsBatchCov_def, rlsBatchPrecision_def, rlsBatchInfoVec_def,
    Finset.range_one, Finset.sum_singleton, ↓reduceIte, inv_one, one_smul, mulVec_zero, zero_add,
    dotProduct_zero, sub_zero, φ]
  have hInv :
      (1 + Matrix.vecMulVec (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))⁻¹ =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hMat :
        (1 + Matrix.vecMulVec (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))) *
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
      norm_num
    exact Matrix.inv_eq_right_inv hMat
  have hDot :
      ((fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
        ((1 + Matrix.vecMulVec (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))⁻¹ *ᵥ
          ((2 * (|M| + 1)) • fun _ : Fin 1 ↦ (1 : ℝ)))) = |M| + 1 := by
    rw [hInv]
    simp [Matrix.mulVec, dotProduct]
  rw [hDot]
  nlinarith [le_abs_self M, abs_nonneg M]

end ErrataCounterexamples

end Papers.arxiv_2601_06100
