module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21455.LyapunovDescent

/-!
# Convergence Rates and Asymptotic Scaling of Algorithm 2 (Theorems 1–3)

Formalizes the finite-round stationarity convergence bounds and asymptotic error-term scaling for
Algorithm 2 of *An Alternating Minimization Algorithm for Federated Sparse Orthogonal Nonnegative
Matrix Factorization* (`arXiv:2610.21455v1`), proved under standard Lean axioms:

1. **Theorem 1** (`theorem1_joint_descent_exists_pos`, `theorem1_joint_descent`,
   `theorem1_V_convergence_sharp`, `theorem1_V_convergence`, and unconditional `seq.chBound`
   specializations `theorem1_joint_descent_unconditional`, `theorem1_V_convergence_unconditional`):
   finite-round average bounds on `c_1 R_V^s + c_2 C_s + c_3 A_s` (with `c_1, c_2, c_3 > 0`) and on
   `R_V^s`.
2. **Theorem 2** (`roundwise_resU_le`, `theorem2_U_convergence`,
   `theorem2_U_convergence_of_X_ne_zero`, `theorem2_U_convergence_unconditional`): finite-round
   average bound on the local basis stationarity residual `R_U^s = m⁻¹ ∑_p r_p^{s, τ}`.
3. **Theorem 3 & Asymptotic Scaling Remark** (`theorem3_combined_convergence`,
   `theorem3_combined_convergence_of_X_ne_zero`, `theorem3_combined_convergence_unconditional`,
   `theorem3_asymptotic_scaling`, `theorem3_combined_scaling_bound`): combined stationarity bound
   and explicit `O(1 / (T \tilde{η})) + O(\tilde{η}) c_h^2` scaling estimate.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`, Section 3.4
`\label{Theorem}`, `\label{Theorem2}`, `\label{Theorem3}`, `\eqref{roundwiseUboundinproof}`, and
Remark 3 at lines 1159–1167). See `README.md#formalization-notes` for notes on Assumption 3
(`HasBoundedProxSubgrad` vs. virtual proximal evaluations in Appendix A.1) and nonzero client
data matrices (`L_{3,a} > 0` and `L_{3,i} > 0`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section MainTheorems

variable {m : ℕ} [NeZero m] {d : Fin m → ℕ} {r n : ℕ} {seq : FedSONMFSeq m d r n}
variable {L₁ : Fin m → ℝ} {ch : ℝ}

/-- Joint finite-round descent average bound with explicit positive constants `c_1, c_2, c_3 > 0`:
for every trajectory satisfying `IsAlg2Trajectory`, `HasCrossULip`, `HasBasisGlobalMin`,
`HasBoundedAnalysisProxSubgrad`, and `Alg2ParamConditions`, there exist `c_1, c_2, c_3 > 0`
(specifically `seq.c1 L₁, seq.c2 L₁`, and `seq.c3 L₁` whenever `0 < seq.L3_max`, or `1` when
`seq.L3_max = 0` where `basisAs = 0`) such that
`T⁻¹ ∑_{s=1}^T (c_1 R_V^s + c_2 C_s + c_3 A_s) ≤ Φ^1 / T + c_4 c_h^2` for all `T ≥ 1`. -/
theorem theorem1_joint_descent_exists_pos
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {T : ℕ}, 1 ≤ T →
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T,
          (c₁ * seq.resV s + c₂ * seq.driftCs s + c₃ * seq.basisAs s) ≤
          seq.lyapunov 1 / (T : ℝ) + seq.c4 L₁ * ch ^ 2 := by
  have hc1 : 0 < seq.c1 L₁ := c1_pos htraj hparam
  have hc2 : 0 < seq.c2 L₁ := c2_pos htraj hparam
  have hraw : ∀ {T : ℕ}, 1 ≤ T →
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T,
        (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
        seq.lyapunov 1 / (T : ℝ) + seq.c4 L₁ * ch ^ 2 := by
    intro T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hsum := sum_lyapunov_descent_le htraj hL₁ hmin hch hparam T
    have hΦ_nn : 0 ≤ seq.lyapunov (T + 1) := seq.lyapunov_nonneg htraj (Nat.le_add_left 1 T)
    have hle : ∑ s ∈ Finset.Icc 1 T,
        (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
        seq.lyapunov 1 + (T : ℝ) * seq.c4 L₁ * ch ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hT_pos.le)
    refine hmul.trans_eq ?_
    field_simp [hT_pos.ne']
  by_cases hL3 : seq.L3_max = 0
  · refine ⟨seq.c1 L₁, seq.c2 L₁, 1, hc1, hc2, zero_lt_one, fun {T} hT ↦ ?_⟩
    have hAs0 : ∀ s : ℕ, seq.basisAs s = 0 := fun s ↦ by
      rw [seq.basisAs_def]
      have hzero : ∀ p : Fin m, localUGradLip (seq.X p) = 0 := fun p ↦
        le_antisymm ((seq.le_L3_max p).trans hL3.le) (localUGradLip_nonneg (seq.X p))
      simp [hzero]
    have hcongr : ∑ s ∈ Finset.Icc 1 T,
          (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + 1 * seq.basisAs s) =
        ∑ s ∈ Finset.Icc 1 T,
          (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hAs0 s, mul_zero, mul_zero]
    rw [hcongr]
    exact hraw hT
  · have hL3_pos : 0 < seq.L3_max := lt_of_le_of_ne seq.L3_max_nonneg (Ne.symm hL3)
    exact ⟨seq.c1 L₁, seq.c2 L₁, seq.c3 L₁, hc1, hc2, c3_pos htraj hparam hL3_pos, hraw⟩

/-- Concrete joint finite-round descent bound with explicit `seq.c1 L₁, seq.c2 L₁, seq.c3 L₁ > 0`
when at least one client matrix is nonzero (`0 < seq.L3_max`). -/
theorem theorem1_joint_descent
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) (hL3 : 0 < seq.L3_max) {T : ℕ} (hT : 1 ≤ T) :
    0 < seq.c1 L₁ ∧ 0 < seq.c2 L₁ ∧ 0 < seq.c3 L₁ ∧
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T,
        (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
        seq.lyapunov 1 / (T : ℝ) + seq.c4 L₁ * ch ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsum := sum_lyapunov_descent_le htraj hL₁ hmin hch hparam T
  have hΦ_nn : 0 ≤ seq.lyapunov (T + 1) := seq.lyapunov_nonneg htraj (Nat.le_add_left 1 T)
  have hle : ∑ s ∈ Finset.Icc 1 T,
      (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
      seq.lyapunov 1 + (T : ℝ) * seq.c4 L₁ * ch ^ 2 := by linarith
  refine ⟨c1_pos htraj hparam, c2_pos htraj hparam, c3_pos htraj hparam hL3, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hT_pos.le)
  refine hmul.trans_eq ?_
  field_simp [hT_pos.ne']

/-- Unconditional joint finite-round descent bound (eliminating `HasBoundedAnalysisProxSubgrad` via
`seq.chBound = max 1 (√r * seq.μ)`). -/
theorem theorem1_joint_descent_unconditional
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hparam : Alg2ParamConditions seq L₁) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {T : ℕ}, 1 ≤ T →
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T,
          (c₁ * seq.resV s + c₂ * seq.driftCs s + c₃ * seq.basisAs s) ≤
          seq.lyapunov 1 / (T : ℝ) + seq.c4 L₁ * seq.chBound ^ 2 :=
  theorem1_joint_descent_exists_pos htraj hL₁ hmin
    (hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam) hparam

/-- Finite-round `V`-stationarity convergence rate with explicit Lyapunov infimum
`\underline{Φ} = \inf_{s ≥ 1} Φ^s`:
`T⁻¹ ∑_{s=1}^T R_V^s ≤ (Φ^1 - \underline{Φ}) / (c_1 T) + (c_4 / c_1) c_h^2` for every `T ≥ 1`. -/
theorem theorem1_V_convergence_sharp
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s ≤
      (seq.lyapunov 1 - seq.lyapunovInf) / (seq.c1 L₁ * (T : ℝ)) +
        (seq.c4 L₁ / seq.c1 L₁) * ch ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hc1 : 0 < seq.c1 L₁ := c1_pos htraj hparam
  have hc2 : 0 < seq.c2 L₁ := c2_pos htraj hparam
  have hsum := sum_lyapunov_descent_le htraj hL₁ hmin hch hparam T
  have hΦ_ge : seq.lyapunovInf ≤ seq.lyapunov (T + 1) :=
    seq.lyapunovInf_le htraj (Nat.le_add_left 1 T)
  have hdrop : ∑ s ∈ Finset.Icc 1 T, seq.c1 L₁ * seq.resV s ≤
      ∑ s ∈ Finset.Icc 1 T,
        (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hC_nn : 0 ≤ seq.c2 L₁ * seq.driftCs s := mul_nonneg hc2.le (seq.driftCs_nonneg s)
    have hA_nn : 0 ≤ seq.c3 L₁ * seq.basisAs s := by
      by_cases hL3 : seq.L3_max = 0
      · have hAs0 : seq.basisAs s = 0 := by
          rw [seq.basisAs_def]
          have hzero : ∀ p : Fin m, localUGradLip (seq.X p) = 0 := fun p ↦
            le_antisymm ((seq.le_L3_max p).trans hL3.le) (localUGradLip_nonneg (seq.X p))
          simp [hzero]
        rw [hAs0, mul_zero]
      · have hL3_pos : 0 < seq.L3_max :=
          lt_of_le_of_ne seq.L3_max_nonneg (Ne.symm hL3)
        exact mul_nonneg (c3_pos htraj hparam hL3_pos).le (seq.basisAs_nonneg s)
    linarith
  rw [← Finset.mul_sum] at hdrop
  have hle : seq.c1 L₁ * ∑ s ∈ Finset.Icc 1 T, seq.resV s ≤
      seq.lyapunov 1 - seq.lyapunovInf + (T : ℝ) * seq.c4 L₁ * ch ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (mul_pos hc1 hT_pos).le)
  have hlhs : (seq.c1 L₁ * (T : ℝ))⁻¹ * (seq.c1 L₁ * ∑ s ∈ Finset.Icc 1 T, seq.resV s) =
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s := by
    field_simp [hc1.ne', hT_pos.ne']
  rw [hlhs] at hmul
  refine hmul.trans_eq ?_
  field_simp [hc1.ne', hT_pos.ne']

/-- Finite-round `V`-stationarity convergence rate
`T⁻¹ ∑_{s=1}^T R_V^s ≤ Φ^1 / (c_1 T) + (c_4 / c_1) c_h^2` for every `T ≥ 1`. -/
theorem theorem1_V_convergence
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s ≤
      seq.lyapunov 1 / (seq.c1 L₁ * (T : ℝ)) + (seq.c4 L₁ / seq.c1 L₁) * ch ^ 2 := by
  have hsharp := theorem1_V_convergence_sharp htraj hL₁ hmin hch hparam hT
  have hc1 : 0 < seq.c1 L₁ := c1_pos htraj hparam
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hinf_nn : 0 ≤ seq.lyapunovInf := seq.lyapunovInf_nonneg htraj
  have hdiv : (seq.lyapunov 1 - seq.lyapunovInf) / (seq.c1 L₁ * (T : ℝ)) ≤
      seq.lyapunov 1 / (seq.c1 L₁ * (T : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hc1 hT_pos).le
  linarith

/-- Unconditional finite-round `V`-stationarity convergence rate with `c_h = seq.chBound`. -/
theorem theorem1_V_convergence_unconditional
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    0 < seq.c1 L₁ ∧
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s ≤
        seq.lyapunov 1 / (seq.c1 L₁ * (T : ℝ)) + (seq.c4 L₁ / seq.c1 L₁) * seq.chBound ^ 2 :=
  ⟨c1_pos htraj hparam,
    theorem1_V_convergence htraj hL₁ hmin
      (hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam) hparam hT⟩

private lemma roundwise_resU_step1
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.resU s ≤
      2 * FedSONMFSeq.L1_max L₁ ^ 2 *
        ((m : ℝ)⁻¹ * ∑ p : Fin m, ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
      (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) * seq.basisAs s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 htraj.m_pos
  have hk_lt : seq.τ - 1 < seq.τ := Nat.sub_lt htraj.tau_pos Nat.one_pos
  have hL3min_pos : 0 < seq.L3_minPos := seq.L3_minPos_pos
  have hL3min_sq : 0 < seq.L3_minPos ^ 2 := sq_pos_of_pos hL3min_pos
  rw [seq.resU_def]
  have hp : ∀ p : Fin m,
      seq.localUResidual p s (seq.τ - 1) ≤
        2 * FedSONMFSeq.L1_max L₁ ^ 2 *
          (∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) *
          (∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2) := by
    intro p
    by_cases hXp : seq.X p = 0
    · rw [localUResidual_eq_zero_of_X_eq_zero htraj p hXp hs hk_lt]
      have h1 : 0 ≤ 2 * FedSONMFSeq.L1_max L₁ ^ 2 *
          ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 : 0 ≤ (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) *
          ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 :=
        mul_nonneg (div_nonneg (by positivity) hL3min_sq.le)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    · have hlem5 := local_U_residual_bound htraj hL₁ hmin p hs hk_lt
      have hL1_le : L₁ p ^ 2 ≤ FedSONMFSeq.L1_max L₁ ^ 2 :=
        pow_le_pow_left₀ (hL₁.pos p).le (FedSONMFSeq.le_L1_max L₁ p) 2
      have hV_term : ‖seq.Vloc p s (seq.τ - 1) - seq.V s‖ ^ 2 ≤
          ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ ‖seq.Vloc p s k - seq.V s‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 hk_lt)
      have hU_term : seq.L3_minPos ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2 ≤
          ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
        have h1 : seq.L3_minPos ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2 ≤
            localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hL3min_pos.le (seq.L3_minPos_le hXp) 2) (sq_nonneg _)
        exact h1.trans (Finset.single_le_sum
          (f := fun k ↦ localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2)
          (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_range.2 hk_lt))
      have hV_scaled : 2 * L₁ p ^ 2 * ‖seq.Vloc p s (seq.τ - 1) - seq.V s‖ ^ 2 ≤
          2 * FedSONMFSeq.L1_max L₁ ^ 2 *
            ∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2 :=
        mul_le_mul (by linarith) hV_term (sq_nonneg _) (by positivity)
      have hU_scaled : 2 * seq.ρ₁ ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2 ≤
          (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) *
            ∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hU_term
          (div_nonneg (by positivity : 0 ≤ 2 * seq.ρ₁ ^ 2) hL3min_sq.le)
        have hleft : (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) *
            (seq.L3_minPos ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2) =
            2 * seq.ρ₁ ^ 2 * ‖seq.ΔU p s (seq.τ - 1)‖ ^ 2 := by
          field_simp [hL3min_sq.ne']
        rwa [hleft] at hmul
      linarith
  have hsum : ∑ p : Fin m, seq.localUResidual p s (seq.τ - 1) ≤
      ∑ p : Fin m,
        (2 * FedSONMFSeq.L1_max L₁ ^ 2 *
          (∑ k ∈ Finset.range seq.τ, ‖seq.Vloc p s k - seq.V s‖ ^ 2) +
        (2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) *
          (∑ k ∈ Finset.range seq.τ, localUGradLip (seq.X p) ^ 2 * ‖seq.ΔU p s k‖ ^ 2)) :=
    Finset.sum_le_sum fun p _ ↦ hp p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
  refine hmul.trans_eq ?_
  rw [seq.basisAs_def]
  ring

/-- Per-round local basis residual upper bound:
`R_U^s ≤ b_2 R_V^s + b_3 C_s + b_4 A_s + b_1 c_h^2` for every round `s ≥ 1`. -/
theorem roundwise_resU_le
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {s : ℕ} (hs : 1 ≤ s) :
    seq.resU s ≤
      seq.b2 L₁ * seq.resV s + seq.b3 L₁ * seq.driftCs s + seq.b4 L₁ * seq.basisAs s +
        seq.b1 L₁ * ch ^ 2 := by
  have hstep1 := roundwise_resU_step1 htraj hL₁ hmin hs
  have hdrift := avg_local_drift_bound htraj hch (ηTilde_le_drift_threshold hparam) hs
  have hscaled := mul_le_mul_of_nonneg_left hdrift
    (by positivity : 0 ≤ 2 * FedSONMFSeq.L1_max L₁ ^ 2)
  rw [seq.b1_def, seq.b2_def, seq.b3_def, seq.b4_def]
  linarith

/-- Finite-round local basis stationarity residual bound:
`T⁻¹ ∑_{s=1}^T R_U^s ≤ κ (Φ^1 - \underline{Φ}) / T + (κ c_4 + b_1) c_h^2` for every `T ≥ 1`. -/
theorem theorem2_U_convergence
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
      seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hk_lt : seq.τ - 1 < seq.τ := Nat.sub_lt htraj.tau_pos Nat.one_pos
  have hc1 : 0 < seq.c1 L₁ := c1_pos htraj hparam
  have hc2 : 0 < seq.c2 L₁ := c2_pos htraj hparam
  by_cases hL3 : seq.L3_max = 0
  · have hX0 : ∀ p : Fin m, seq.X p = 0 := by
      intro p
      have h0 : localUGradLip (seq.X p) = 0 :=
        le_antisymm ((seq.le_L3_max p).trans hL3.le) (localUGradLip_nonneg (seq.X p))
      rw [localUGradLip_def] at h0
      exact norm_eq_zero.1 (by linarith)
    have hresU0 : ∀ s : ℕ, 1 ≤ s → seq.resU s = 0 := by
      intro s hs
      rw [seq.resU_def]
      simp [localUResidual_eq_zero_of_X_eq_zero htraj _ (hX0 _) hs hk_lt]
    have hlhs : (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s = 0 := by
      have hsum0 : ∑ s ∈ Finset.Icc 1 T, seq.resU s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ hresU0 s (Finset.mem_Icc.1 hs).1
      rw [hsum0, mul_zero]
    have hkappa_nn : 0 ≤ seq.kappa L₁ := by
      have h0 : 0 ≤ seq.b2 L₁ / seq.c1 L₁ := by
        rw [seq.b2_def]
        exact div_nonneg (by positivity) hc1.le
      rw [seq.kappa_def]
      exact h0.trans (le_max_left _ _)
    have hΦ_ge : seq.lyapunovInf ≤ seq.lyapunov 1 := seq.lyapunovInf_le htraj le_rfl
    have hc4_nn : 0 ≤ seq.c4 L₁ := c4_nonneg htraj
    have hb1_nn : 0 ≤ seq.b1 L₁ := by rw [seq.b1_def]; positivity
    have hrhs_nn : 0 ≤ seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
      refine add_nonneg (div_nonneg (mul_nonneg hkappa_nn (sub_nonneg.2 hΦ_ge)) hT_pos.le) ?_
      exact mul_nonneg (add_nonneg (mul_nonneg hkappa_nn hc4_nn) hb1_nn) (sq_nonneg _)
    linarith
  · have hL3_pos : 0 < seq.L3_max := lt_of_le_of_ne seq.L3_max_nonneg (Ne.symm hL3)
    have hc3 : 0 < seq.c3 L₁ := c3_pos htraj hparam hL3_pos
    have hb2 : seq.b2 L₁ ≤ seq.kappa L₁ * seq.c1 L₁ :=
      (div_le_iff₀ hc1).1 (by rw [seq.kappa_def]; exact le_max_left _ _)
    have hb3 : seq.b3 L₁ ≤ seq.kappa L₁ * seq.c2 L₁ :=
      (div_le_iff₀ hc2).1 (by rw [seq.kappa_def]; exact (le_max_left _ _).trans (le_max_right _ _))
    have hb4 : seq.b4 L₁ ≤ seq.kappa L₁ * seq.c3 L₁ :=
      (div_le_iff₀ hc3).1
        (by rw [seq.kappa_def]; exact (le_max_right _ _).trans (le_max_right _ _))
    have hkappa_nn : 0 ≤ seq.kappa L₁ := by
      have h0 : 0 ≤ seq.b2 L₁ / seq.c1 L₁ := by
        rw [seq.b2_def]
        exact div_nonneg (by positivity) hc1.le
      rw [seq.kappa_def]
      exact h0.trans (le_max_left _ _)
    have hround : ∀ s ∈ Finset.Icc 1 T,
        seq.resU s ≤ seq.kappa L₁ *
          (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) +
          seq.b1 L₁ * ch ^ 2 := by
      intro s hs
      have hru := roundwise_resU_le htraj hL₁ hmin hch hparam (Finset.mem_Icc.1 hs).1
      have h1 := mul_le_mul_of_nonneg_right hb2 (seq.resV_nonneg s)
      have h2 := mul_le_mul_of_nonneg_right hb3 (seq.driftCs_nonneg s)
      have h3 := mul_le_mul_of_nonneg_right hb4 (seq.basisAs_nonneg s)
      linarith
    have hsumU : ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
        seq.kappa L₁ * ∑ s ∈ Finset.Icc 1 T,
          (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) +
        (T : ℝ) * (seq.b1 L₁ * ch ^ 2) := by
      calc ∑ s ∈ Finset.Icc 1 T, seq.resU s
          ≤ ∑ s ∈ Finset.Icc 1 T,
              (seq.kappa L₁ *
                (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) +
                seq.b1 L₁ * ch ^ 2) := Finset.sum_le_sum hround
        _ = seq.kappa L₁ * ∑ s ∈ Finset.Icc 1 T,
              (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) +
            (T : ℝ) * (seq.b1 L₁ * ch ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
    have hsumΦ := sum_lyapunov_descent_le htraj hL₁ hmin hch hparam T
    have hΦ_ge := seq.lyapunovInf_le htraj (Nat.le_add_left 1 T)
    have hsumΦ' : ∑ s ∈ Finset.Icc 1 T,
        (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
        seq.lyapunov 1 - seq.lyapunovInf + (T : ℝ) * seq.c4 L₁ * ch ^ 2 := by linarith
    have htot : ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
        seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) +
          (T : ℝ) * ((seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsumΦ' hkappa_nn
      linarith
    have hdiv := mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hT_pos.le)
    refine hdiv.trans_eq ?_
    field_simp [hT_pos.ne']

/-- Specialization of `theorem2_U_convergence` when every client matrix `seq.X p` is nonzero
(where `seq.L3_minPos = seq.L3_min > 0` and `b_4 = 24 α^2 τ^4 L_{1,a}^2 + 2 ρ_1^2 / L_{3,i}^2`). -/
theorem theorem2_U_convergence_of_X_ne_zero
    (htraj : IsAlg2Trajectory seq) (hX : ∀ p, seq.X p ≠ 0) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    let b4_min := 24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
      2 * seq.ρ₁ ^ 2 / seq.L3_min ^ 2
    let κ_min := max (seq.b2 L₁ / seq.c1 L₁)
      (max (seq.b3 L₁ / seq.c2 L₁) (b4_min / seq.c3 L₁))
    0 < seq.L3_min ∧
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
        κ_min * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
          (κ_min * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
  refine ⟨seq.L3_min_pos hX, ?_⟩
  have hκ : max (seq.b2 L₁ / seq.c1 L₁)
      (max (seq.b3 L₁ / seq.c2 L₁)
        ((24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
          2 * seq.ρ₁ ^ 2 / seq.L3_min ^ 2) / seq.c3 L₁)) = seq.kappa L₁ := by
    rw [seq.kappa_def, seq.b4_eq_of_X_ne_zero hX]
  rw [hκ]
  exact theorem2_U_convergence htraj hL₁ hmin hch hparam hT

/-- Unconditional finite-round local basis stationarity bound with `c_h = seq.chBound`. -/
theorem theorem2_U_convergence_unconditional
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
      seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * seq.chBound ^ 2 :=
  theorem2_U_convergence htraj hL₁ hmin
    (hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam) hparam hT

/-- Finite-round combined stationarity residual bound:
`T⁻¹ ∑_{s=1}^T R^s ≤ (c_1⁻¹ + κ) (Φ^1 - \underline{Φ}) / T + (c_4 / c_1 + κ c_4 + b_1) c_h^2`
for every `T ≥ 1`. -/
theorem theorem3_combined_convergence
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s ≤
      ((seq.c1 L₁)⁻¹ + seq.kappa L₁) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.c4 L₁ / seq.c1 L₁ + seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
  have hV := theorem1_V_convergence_sharp htraj hL₁ hmin hch hparam hT
  have hU := theorem2_U_convergence htraj hL₁ hmin hch hparam hT
  have hsplit : (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s =
      (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s +
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s := by
    simp_rw [seq.resCombined_def, Finset.sum_add_distrib, mul_add]
  rw [hsplit]
  have hrew : (seq.lyapunov 1 - seq.lyapunovInf) / (seq.c1 L₁ * (T : ℝ)) +
      (seq.c4 L₁ / seq.c1 L₁) * ch ^ 2 +
      (seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2) =
      ((seq.c1 L₁)⁻¹ + seq.kappa L₁) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.c4 L₁ / seq.c1 L₁ + seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  linarith

/-- Specialization of `theorem3_combined_convergence` when every client matrix `seq.X p` is nonzero
(expressing `κ` directly via `seq.L3_min`). -/
theorem theorem3_combined_convergence_of_X_ne_zero
    (htraj : IsAlg2Trajectory seq) (hX : ∀ p, seq.X p ≠ 0) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    let b4_min := 24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 +
      2 * seq.ρ₁ ^ 2 / seq.L3_min ^ 2
    let κ_min := max (seq.b2 L₁ / seq.c1 L₁)
      (max (seq.b3 L₁ / seq.c2 L₁) (b4_min / seq.c3 L₁))
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s ≤
      ((seq.c1 L₁)⁻¹ + κ_min) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.c4 L₁ / seq.c1 L₁ + κ_min * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
  intro b4_min κ_min
  have hκ : κ_min = seq.kappa L₁ := by
    dsimp [κ_min, b4_min]
    rw [seq.kappa_def, seq.b4_eq_of_X_ne_zero hX]
  rw [hκ]
  exact theorem3_combined_convergence htraj hL₁ hmin hch hparam hT

/-- Unconditional finite-round combined stationarity bound with `c_h = seq.chBound`. -/
theorem theorem3_combined_convergence_unconditional
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hparam : Alg2ParamConditions seq L₁) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s ≤
      ((seq.c1 L₁)⁻¹ + seq.kappa L₁) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
        (seq.c4 L₁ / seq.c1 L₁ + seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * seq.chBound ^ 2 :=
  theorem3_combined_convergence htraj hL₁ hmin
    (hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam) hparam hT

/-- Step-size-independent `O(1)` upper bound on `seq.kappa L₁` under `Alg2ParamConditions`. -/
def FedSONMFSeq.kappaUpperBound (seq : FedSONMFSeq m d r n) (L₁ : Fin m → ℝ) : ℝ :=
  max (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (10 * L2 * seq.ηg ^ 2))
    (max (24 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (10 * L2))
      (16 * seq.L3_max ^ 2 / seq.ρ₁ *
        (24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / (100 * L2 ^ 2 * seq.ηg ^ 2) +
          2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2)))

/-- Step-size-independent constant `C_4` in `seq.c4 L₁ ≤ C_4 * seq.ηTilde ^ 2`. -/
def FedSONMFSeq.c4QuadCoeff (seq : FedSONMFSeq m d r n) (L₁ : Fin m → ℝ) : ℝ :=
  96 * L2 ^ 2 / (9 * seq.ηg ^ 2) + 96 * L2 ^ 2 / seq.ηg ^ 4 +
    48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (seq.ηg ^ 2 * seq.ρ₁)

/-- Step-size-independent constant `B_1` in `seq.b1 L₁ ≤ B_1 * seq.ηTilde ^ 2`. -/
def FedSONMFSeq.b1QuadCoeff (seq : FedSONMFSeq m d r n) (L₁ : Fin m → ℝ) : ℝ :=
  48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2

/-- Explicit asymptotic scaling bounds: fixing `τ`, `η_g`, `ρ_1`, and Lipschitz constants
`L_{1,a}, L_{3,a}, L_{3,i}` with `α = \tilde{η} / (η_g τ)`, under `Alg2ParamConditions` and
`0 < seq.L3_max` (with no extra auxiliary binders), the coefficients satisfy
`\tilde{η} / 4 < c_1 ≤ \tilde{η} / 2` (`c_1 = Θ(\tilde{η})`), `c_4 ≤ O(\tilde{η}^2)`,
`b_1 ≤ O(\tilde{η}^2)`, and `κ ≤ O(1)`. -/
theorem theorem3_asymptotic_scaling
    (htraj : IsAlg2Trajectory seq) (hparam : Alg2ParamConditions seq L₁)
    (hL3 : 0 < seq.L3_max) :
    seq.ηTilde / 4 < seq.c1 L₁ ∧
    seq.c1 L₁ ≤ seq.ηTilde / 2 ∧
    seq.c4 L₁ ≤ seq.c4QuadCoeff L₁ * seq.ηTilde ^ 2 ∧
    seq.b1 L₁ ≤ seq.b1QuadCoeff L₁ * seq.ηTilde ^ 2 ∧
    seq.kappa L₁ ≤ seq.kappaUpperBound L₁ := by
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hηg : 0 < seq.ηg := htraj.ηg_pos
  have hρ₁ : 0 < seq.ρ₁ := htraj.ρ₁_pos
  have hL2 : 0 < L2 := L2_pos
  have hc1_lb := quarter_ηTilde_lt_c1 htraj hparam
  have hc1_ub := c1_le_half_ηTilde (L₁ := L₁) htraj
  have hc2_lb := half_inv_ηTilde_lt_c2 htraj hparam
  have hc3_lb := c3_lb_of_alg2ParamConditions htraj hparam hL3
  have hατ_eq : seq.α * (seq.τ : ℝ) = seq.ηTilde / seq.ηg := by
    rw [seq.ηTilde_def]
    field_simp [hηg.ne']
  have hη_le : seq.ηTilde ≤ 1 / (10 * L2) := (alg2ParamConditions_iff.1 hparam).2.1
  have hη_le_one : seq.ηTilde ≤ 1 := hη_le.trans (by rw [L2_eq]; norm_num)
  have hη_sq_le : seq.ηTilde ^ 2 ≤ 1 / (100 * L2 ^ 2) := by
    have := pow_le_pow_left₀ hη.le hη_le 2
    refine this.trans_eq ?_
    ring
  refine ⟨hc1_lb, hc1_ub, ?_, ?_, ?_⟩
  · -- c_4 ≤ c4QuadCoeff * ηTilde^2
    rw [seq.c4_def, FedSONMFSeq.c4QuadCoeff]
    have h1 : 24 * seq.ηTilde * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 ≤
        (96 * L2 ^ 2 / (9 * seq.ηg ^ 2)) * seq.ηTilde ^ 2 := by
      have heq : 24 * seq.ηTilde * L2 ^ 2 * (seq.τ : ℝ) ^ 2 * seq.α ^ 2 =
          (24 * L2 ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 3 := by
        have hsq : (seq.τ : ℝ) ^ 2 * seq.α ^ 2 = (seq.ηTilde / seq.ηg) ^ 2 := by
          rw [← hατ_eq]; ring
        rw [mul_assoc (24 * seq.ηTilde * L2 ^ 2), hsq]
        field_simp [hηg.ne']
      rw [heq]
      have hη_lt : seq.ηTilde ≤ 4 / 9 := hη_le.trans (by rw [L2_eq]; norm_num)
      have hcoeff : 0 ≤ (24 * L2 ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2 := by positivity
      calc (24 * L2 ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 3
          = ((24 * L2 ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2) * seq.ηTilde := by ring
        _ ≤ ((24 * L2 ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2) * (4 / 9) :=
            mul_le_mul_of_nonneg_left hη_lt hcoeff
        _ = (96 * L2 ^ 2 / (9 * seq.ηg ^ 2)) * seq.ηTilde ^ 2 := by ring
    have h2 : 96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde ≤
        (96 * L2 ^ 2 / seq.ηg ^ 4) * seq.ηTilde ^ 2 := by
      have hpow : seq.α ^ 4 * (seq.τ : ℝ) ^ 4 = (seq.ηTilde / seq.ηg) ^ 4 := by
        rw [← hατ_eq]; ring
      have heq : 96 * seq.α ^ 4 * (seq.τ : ℝ) ^ 4 * L2 ^ 2 / seq.ηTilde =
          (96 * L2 ^ 2 / seq.ηg ^ 4) * seq.ηTilde ^ 2 * seq.ηTilde := by
        rw [mul_assoc 96, hpow]
        field_simp [hη.ne', hηg.ne']
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) hη_le_one
    have h3 : 48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ =
        (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (seq.ηg ^ 2 * seq.ρ₁)) *
          seq.ηTilde ^ 2 := by
      have hsq : (seq.τ : ℝ) ^ 2 * seq.α ^ 2 = (seq.ηTilde / seq.ηg) ^ 2 := by
        rw [← hατ_eq]; ring
      calc 48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁
          = 48 * (seq.τ : ℝ) * ((seq.τ : ℝ) ^ 2 * seq.α ^ 2) *
              FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := by ring
        _ = 48 * (seq.τ : ℝ) * (seq.ηTilde / seq.ηg) ^ 2 *
              FedSONMFSeq.L1_max L₁ ^ 2 / seq.ρ₁ := by rw [hsq]
        _ = (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (seq.ηg ^ 2 * seq.ρ₁)) *
              seq.ηTilde ^ 2 := by field_simp [hηg.ne', hρ₁.ne']
    linarith
  · -- b_1 = b1QuadCoeff * ηTilde^2
    rw [seq.b1_def, FedSONMFSeq.b1QuadCoeff]
    have hsq : (seq.τ : ℝ) ^ 2 * seq.α ^ 2 = (seq.ηTilde / seq.ηg) ^ 2 := by
      rw [← hατ_eq]; ring
    have heq : 48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 =
        (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2 := by
      calc 48 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2
          = 48 * (seq.τ : ℝ) * ((seq.τ : ℝ) ^ 2 * seq.α ^ 2) *
              FedSONMFSeq.L1_max L₁ ^ 2 := by ring
        _ = 48 * (seq.τ : ℝ) * (seq.ηTilde / seq.ηg) ^ 2 *
              FedSONMFSeq.L1_max L₁ ^ 2 := by rw [hsq]
        _ = (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) *
              seq.ηTilde ^ 2 := by field_simp [hηg.ne']
    exact heq.le
  · -- kappa ≤ kappaUpperBound
    rw [seq.kappa_def, FedSONMFSeq.kappaUpperBound]
    refine max_le (le_trans ?_ (le_max_left _ _))
      (max_le (le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _)))
        (le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))))
    · have hb2_eq : seq.b2 L₁ =
          (12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2 := by
        rw [seq.b2_def]
        have hsq : (seq.τ : ℝ) ^ 2 * seq.α ^ 2 = (seq.ηTilde / seq.ηg) ^ 2 := by
          rw [← hατ_eq]; ring
        calc 12 * (seq.τ : ℝ) ^ 3 * seq.α ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2
            = 12 * (seq.τ : ℝ) * ((seq.τ : ℝ) ^ 2 * seq.α ^ 2) *
                FedSONMFSeq.L1_max L₁ ^ 2 := by ring
          _ = 12 * (seq.τ : ℝ) * (seq.ηTilde / seq.ηg) ^ 2 *
                FedSONMFSeq.L1_max L₁ ^ 2 := by rw [hsq]
          _ = (12 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) *
                seq.ηTilde ^ 2 := by field_simp [hηg.ne']
      calc seq.b2 L₁ / seq.c1 L₁
          ≤ seq.b2 L₁ / (seq.ηTilde / 4) :=
            div_le_div_of_nonneg_left (by rw [seq.b2_def]; positivity) (by positivity) hc1_lb.le
        _ = (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) * seq.ηTilde := by
            rw [hb2_eq]; field_simp [hη.ne', hηg.ne']; ring
        _ ≤ (48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) * (1 / (10 * L2)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = 48 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (10 * L2 * seq.ηg ^ 2) := by
            field_simp [hL2.ne', hηg.ne']
    · calc seq.b3 L₁ / seq.c2 L₁
          ≤ seq.b3 L₁ / (seq.ηTilde⁻¹ / 2) :=
            div_le_div_of_nonneg_left (by rw [seq.b3_def]; positivity) (by positivity) hc2_lb.le
        _ = (24 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2) * seq.ηTilde := by
            rw [seq.b3_def]; field_simp [hη.ne']; ring
        _ ≤ (24 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2) * (1 / (10 * L2)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = 24 * (seq.τ : ℝ) * FedSONMFSeq.L1_max L₁ ^ 2 / (10 * L2) := by ring
    · have hb4_le : seq.b4 L₁ ≤
          24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / (100 * L2 ^ 2 * seq.ηg ^ 2) +
            2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2 := by
        rw [seq.b4_def]
        have hsq : seq.α ^ 2 * (seq.τ : ℝ) ^ 2 = (seq.ηTilde / seq.ηg) ^ 2 := by
          rw [← hατ_eq]; ring
        have hfirst : 24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2 =
            (24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) * seq.ηTilde ^ 2 := by
          calc 24 * seq.α ^ 2 * (seq.τ : ℝ) ^ 4 * FedSONMFSeq.L1_max L₁ ^ 2
              = 24 * (seq.α ^ 2 * (seq.τ : ℝ) ^ 2) * (seq.τ : ℝ) ^ 2 *
                  FedSONMFSeq.L1_max L₁ ^ 2 := by ring
            _ = 24 * (seq.ηTilde / seq.ηg) ^ 2 * (seq.τ : ℝ) ^ 2 *
                  FedSONMFSeq.L1_max L₁ ^ 2 := by rw [hsq]
            _ = (24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) *
                  seq.ηTilde ^ 2 := by field_simp [hηg.ne']
        rw [hfirst]
        have h1 := mul_le_mul_of_nonneg_left hη_sq_le
          (by positivity : 0 ≤ 24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2)
        have h1_rew : (24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / seq.ηg ^ 2) *
            (1 / (100 * L2 ^ 2)) =
            24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / (100 * L2 ^ 2 * seq.ηg ^ 2) := by
          field_simp [hL2.ne', hηg.ne']
        linarith
      calc seq.b4 L₁ / seq.c3 L₁
          ≤ seq.b4 L₁ / (seq.ρ₁ / (16 * seq.L3_max ^ 2)) :=
            div_le_div_of_nonneg_left (by rw [seq.b4_def]; positivity) (by positivity) hc3_lb
        _ = (16 * seq.L3_max ^ 2 / seq.ρ₁) * seq.b4 L₁ := by
            field_simp [hρ₁.ne', hL3.ne']
        _ ≤ (16 * seq.L3_max ^ 2 / seq.ρ₁) *
              (24 * (seq.τ : ℝ) ^ 2 * FedSONMFSeq.L1_max L₁ ^ 2 / (100 * L2 ^ 2 * seq.ηg ^ 2) +
                2 * seq.ρ₁ ^ 2 / seq.L3_minPos ^ 2) :=
            mul_le_mul_of_nonneg_left hb4_le (by positivity)

/-- Explicit combined stationarity scaling estimate
`T⁻¹ ∑_{s=1}^T R^s ≤ C_0 / (T \tilde{η}) + C_1 \tilde{η} c_h^2`, where `C_0` and `C_1` depend only
on `τ, η_g, ρ_1, L_{1,a}, L_{3,a}, L_{3,i}` and `Φ^1 - \underline{Φ}` (hence vanishing as
`\tilde{η} → 0` and `T \tilde{η} → ∞`). -/
theorem theorem3_combined_scaling_bound
    (htraj : IsAlg2Trajectory seq) (hL₁ : HasCrossULip seq L₁)
    (hmin : HasBasisGlobalMin seq) (hch : HasBoundedAnalysisProxSubgrad seq ch)
    (hparam : Alg2ParamConditions seq L₁) (hL3 : 0 < seq.L3_max) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s ≤
      ((4 + seq.kappaUpperBound L₁ / (10 * L2)) * (seq.lyapunov 1 - seq.lyapunovInf)) /
        ((T : ℝ) * seq.ηTilde) +
      (4 * seq.c4QuadCoeff L₁ +
        (seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) / (10 * L2)) *
        seq.ηTilde * ch ^ 2 := by
  rcases theorem3_asymptotic_scaling htraj hparam hL3 with ⟨hc1_lb, _, hc4_ub, hb1_ub, hκ_ub⟩
  have hη : 0 < seq.ηTilde := htraj.ηTilde_pos
  have hL2 : 0 < L2 := L2_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hη_le : seq.ηTilde ≤ 1 / (10 * L2) := (alg2ParamConditions_iff.1 hparam).2.1
  have hc1_pos : 0 < seq.c1 L₁ := c1_pos htraj hparam
  have hc4_nn : 0 ≤ seq.c4 L₁ := c4_nonneg htraj
  have hΦ_nn : 0 ≤ seq.lyapunov 1 - seq.lyapunovInf :=
    sub_nonneg.2 (seq.lyapunovInf_le htraj le_rfl)
  have hκ_nn : 0 ≤ seq.kappa L₁ := by
    have h0 : 0 ≤ seq.b2 L₁ / seq.c1 L₁ := by
      rw [seq.b2_def]; exact div_nonneg (by positivity) hc1_pos.le
    rw [seq.kappa_def]; exact h0.trans (le_max_left _ _)
  have hκU_nn : 0 ≤ seq.kappaUpperBound L₁ := hκ_nn.trans hκ_ub
  have hc4Q_nn : 0 ≤ seq.c4QuadCoeff L₁ := by
    have hηg := htraj.ηg_pos.le; have hρ₁ := htraj.ρ₁_pos.le
    rw [FedSONMFSeq.c4QuadCoeff]; positivity
  have hb1Q_nn : 0 ≤ seq.b1QuadCoeff L₁ := by
    have hηg := htraj.ηg_pos.le
    rw [FedSONMFSeq.b1QuadCoeff]; positivity
  have hinv_c1 : (seq.c1 L₁)⁻¹ ≤ 4 / seq.ηTilde := by
    have hpos : 0 < seq.ηTilde / 4 := by positivity
    calc (seq.c1 L₁)⁻¹ ≤ (seq.ηTilde / 4)⁻¹ := inv_anti₀ hpos hc1_lb.le
      _ = 4 / seq.ηTilde := by field_simp [hη.ne']
  have hκ_div : seq.kappa L₁ ≤ (seq.kappaUpperBound L₁ / (10 * L2)) / seq.ηTilde := by
    rw [le_div_iff₀ hη]
    calc seq.kappa L₁ * seq.ηTilde
        ≤ seq.kappaUpperBound L₁ * (1 / (10 * L2)) :=
          mul_le_mul hκ_ub hη_le hη.le hκU_nn
      _ = seq.kappaUpperBound L₁ / (10 * L2) := by ring
  have hterm_init :
      ((seq.c1 L₁)⁻¹ + seq.kappa L₁) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) ≤
      ((4 + seq.kappaUpperBound L₁ / (10 * L2)) * (seq.lyapunov 1 - seq.lyapunovInf)) /
        ((T : ℝ) * seq.ηTilde) := by
    have hsum : (seq.c1 L₁)⁻¹ + seq.kappa L₁ ≤
        (4 + seq.kappaUpperBound L₁ / (10 * L2)) / seq.ηTilde := by
      calc (seq.c1 L₁)⁻¹ + seq.kappa L₁
          ≤ 4 / seq.ηTilde + (seq.kappaUpperBound L₁ / (10 * L2)) / seq.ηTilde :=
            add_le_add hinv_c1 hκ_div
        _ = (4 + seq.kappaUpperBound L₁ / (10 * L2)) / seq.ηTilde := by ring
    have hmul := mul_le_mul_of_nonneg_right hsum hΦ_nn
    have hdiv := div_le_div_of_nonneg_right hmul hT_pos.le
    refine hdiv.trans_eq ?_
    field_simp [hT_pos.ne', hη.ne']
  have hc4_div_c1 : seq.c4 L₁ / seq.c1 L₁ ≤ 4 * seq.c4QuadCoeff L₁ * seq.ηTilde := by
    calc seq.c4 L₁ / seq.c1 L₁
        = seq.c4 L₁ * (seq.c1 L₁)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (seq.c4QuadCoeff L₁ * seq.ηTilde ^ 2) * (4 / seq.ηTilde) :=
          mul_le_mul hc4_ub hinv_c1 (inv_nonneg.2 hc1_pos.le) (by positivity)
      _ = 4 * seq.c4QuadCoeff L₁ * seq.ηTilde := by field_simp [hη.ne']
  have hκc4_b1 : seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁ ≤
      ((seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) / (10 * L2)) *
        seq.ηTilde := by
    have h1 : seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁ ≤
        (seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) * seq.ηTilde ^ 2 := by
      have hkc4 : seq.kappa L₁ * seq.c4 L₁ ≤
          seq.kappaUpperBound L₁ * (seq.c4QuadCoeff L₁ * seq.ηTilde ^ 2) :=
        mul_le_mul hκ_ub hc4_ub hc4_nn hκU_nn
      linarith
    have h2 : seq.ηTilde ^ 2 ≤ (1 / (10 * L2)) * seq.ηTilde := by
      calc seq.ηTilde ^ 2 = seq.ηTilde * seq.ηTilde := sq _
        _ ≤ (1 / (10 * L2)) * seq.ηTilde := mul_le_mul_of_nonneg_right hη_le hη.le
    calc seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁
        ≤ (seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) * seq.ηTilde ^ 2 := h1
      _ ≤ (seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) *
            ((1 / (10 * L2)) * seq.ηTilde) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) / (10 * L2)) *
            seq.ηTilde := by ring
  have hterm_err :
      (seq.c4 L₁ / seq.c1 L₁ + seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 ≤
      (4 * seq.c4QuadCoeff L₁ +
        (seq.kappaUpperBound L₁ * seq.c4QuadCoeff L₁ + seq.b1QuadCoeff L₁) / (10 * L2)) *
        seq.ηTilde * ch ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith
  exact (theorem3_combined_convergence htraj hL₁ hmin hch hparam hT).trans
    (add_le_add hterm_init hterm_err)

end MainTheorems

end Papers.arxiv_2610_21455
