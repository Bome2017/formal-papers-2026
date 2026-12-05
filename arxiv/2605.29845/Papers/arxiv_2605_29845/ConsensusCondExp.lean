module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.StochasticSequences
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.QuantizerMoments
public import Papers.arxiv_2605_29845.ConsensusNorms

/-!
# Conditional Expectations, Measurability, and Integrability for Consensus Contractions

Formalizes the shared measurability, integrability, conditional zero-mean cross-term, conditional
quantization-variance, and general Lyapunov conditional contraction step lemmas used in Steps I–II
of the convergence analysis for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `integrable_finset_sum_real`, `integrable_centered_norm_sq`,
  `integrable_linear_step_norm_sq_of_init`: finite-sum, centered-norm, and inductive second-moment
  integrability helpers.
- `condExp_mul_quantNoiseMat_inner_eq_zero`, `condExp_mul_quantNoiseMat_fst_inner_eq_zero`,
  `condExp_mul_quantNoiseMat_snd_inner_eq_zero`: conditional zero-mean inner-product identities
  against quantization noise matrices.
- `condExp_matLyapSq_mul_quantNoiseMat_le`, `condExp_matLyapSq_mul_quantNoiseMat_fst_le`,
  `condExp_matLyapSq_mul_quantNoiseMat_snd_le`, `integrable_matLyapSq_mul_quantNoiseMat`:
  integrability and conditional second-moment bounds for Lyapunov-weighted quantization noise.
- `measurable_matLyapSq_of_fun`, `measurable_sum_smul_norm_sq`, `measurable_psiConsensusMat`,
  `measurable_thetaConsensusMat`, `measurable_psiLyapError`, `measurable_thetaLyapError`,
  `integrable_psiLyapError`, `integrable_thetaLyapError`: measurability and integrability of
  consensus error matrices and Lyapunov functionals.
- `condExp_matLyapSq_contraction_step`: general conditional contraction inequality decomposing
  one-step Lyapunov errors into main contraction, zero-mean martingale noise, and remainder.

## Source correspondence

- `...tex`: Appendix Steps I–II conditional expectation bounds.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal
open scoped Matrix.Norms.L2Operator

noncomputable section

section IntegrabilityAndMeasurabilityHelpers

/-- Finite sums of integrable real-valued functions are integrable. -/
lemma integrable_finset_sum_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Measurability of the matrix Lyapunov quadratic form as a function of matrix entries. -/
lemma measurable_matLyapSq_of_fun {m d : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) :
    Measurable (fun W : Fin m → Fin d → ℝ ↦ matLyapSq M (Matrix.of W)) := by
  have heq : (fun W : Fin m → Fin d → ℝ ↦ matLyapSq M (Matrix.of W)) =
      fun W : Fin m → Fin d → ℝ ↦
        ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m, W i ℓ * (M i r * W r ℓ) := by
    ext W
    rw [matLyapSq_of_posSemidef hM]
    simp only [Matrix.of_apply]
  rw [heq]
  have hcoord : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun W : Fin m → Fin d → ℝ ↦ W i ℓ) :=
    fun i ℓ ↦ (measurable_pi_apply ℓ).comp (measurable_pi_apply i)
  exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun r _ ↦
        (hcoord i ℓ).mul (measurable_const.mul (hcoord r ℓ))

/-- Measurability of squared norms of fixed linear combinations of measurable differences. -/
lemma measurable_sum_smul_norm_sq {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : Fin m → ℝ) {q y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hq : ∀ j, Measurable (q j)) (hy : ∀ j, Measurable (y j)) :
    Measurable (fun ω ↦ ‖∑ j : Fin m, c j • (q j ω - y j ω)‖ ^ 2) := by
  have heq : (fun ω ↦ ‖∑ j : Fin m, c j • (q j ω - y j ω)‖ ^ 2) =
      fun ω ↦ ∑ ℓ : Fin d, (∑ j : Fin m, c j * (q j ω - y j ω).ofLp ℓ) ^ 2 := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [WithLp.ofLp_sum, Real.norm_eq_abs]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
        ((hq j).sub (hy j)))).pow_const 2

/-- Entrywise measurability of the gradient-tracker consensus error matrix. -/
lemma measurable_psiConsensusMat {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, Measurable[mΩ] (y j)) :
    Measurable[mΩ] (fun ω : Ω ↦ fun (i : Fin m) (ℓ : Fin d) ↦
      psiConsensusMat R C hRC (fun j ↦ y j ω) i ℓ) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦ ?_
  simp only [psiConsensusMat_apply, agentAvgPsi_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  exact (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
    (hy i)).sub (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp (hy j))))

/-- Entrywise measurability of the iterate consensus error matrix. -/
lemma measurable_thetaConsensusMat {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (u : Fin m → ℝ) {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ j, Measurable[mΩ] (y j)) :
    Measurable[mΩ] (fun ω : Ω ↦ fun (i : Fin m) (ℓ : Fin d) ↦
      thetaConsensusMat u (fun j ↦ y j ω) i ℓ) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦ ?_
  simp only [thetaConsensusMat_apply, agentAvgTheta_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  exact (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
    (hy i)).sub (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp (hy j))))

/-- Measurability of the squared Lyapunov consensus error for gradient trackers. -/
lemma measurable_psiLyapError {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hy : ∀ j, Measurable[mΩ] (y j)) :
    Measurable[mΩ] (fun ω ↦ psiLyapError R C hRC (fun j ↦ y j ω)) := by
  have heq : (fun ω ↦ psiLyapError R C hRC (fun j ↦ y j ω)) =
      (fun W ↦ matLyapSq (lyapC R C hRC) (Matrix.of W)) ∘
        (fun ω i ℓ ↦ psiConsensusMat R C hRC (fun j ↦ y j ω) i ℓ) := by
    ext ω
    rw [psiLyapError_eq_matLyapSq]
    rfl
  rw [heq]
  exact (measurable_matLyapSq_of_fun (lyapC_posDef hRC).posSemidef).comp
    (measurable_psiConsensusMat hRC hy)

/-- Measurability of the squared Lyapunov consensus error for iterates. -/
lemma measurable_thetaLyapError {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (u : Fin m → ℝ) {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ j, Measurable[mΩ] (y j)) :
    Measurable[mΩ] (fun ω ↦ thetaLyapError R C hRC u (fun j ↦ y j ω)) := by
  have heq : (fun ω ↦ thetaLyapError R C hRC u (fun j ↦ y j ω)) =
      (fun W ↦ matLyapSq (lyapR R C hRC) (Matrix.of W)) ∘
        (fun ω i ℓ ↦ thetaConsensusMat u (fun j ↦ y j ω) i ℓ) := by
    ext ω
    rw [thetaLyapError_eq_matLyapSq]
    rfl
  rw [heq]
  exact (measurable_matLyapSq_of_fun (lyapR_posDef hRC).posSemidef).comp
    (measurable_thetaConsensusMat u hy)

/-- Integrability of the squared norm of vectors centered around a weighted average. -/
lemma integrable_centered_norm_sq {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (a w : Fin m → ℝ) {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_meas : ∀ j, Measurable (y j)) (hy_int : ∀ j, Integrable (fun ω ↦ ‖y j ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ∑ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2) μ := by
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin m, ‖y j ω‖ ^ 2
  have hs_int : Integrable S μ := integrable_finset_sum_real Finset.univ fun j _ ↦ hy_int j
  have hmeas_sum : Measurable (fun ω ↦ ∑ j : Fin m, w j • y j ω) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (hy_meas j).const_smul (w j)
  have hmeas : Measurable (fun ω ↦
      ∑ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hy_meas i).sub (hmeas_sum.const_smul (a i))).norm.pow_const 2
  let c : ℝ := 2 * (∑ i : Fin m, a i ^ 2) * (∑ j : Fin m, w j ^ 2)
  have hdom : Integrable (fun ω ↦ 2 * S ω + c * S ω) μ := by
    have h1 : Integrable (fun ω ↦ 2 * S ω) μ := hs_int.const_mul 2
    have h2 : Integrable (fun ω ↦ c * S ω) μ := hs_int.const_mul c
    exact h1.add h2
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hw_sq : ‖∑ j : Fin m, w j • y j ω‖ ^ 2 ≤
      (∑ j : Fin m, w j ^ 2) * S ω := by
    calc ‖∑ j : Fin m, w j • y j ω‖ ^ 2
        ≤ (∑ j : Fin m, |w j| * ‖y j ω‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])) 2
      _ ≤ (∑ j : Fin m, |w j| ^ 2) * ∑ j : Fin m, ‖y j ω‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |w j|) (fun j ↦ ‖y j ω‖)
      _ = (∑ j : Fin m, w j ^ 2) * S ω := by simp [S, sq_abs]
  have hterm : ∀ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2 ≤
      2 * (‖y i ω‖ ^ 2 + a i ^ 2 * ‖∑ j : Fin m, w j • y j ω‖ ^ 2) := by
    intro i
    have htri : ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ≤
        ‖y i ω‖ + |a i| * ‖∑ j : Fin m, w j • y j ω‖ :=
      (norm_sub_le (y i ω) (a i • ∑ j : Fin m, w j • y j ω)).trans_eq
        (by rw [norm_smul, Real.norm_eq_abs])
    have hsq2 : (‖y i ω‖ + |a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2 ≤
        2 * (‖y i ω‖ ^ 2 + (|a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2) := by
      have hid : (‖y i ω‖ + |a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2 +
          (‖y i ω‖ - |a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2 =
          2 * (‖y i ω‖ ^ 2 + (|a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2) := by ring
      linarith [sq_nonneg (‖y i ω‖ - |a i| * ‖∑ j : Fin m, w j • y j ω‖)]
    calc ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2
        ≤ (‖y i ω‖ + |a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (‖y i ω‖ ^ 2 + (|a i| * ‖∑ j : Fin m, w j • y j ω‖) ^ 2) := hsq2
      _ = 2 * (‖y i ω‖ ^ 2 + a i ^ 2 * ‖∑ j : Fin m, w j • y j ω‖ ^ 2) := by
          rw [mul_pow, sq_abs]
  have hsum_le : ∑ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2 ≤
      2 * S ω + 2 * (∑ i : Fin m, a i ^ 2) * ‖∑ j : Fin m, w j • y j ω‖ ^ 2 := by
    calc ∑ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2
        ≤ ∑ i : Fin m, 2 * (‖y i ω‖ ^ 2 + a i ^ 2 * ‖∑ j : Fin m, w j • y j ω‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 2 * S ω + 2 * (∑ i : Fin m, a i ^ 2) * ‖∑ j : Fin m, w j • y j ω‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [S]; ring
  have hsum_a_nn : 0 ≤ 2 * ∑ i : Fin m, a i ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ∑ i : Fin m, ‖y i ω - a i • ∑ j : Fin m, w j • y j ω‖ ^ 2
      ≤ 2 * S ω + 2 * (∑ i : Fin m, a i ^ 2) * ‖∑ j : Fin m, w j • y j ω‖ ^ 2 := hsum_le
    _ ≤ 2 * S ω + 2 * (∑ i : Fin m, a i ^ 2) * ((∑ j : Fin m, w j ^ 2) * S ω) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hw_sq hsum_a_nn) (2 * S ω)
    _ = 2 * S ω + c * S ω := by dsimp [c]; ring

/-- Integrability of the squared Lyapunov consensus error for gradient trackers. -/
lemma integrable_psiLyapError {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : ∀ j, Measurable (y j))
    (hy_int : ∀ j, Integrable (fun ω ↦ ‖y j ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ psiLyapError R C hRC (fun j ↦ y j ω)) μ := by
  have hbase := integrable_centered_norm_sq (rightPerronVec R C hRC)
    (fun _ : Fin m ↦ (1 / (m : ℝ))) hy_meas hy_int
  refine (hbase.const_mul (deltaC2 R C hRC ^ 2)).mono'
    (measurable_psiLyapError hRC hy_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (psiLyapError_nonneg _ _ _ _)]
  refine (psiLyapError_le_deltaC2_sq_mul_sum_sq R C hRC _).trans_eq ?_
  simp only [agentAvgPsi_apply, Finset.smul_sum, smul_smul]

/-- Integrability of the squared Lyapunov consensus error for iterates. -/
lemma integrable_thetaLyapError {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (u : Fin m → ℝ) {y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_meas : ∀ j, Measurable (y j)) (hy_int : ∀ j, Integrable (fun ω ↦ ‖y j ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ thetaLyapError R C hRC u (fun j ↦ y j ω)) μ := by
  have hbase := integrable_centered_norm_sq (fun _ : Fin m ↦ (1 : ℝ))
    (fun j : Fin m ↦ (1 / (m : ℝ)) * u j) hy_meas hy_int
  refine (hbase.const_mul (deltaR2 R C hRC ^ 2)).mono'
    (measurable_thetaLyapError hRC u hy_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (thetaLyapError_nonneg _ _ _ _ _)]
  refine (thetaLyapError_le_deltaR2_sq_mul_sum_sq R C hRC u _).trans_eq ?_
  simp only [agentAvgTheta_apply, Finset.smul_sum, smul_smul, one_mul]

/-- Inductive second-moment integrability for processes with linear step-norm growth. -/
lemma integrable_linear_step_norm_sq_of_init {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {y : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy0 : ∀ i : Fin m, Integrable (fun ω ↦ ‖y 0 i ω‖ ^ 2) μ)
    (hy_meas : ∀ t i, Measurable (fun ω ↦ ‖y (t + 1) i ω‖ ^ 2))
    (hstep : ∀ t i, ∃ (c_self c_rest : ℝ),
      Integrable (fun ω ↦ c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖y t j ω‖ ^ 2 + c_rest) μ →
      ∀ᵐ ω ∂μ, ‖y (t + 1) i ω‖ ^ 2 ≤
        2 * (c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖y t j ω‖ ^ 2 + c_rest)) :
    ∀ (t : ℕ) (i : Fin m), Integrable (fun ω ↦ ‖y t i ω‖ ^ 2) μ := by
  intro t
  induction t with
  | zero => exact hy0
  | succ t ih =>
    intro i
    obtain ⟨c_self, c_rest, hbound⟩ := hstep t i
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin m, ‖y t j ω‖ ^ 2) μ :=
      integrable_finset_sum_real Finset.univ fun j _ ↦ ih j
    have hdom_base : Integrable (fun ω ↦
        c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖y t j ω‖ ^ 2 + c_rest) μ :=
      (hsum_int.const_mul _).add (integrable_const _)
    refine (hdom_base.const_mul 2).mono' (hy_meas t i).aestronglyMeasurable ?_
    filter_upwards [hbound hdom_base] with ω hω
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω

end IntegrabilityAndMeasurabilityHelpers

section ConditionalQuantizerAndContraction

/-- General conditional zero-mean inner product against a linear transform of `quantNoiseMat`. -/
lemma condExp_mul_quantNoiseMat_inner_eq_zero {m d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (t : ℕ) (M A B : Matrix (Fin m) (Fin m) ℝ)
    {θ ψ q y : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ r, Measurable (θ r)) (hψ_meas : ∀ r, Measurable (ψ r))
    (U : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → Fin d → ℝ)
    (hU_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ U x.1 x.2))
    (hU_int : ∀ (r : Fin m) (ℓ : Fin d),
      Integrable (fun ω ↦ |U (fun j ↦ θ j ω) (fun j ↦ ψ j ω) r ℓ|) μ)
    (hinner : ∀ (g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
        Fin m → EuclideanSpace ℝ (Fin d)),
      Measurable (fun x : (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g x.1 x.2) →
      (∀ j, Integrable (fun ω ↦ ‖g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j‖) μ) →
      μ[fun ω ↦ ∑ j : Fin m,
          ⟪g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j, q j ω - y j ω⟫_ℝ | ℱ t] =ᵐ[μ] 0) :
    μ[fun ω ↦ ∑ ℓ : Fin d,
        ⟪M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U (fun j ↦ θ j ω) (fun j ↦ ψ j ω) r ℓ),
          WithLp.toLp 2 fun i ↦
            (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω)) i ℓ⟫_ℝ | ℱ t]
      =ᵐ[μ] 0 := by
  let g : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d) :=
    fun a b j ↦ WithLp.toLp 2 fun ℓ : Fin d ↦
      ∑ i : Fin m, noiseCoeff A B i j *
        (M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U a b r ℓ)).ofLp i
  have hlin_entry : ∀ (a b : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ℓ : Fin d),
      (M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U a b r ℓ)).ofLp i =
        ∑ r : Fin m, M i r * U a b r ℓ := by
    intro a b i ℓ; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct]
  have hg_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ g x.1 x.2) := by
    refine Measurable.of_eval fun j ↦ (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (Measurable.of_eval fun ℓ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ?_)
    have hsub : (fun x :
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        (M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U x.1 x.2 r ℓ)).ofLp i) =
        fun x ↦ ∑ r : Fin m, M i r * U x.1 x.2 r ℓ :=
      funext fun x ↦ hlin_entry x.1 x.2 i ℓ
    rw [hsub]
    exact Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul
      ((measurable_pi_apply ℓ).comp ((measurable_pi_apply r).comp hU_meas))
  have hg_int : ∀ j : Fin m,
      Integrable (fun ω ↦ ‖g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j‖) μ := by
    intro j
    have hbound : ∀ ω : Ω, ‖g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j‖ ≤
        ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m,
          |noiseCoeff A B i j * M i r| * |U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ| := by
      intro ω
      refine (norm_le_vecL1Norm _).trans ?_
      rw [vecL1Norm_apply]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      dsimp [g]
      calc |∑ i : Fin m, noiseCoeff A B i j *
              (M.toEuclideanLin (WithLp.toLp 2 fun r ↦
                U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ)).ofLp i|
          ≤ ∑ i : Fin m, |noiseCoeff A B i j *
              (M.toEuclideanLin (WithLp.toLp 2 fun r ↦
                U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ)).ofLp i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ r : Fin m,
              |noiseCoeff A B i j * M i r| * |U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [hlin_entry, Finset.mul_sum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun r _ ↦ by rw [← mul_assoc, abs_mul])
    have hint_dom : Integrable (fun ω ↦ ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m,
        |noiseCoeff A B i j * M i r| * |U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ|) μ :=
      integrable_finset_sum_real Finset.univ fun ℓ _ ↦
        integrable_finset_sum_real Finset.univ fun i _ ↦
          integrable_finset_sum_real Finset.univ fun r _ ↦ (hU_int r ℓ).const_mul _
    exact hint_dom.mono' (((measurable_pi_apply j).comp
      (hg_meas.comp ((Measurable.of_eval hθ_meas).prodMk
        (Measurable.of_eval hψ_meas)))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hbound ω)
  have heq : (fun ω ↦ ∑ ℓ : Fin d,
      ⟪M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U (fun j ↦ θ j ω) (fun j ↦ ψ j ω) r ℓ),
        WithLp.toLp 2 fun i ↦
          (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω)) i ℓ⟫_ℝ) =
      fun ω ↦ ∑ j : Fin m, ⟪g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j, q j ω - y j ω⟫_ℝ := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_quantNoiseMat_entry]
    let mEntry : Fin m → Fin d → ℝ := fun i ℓ ↦
      (M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U (fun s ↦ θ s ω) (fun s ↦ ψ s ω) r ℓ)).ofLp i
    calc ∑ ℓ : Fin d, ∑ i : Fin m,
            (∑ j : Fin m, noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ) * mEntry i ℓ
        = ∑ i : Fin m, ∑ ℓ : Fin d, ∑ j : Fin m,
            mEntry i ℓ * (noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin m, ∑ ℓ : Fin d, ∑ i : Fin m,
            mEntry i ℓ * (noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ) := by
          have h1 : ∀ i : Fin m,
              (∑ ℓ : Fin d, ∑ j : Fin m,
                mEntry i ℓ * (noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ)) =
              ∑ j : Fin m, ∑ ℓ : Fin d,
                mEntry i ℓ * (noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ) :=
            fun _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ ℓ : Fin d,
            (q j ω - y j ω).ofLp ℓ * (g (fun r ↦ θ r ω) (fun r ↦ ψ r ω) j).ofLp ℓ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
          dsimp [g, mEntry]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact hinner g hg_meas hg_int

/-- Conditional zero-mean inner product against the `qθ` quantization noise matrix. -/
lemma condExp_mul_quantNoiseMat_fst_inner_eq_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    (M A B : Matrix (Fin m) (Fin m) ℝ)
    (U : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → Fin d → ℝ)
    (hU_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ U x.1 x.2))
    (hU_int : ∀ (r : Fin m) (ℓ : Fin d),
      Integrable (fun ω ↦ |U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ|) μ) :
    μ[fun ω ↦ ∑ ℓ : Fin d,
        ⟪M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ),
          WithLp.toLp 2 fun i ↦
            (A * quantNoiseMat B (fun j ↦ qθ t j ω) (fun j ↦ θ t j ω)) i ℓ⟫_ℝ | ℱ t]
      =ᵐ[μ] 0 := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  exact condExp_mul_quantNoiseMat_inner_eq_zero t M A B
    (fun r ↦ (hp.1 t r).measurable.mono (ℱ.le t) le_rfl)
    (fun r ↦ (hp.2.1 t r).measurable.mono (ℱ.le t) le_rfl)
    U hU_meas hU_int (condExp_quantizer_theta_inner_eq_zero hProc hParams t)

/-- Conditional zero-mean inner product against the `qψ` quantization noise matrix. -/
lemma condExp_mul_quantNoiseMat_snd_inner_eq_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    (M A B : Matrix (Fin m) (Fin m) ℝ)
    (U : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → Fin d → ℝ)
    (hU_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ U x.1 x.2))
    (hU_int : ∀ (r : Fin m) (ℓ : Fin d),
      Integrable (fun ω ↦ |U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ|) μ) :
    μ[fun ω ↦ ∑ ℓ : Fin d,
        ⟪M.toEuclideanLin (WithLp.toLp 2 fun r ↦ U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ),
          WithLp.toLp 2 fun i ↦
            (A * quantNoiseMat B (fun j ↦ qψ t j ω) (fun j ↦ ψ t j ω)) i ℓ⟫_ℝ | ℱ t]
      =ᵐ[μ] 0 := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  exact condExp_mul_quantNoiseMat_inner_eq_zero t M A B
    (fun r ↦ (hp.1 t r).measurable.mono (ℱ.le t) le_rfl)
    (fun r ↦ (hp.2.1 t r).measurable.mono (ℱ.le t) le_rfl)
    U hU_meas hU_int (condExp_quantizer_psi_inner_eq_zero hProc hParams t)

/-- Conditional second-moment bound for `matLyapSq M (A * quantNoiseMat B q y)`. -/
lemma condExp_matLyapSq_mul_quantNoiseMat_le {m d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {d0 sigma : Fin m → ℝ} (hd0_pos : ∀ j, 0 < d0 j) (t : ℕ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (A B : Matrix (Fin m) (Fin m) ℝ)
    {y q : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_meas : ∀ j, Measurable (y j)) (hq_meas : ∀ j, Measurable (q j))
    (hae_coord : ∀ᵐ ω ∂μ, ∀ (j : Fin m) (ℓ : Fin d),
      |(q j ω - y j ω).ofLp ℓ| ≤ quantStepsize (d0 j) (sigma j) t)
    (hce_var : ∀ c : Fin m → ℝ,
      μ[fun ω ↦ ‖∑ j : Fin m, c j • (q j ω - y j ω)‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦
        ∑ j : Fin m, c j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))) :
    μ[fun ω ↦ matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω)) | ℱ t]
      ≤ᵐ[μ] fun _ ↦ ‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
        noiseCoeff A B i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4)) := by
  let cM : ℝ := ‖M‖
  let dt : Fin m → ℝ := fun j ↦ quantStepsize (d0 j) (sigma j) t
  let term : Fin m → Ω → ℝ := fun i ω ↦
    ‖∑ j : Fin m, noiseCoeff A B i j • (q j ω - y j ω)‖ ^ 2
  have hterm_int : ∀ i : Fin m, Integrable (term i) μ := by
    intro i
    let B_i : ℝ := ∑ j : Fin m, |noiseCoeff A B i j| * Real.sqrt (d : ℝ) * dt j
    have hmeas := measurable_sum_smul_norm_sq (fun j ↦ noiseCoeff A B i j) hq_meas hy_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable (B_i ^ 2) ?_
    filter_upwards [hae_coord] with ω hω
    have hnorm : ‖∑ j : Fin m, noiseCoeff A B i j • (q j ω - y j ω)‖ ≤ B_i := by
      calc ‖∑ j : Fin m, noiseCoeff A B i j • (q j ω - y j ω)‖
          ≤ ∑ j : Fin m, |noiseCoeff A B i j| * ‖q j ω - y j ω‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ B_i := Finset.sum_le_sum fun j _ ↦ by
            have hj_norm := norm_sub_le_sqrt_dim_mul_quantStepsize (hd0_pos j).le t (hω j)
            nlinarith [abs_nonneg (noiseCoeff A B i j)]
    dsimp [term]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  let f_sum : Ω → ℝ := fun ω ↦ ∑ i : Fin m, term i ω
  have hf_sum_int : Integrable f_sum μ :=
    integrable_finset_sum_real Finset.univ fun i _ ↦ hterm_int i
  have hpwise : ∀ ω : Ω,
      matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω)) ≤ cM * f_sum ω := by
    intro ω
    refine (matLyapSq_le_l2_opNorm_mul_frob hM _).trans_eq ?_
    dsimp [cM]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow := mul_quantNoiseMat_row_vec A B (fun j ↦ q j ω) (fun j ↦ y j ω) i
    have hsq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) hrow
    simpa [term, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using hsq
  have hlhs_meas : Measurable (fun ω : Ω ↦
      matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) := by
    let entry : Fin m → Fin d → Ω → ℝ := fun i ℓ ω ↦
      ∑ j : Fin m, noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ
    have hentry_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (entry i ℓ) := fun i ℓ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
          ((hq_meas j).sub (hy_meas j)))
    have heq : (fun ω : Ω ↦
        matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) =
        fun ω ↦ ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m,
          entry i ℓ ω * (M i r * entry r ℓ ω) := by
      ext ω
      rw [matLyapSq_of_posSemidef hM]
      simp only [mul_quantNoiseMat_entry]
      rfl
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun r _ ↦
          (hentry_meas i ℓ).mul (measurable_const.mul (hentry_meas r ℓ))
  have hlhs_int : Integrable (fun ω ↦
      matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) μ :=
    (hf_sum_int.const_mul cM).mono' hlhs_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]
        exact hpwise ω)
  have hf_eq : f_sum = ∑ i : Fin m, term i := by ext ω; simp [f_sum]
  have hce_sum : μ[f_sum | ℱ t] =ᵐ[μ] fun ω ↦ ∑ i : Fin m, μ[term i | ℱ t] ω := by
    rw [hf_eq]
    exact (MeasureTheory.condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ hterm_int i) (ℱ t)).mono fun ω h ↦ by simpa only [Finset.sum_apply] using h
  have hce_mono :=
    condExp_mono (m := ℱ t) hlhs_int (hf_sum_int.const_mul cM) (ae_of_all _ hpwise)
  have hce_term : ∀ᵐ ω ∂μ, ∀ i : Fin m, μ[term i | ℱ t] ω ≤
      ∑ j : Fin m, noiseCoeff A B i j ^ 2 * ((d : ℝ) * (dt j ^ 2 / 4)) :=
    ae_all_iff.mpr fun i ↦ hce_var (fun j ↦ noiseCoeff A B i j)
  have hce_smul : μ[fun ω' ↦ cM * f_sum ω' | ℱ t] =ᵐ[μ] fun ω' ↦ cM * μ[f_sum | ℱ t] ω' :=
    MeasureTheory.condExp_smul cM f_sum (ℱ t)
  filter_upwards [hce_mono, hce_smul, hce_sum, hce_term] with ω h1 h2 h3 h4
  have h1' : μ[fun ω' ↦
        matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω') (fun j ↦ y j ω')) | ℱ t] ω ≤
      μ[fun ω' ↦ cM * f_sum ω' | ℱ t] ω := h1
  calc μ[fun ω' ↦
          matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω') (fun j ↦ y j ω')) | ℱ t] ω
      ≤ cM * μ[f_sum | ℱ t] ω := h1'.trans_eq h2
    _ = cM * ∑ i : Fin m, μ[term i | ℱ t] ω := by rw [h3]
    _ ≤ cM * ∑ i : Fin m, ∑ j : Fin m,
          noiseCoeff A B i j ^ 2 * ((d : ℝ) * (dt j ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h4 i) (norm_nonneg M)

/-- Conditional second-moment bound for `matLyapSq M (A * quantNoiseMat B (qθ t) (θ t))`. -/
lemma condExp_matLyapSq_mul_quantNoiseMat_fst_le {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (A B : Matrix (Fin m) (Fin m) ℝ) :
    μ[fun ω ↦ matLyapSq M (A * quantNoiseMat B (fun j ↦ qθ t j ω) (fun j ↦ θ t j ω)) | ℱ t]
      ≤ᵐ[μ] fun _ ↦ ‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
        noiseCoeff A B i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4)) := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  exact condExp_matLyapSq_mul_quantNoiseMat_le (isValidAlgoParams_iff.mp hParams).2.2.2.1 t hM A B
    (fun j ↦ (hp.1 t j).measurable.mono (ℱ.le t) le_rfl)
    (hp.2.2.1 t)
    (ae_quantizer_theta_coord_sub_le hProc hParams t)
    (condExp_quantizer_theta_sum_smul_norm_sq_le hProc hParams t)

/-- Conditional second-moment bound for `matLyapSq M (A * quantNoiseMat B (qψ t) (ψ t))`. -/
lemma condExp_matLyapSq_mul_quantNoiseMat_snd_le {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (t : ℕ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (A B : Matrix (Fin m) (Fin m) ℝ) :
    μ[fun ω ↦ matLyapSq M (A * quantNoiseMat B (fun j ↦ qψ t j ω) (fun j ↦ ψ t j ω)) | ℱ t]
      ≤ᵐ[μ] fun _ ↦ ‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
        noiseCoeff A B i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4)) := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  exact condExp_matLyapSq_mul_quantNoiseMat_le (isValidAlgoParams_iff.mp hParams).2.2.2.1 t hM A B
    (fun j ↦ (hp.2.1 t j).measurable.mono (ℱ.le t) le_rfl)
    (hp.2.2.2.1 t)
    (ae_quantizer_psi_coord_sub_le hProc hParams t)
    (condExp_quantizer_psi_sum_smul_norm_sq_le hProc hParams t)

/-- Integrability of `matLyapSq M (A * quantNoiseMat B q y)` under bounded quantization error. -/
lemma integrable_matLyapSq_mul_quantNoiseMat {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d0 sigma : Fin m → ℝ} (hd0_pos : ∀ j, 0 < d0 j)
    (t : ℕ) {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (A B : Matrix (Fin m) (Fin m) ℝ)
    {y q : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_meas : ∀ j, Measurable (y j)) (hq_meas : ∀ j, Measurable (q j))
    (hae_coord : ∀ᵐ ω ∂μ, ∀ (j : Fin m) (ℓ : Fin d),
      |(q j ω - y j ω).ofLp ℓ| ≤ quantStepsize (d0 j) (sigma j) t) :
    Integrable (fun ω ↦
      matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) μ := by
  let dt : Fin m → ℝ := fun j ↦ quantStepsize (d0 j) (sigma j) t
  let entry : Fin m → Fin d → Ω → ℝ := fun i ℓ ω ↦
    ∑ j : Fin m, noiseCoeff A B i j * (q j ω - y j ω).ofLp ℓ
  have hentry_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (entry i ℓ) := fun i ℓ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
        ((hq_meas j).sub (hy_meas j)))
  have hmeas : Measurable (fun ω : Ω ↦
      matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) := by
    have heq : (fun ω : Ω ↦
        matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))) =
        fun ω ↦ ∑ ℓ : Fin d, ∑ i : Fin m, ∑ r : Fin m,
          entry i ℓ ω * (M i r * entry r ℓ ω) := by
      ext ω
      rw [matLyapSq_of_posSemidef hM]
      simp only [mul_quantNoiseMat_entry]
      rfl
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun r _ ↦
          (hentry_meas i ℓ).mul (measurable_const.mul (hentry_meas r ℓ))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (‖M‖ * ∑ i : Fin m,
      (∑ j : Fin m, |noiseCoeff A B i j| * Real.sqrt (d : ℝ) * dt j) ^ 2) ?_
  filter_upwards [hae_coord] with ω hω
  rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]
  calc matLyapSq M (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω))
      ≤ ‖M‖ * ∑ i : Fin m, ∑ ℓ : Fin d,
          (A * quantNoiseMat B (fun j ↦ q j ω) (fun j ↦ y j ω)) i ℓ ^ 2 :=
        matLyapSq_le_l2_opNorm_mul_frob hM _
    _ = ‖M‖ * ∑ i : Fin m, ‖∑ j : Fin m, noiseCoeff A B i j • (q j ω - y j ω)‖ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
          (mul_quantNoiseMat_row_vec A B (fun j ↦ q j ω) (fun j ↦ y j ω) i)
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using hsq
    _ ≤ ‖M‖ * ∑ i : Fin m,
          (∑ j : Fin m, |noiseCoeff A B i j| * Real.sqrt (d : ℝ) * dt j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg M)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ j : Fin m, noiseCoeff A B i j • (q j ω - y j ω)‖
            ≤ ∑ j : Fin m, |noiseCoeff A B i j| * ‖q j ω - y j ω‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ j : Fin m, |noiseCoeff A B i j| * Real.sqrt (d : ℝ) * dt j :=
              Finset.sum_le_sum fun j _ ↦ by
                have hj := norm_sub_le_sqrt_dim_mul_quantStepsize (hd0_pos j).le t (hω j)
                nlinarith [abs_nonneg (noiseCoeff A B i j)]

/-- General conditional Lyapunov contraction step for `Y_next = W_main + W_noise + W_rem`. -/
lemma condExp_matLyapSq_contraction_step {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} (t : ℕ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Y_next W_main W_noise W_rem : Ω → Matrix (Fin m) (Fin d) ℝ}
    {V_cur N_bound R_bound : Ω → ℝ}
    (hdecomp : ∀ ω, Y_next ω = W_main ω + W_noise ω + W_rem ω)
    (hY_int : Integrable (fun ω ↦ matLyapSq M (Y_next ω)) μ)
    (hV_meas : StronglyMeasurable[ℱ t] V_cur) (hV_int : Integrable V_cur μ)
    (hR_meas : StronglyMeasurable[ℱ t] R_bound) (hR_int : Integrable R_bound μ)
    (hmain_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W_main ω i ℓ))
    (hnoise_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W_noise ω i ℓ))
    (hmain_le : ∀ ω, matLyapSq M (W_main ω) ≤ (1 - ρ) ^ 2 * V_cur ω)
    (hnoise_int : Integrable (fun ω ↦ matLyapSq M (W_noise ω)) μ)
    (hnoise_ce : μ[fun ω ↦ matLyapSq M (W_noise ω) | ℱ t] ≤ᵐ[μ] N_bound)
    (hcross_ce : μ[fun ω ↦ ∑ ℓ : Fin d,
      ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
        WithLp.toLp 2 fun i ↦ W_noise ω i ℓ⟫_ℝ | ℱ t] =ᵐ[μ] 0)
    (hrem_le : ∀ ω, matLyapSq M (W_rem ω) / ρ ≤ R_bound ω) :
    μ[fun ω ↦ matLyapSq M (Y_next ω) | ℱ t] ≤ᵐ[μ] fun ω ↦
      (1 - ρ) * V_cur ω + (1 - ρ)⁻¹ * N_bound ω + R_bound ω := by
  have hρ_pos : 0 < ρ := hρ.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1ρ_mem : 1 - ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1ρ_pos, by linarith⟩
  let W_core : Ω → Matrix (Fin m) (Fin d) ℝ := fun ω ↦ W_main ω + W_noise ω
  let cross : Ω → ℝ := fun ω ↦ ∑ ℓ : Fin d,
    ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
      WithLp.toLp 2 fun i ↦ W_noise ω i ℓ⟫_ℝ
  have hmain_sq_int : Integrable (fun ω ↦ (1 - ρ) ^ 2 * V_cur ω) μ := hV_int.const_mul _
  have hcore_int : Integrable (fun ω ↦ matLyapSq M (W_core ω)) μ := by
    have hmc : Measurable (fun ω ↦ matLyapSq M (W_core ω)) :=
      (measurable_matLyapSq_of_fun hM).comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦
        (hmain_meas i ℓ).add (hnoise_meas i ℓ))
    refine ((hmain_sq_int.add hnoise_int).const_mul 2).mono' hmc.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]
    have h12 : 1 / (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := matLyapSq_add_le_of_mem_Ioo hM h12 (W_main ω) (W_noise ω)
    have hsub : 1 - 1 / (2 : ℝ) = 1 / 2 := by norm_num
    rw [hsub] at hle
    have hm := hmain_le ω
    dsimp [W_core]; linarith
  have hcross_int : Integrable cross μ := by
    have hm_int : Integrable (fun ω ↦ matLyapSq M (W_main ω)) μ := by
      have hmm : Measurable (fun ω ↦ matLyapSq M (W_main ω)) :=
        (measurable_matLyapSq_of_fun hM).comp (Measurable.of_eval fun i ↦
          Measurable.of_eval fun ℓ ↦ hmain_meas i ℓ)
      exact hmain_sq_int.mono' hmm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]; exact hmain_le ω)
    have heq_cr : cross = fun ω ↦
        (1 / (2 : ℝ)) * (matLyapSq M (W_core ω) -
          matLyapSq M (W_main ω) - matLyapSq M (W_noise ω)) := by
      ext ω
      have hcr : matLyapSq M (W_core ω) =
          matLyapSq M (W_main ω) + 2 * cross ω + matLyapSq M (W_noise ω) :=
        matLyapSq_add_eq_cross hM (W_main ω) (W_noise ω)
      linarith
    rw [heq_cr]; exact ((hcore_int.sub hm_int).sub hnoise_int).const_mul _
  have hpwise : ∀ ω, matLyapSq M (Y_next ω) ≤
      ((1 - ρ) ^ 2 * V_cur ω + 2 * cross ω + matLyapSq M (W_noise ω)) / (1 - ρ) +
        R_bound ω := by
    intro ω
    have h1 : matLyapSq M (Y_next ω) ≤
        matLyapSq M (W_core ω) / (1 - ρ) + matLyapSq M (W_rem ω) / ρ := by
      rw [hdecomp ω]
      have hsub : 1 - (1 - ρ) = ρ := by ring
      simpa [W_core, hsub] using matLyapSq_add_le_of_mem_Ioo hM h1ρ_mem (W_core ω) (W_rem ω)
    have h2 : matLyapSq M (W_core ω) ≤
        (1 - ρ) ^ 2 * V_cur ω + 2 * cross ω + matLyapSq M (W_noise ω) := by
      have hcr : matLyapSq M (W_core ω) =
          matLyapSq M (W_main ω) + 2 * cross ω + matLyapSq M (W_noise ω) :=
        matLyapSq_add_eq_cross hM (W_main ω) (W_noise ω)
      linarith [hmain_le ω]
    have h3 := div_le_div_of_nonneg_right h2 h1ρ_pos.le
    linarith [hrem_le ω]
  let rhs1 : Ω → ℝ := fun ω ↦
    ((1 - ρ) ^ 2 * V_cur ω + 2 * cross ω + matLyapSq M (W_noise ω)) / (1 - ρ)
  have hrhs1_int : Integrable rhs1 μ :=
    ((hmain_sq_int.add (hcross_int.const_mul 2)).add hnoise_int).div_const _
  have hce_mono := condExp_mono (m := ℱ t) hY_int (hrhs1_int.add hR_int) (ae_of_all _ hpwise)
  have hce_add1 := MeasureTheory.condExp_add hrhs1_int hR_int (ℱ t)
  have hce_div := MeasureTheory.condExp_smul (μ := μ) ((1 - ρ)⁻¹)
    (fun ω ↦ (1 - ρ) ^ 2 * V_cur ω + 2 * cross ω + matLyapSq M (W_noise ω)) (ℱ t)
  have hce_a := MeasureTheory.condExp_add
    (hmain_sq_int.add (hcross_int.const_mul 2)) hnoise_int (ℱ t)
  have hce_b := MeasureTheory.condExp_add hmain_sq_int (hcross_int.const_mul 2) (ℱ t)
  have hce_c := MeasureTheory.condExp_smul (μ := μ) (2 : ℝ) cross (ℱ t)
  have hce_main := condExp_of_stronglyMeasurable (ℱ.le t) (hV_meas.const_mul _) hmain_sq_int
  have hce_rem := condExp_of_stronglyMeasurable (ℱ.le t) hR_meas hR_int
  filter_upwards [hce_mono, hce_add1, hce_div, hce_a, hce_b, hce_c,
    hcross_ce, hnoise_ce] with ω h1 h2 h3 h4 h5 h6 h9 h10
  have h1' : μ[fun ω' ↦ matLyapSq M (Y_next ω') | ℱ t] ω ≤
      μ[fun ω' ↦ rhs1 ω' + R_bound ω' | ℱ t] ω := h1
  have h2' : μ[fun ω' ↦ rhs1 ω' + R_bound ω' | ℱ t] ω =
      μ[rhs1 | ℱ t] ω + μ[R_bound | ℱ t] ω := h2
  have hrhs1_eq : rhs1 = (1 - ρ)⁻¹ •
      fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' + 2 * cross ω' + matLyapSq M (W_noise ω') := by
    ext ω'; simp [rhs1, div_eq_inv_mul, smul_eq_mul]
  have h3' : μ[rhs1 | ℱ t] ω =
      (1 - ρ)⁻¹ * μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' +
        2 * cross ω' + matLyapSq M (W_noise ω') | ℱ t] ω := by
    rw [hrhs1_eq]; exact h3
  have h4' : μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' +
        2 * cross ω' + matLyapSq M (W_noise ω') | ℱ t] ω =
      μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' + 2 * cross ω' | ℱ t] ω +
        μ[fun ω' ↦ matLyapSq M (W_noise ω') | ℱ t] ω := h4
  have h5' : μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' + 2 * cross ω' | ℱ t] ω =
      μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' | ℱ t] ω +
        μ[fun ω' ↦ 2 * cross ω' | ℱ t] ω := h5
  have h6' : μ[fun ω' ↦ 2 * cross ω' | ℱ t] ω = 2 * μ[cross | ℱ t] ω := h6
  have h7' : μ[fun ω' ↦ (1 - ρ) ^ 2 * V_cur ω' | ℱ t] ω = (1 - ρ) ^ 2 * V_cur ω :=
    congrFun hce_main ω
  have h8' : μ[R_bound | ℱ t] ω = R_bound ω := congrFun hce_rem ω
  have h9' : μ[cross | ℱ t] ω = 0 := h9
  have h10' : μ[fun ω' ↦ matLyapSq M (W_noise ω') | ℱ t] ω ≤ N_bound ω := h10
  calc μ[fun ω' ↦ matLyapSq M (Y_next ω') | ℱ t] ω
      ≤ μ[rhs1 | ℱ t] ω + R_bound ω := by linarith [h1', h2', h8']
    _ = (1 - ρ)⁻¹ * ((1 - ρ) ^ 2 * V_cur ω +
          μ[fun ω' ↦ matLyapSq M (W_noise ω') | ℱ t] ω) + R_bound ω := by
        rw [h3', h4', h5', h6', h7', h9']; ring
    _ ≤ (1 - ρ)⁻¹ * ((1 - ρ) ^ 2 * V_cur ω + N_bound ω) + R_bound ω := by
        have hpos : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr h1ρ_pos.le
        nlinarith
    _ = (1 - ρ) * V_cur ω + (1 - ρ)⁻¹ * N_bound ω + R_bound ω := by
        field_simp [h1ρ_pos.ne']

end ConditionalQuantizerAndContraction

end

end Papers.arxiv_2605_29845
