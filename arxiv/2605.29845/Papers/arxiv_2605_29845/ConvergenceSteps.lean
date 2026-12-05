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
public import Papers.arxiv_2605_29845.ConsensusCondExp

/-!
# Convergence Steps I and II (Consensus Contraction and Almost-Sure Convergence)

Formalizes Step I (`ψ`-consensus conditional Lyapunov contraction, summability, and almost-sure
convergence to zero) and Step II (`θ`-consensus conditional Lyapunov contraction, summability, and
almost-sure convergence to zero) for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `integrable_psi_norm_sq_of_init`, `step1_psi_consensus_condExp`,
  `step1_psi_consensus_tendsto_zero`: Step I gradient-tracker consensus contraction and
  almost-sure convergence.
- `integrable_theta_norm_sq_of_init`, `step2_theta_consensus_condExp`,
  `step2_theta_consensus_tendsto_zero`: Step II iterate consensus contraction and almost-sure
  convergence.

## Source correspondence

- `...tex`: Appendix Steps I–II (`step1_sum`, `step1_conculsion`,
  `step2_E_vector`, `step2_conculsion`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal
open scoped Matrix.Norms.L2Operator

noncomputable section

section Step1Consensus

/-- Second-moment integrability of the gradient trackers `ψ t i` by induction from `t = 0`. -/
theorem integrable_psi_norm_sq_of_init {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    ∀ (t : ℕ) (i : Fin m), Integrable (fun ω ↦ ‖ψ t i ω‖ ^ 2) μ := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨hlam0_pos, _, _, hd0_pos, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl_pos, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  refine integrable_linear_step_norm_sq_of_init hψ0_int
    (fun t i ↦ ((hp.2.1 (t + 1) i).measurable.mono (ℱ.le (t + 1)) le_rfl).norm.pow_const 2)
    fun t i ↦ ?_
  let B_q : ℝ := ∑ j ∈ Finset.univ.erase i, |C i j| * Real.sqrt (d : ℝ) *
    quantStepsize (d0 j) (sigma j) t
  let c_grad : ℝ := algoStepSize lam0 nu t * d_l
  let c_self : ℝ := |1 + C i i| + ∑ j ∈ Finset.univ.erase i, |C i j|
  refine ⟨c_self, (B_q + c_grad) ^ 2, fun _ ↦ ?_⟩
  filter_upwards [ae_quantizer_psi_coord_sub_le hProc hParams t] with ω hω
  have hlam_nn : 0 ≤ algoStepSize lam0 nu t := by
    rw [algoStepSize_apply]; exact div_nonneg hlam0_pos.le (by positivity)
  have hq_bound : ‖∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω)‖ ≤ B_q := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hj := norm_sub_le_sqrt_dim_mul_quantStepsize (hd0_pos j).le t (hω j)
    nlinarith [abs_nonneg (C i j)]
  have hsplit : ∑ j ∈ Finset.univ.erase i, C i j • qψ t j ω =
      (∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω) +
        ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
  have hstep_norm : ‖ψ (t + 1) i ω‖ ≤
      c_self * (∑ j : Fin m, ‖ψ t j ω‖) + (B_q + c_grad) := by
    rw [(isAlgoTrajectory_iff.mp (hp.2.2.2.2.1 ω) t i).1, hsplit]
    have h1 : ‖(1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω‖ ≤
        c_self * ∑ j : Fin m, ‖ψ t j ω‖ := by
      calc ‖(1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω‖
          ≤ |1 + C i i| * ‖ψ t i ω‖ + ∑ j ∈ Finset.univ.erase i, |C i j| * ‖ψ t j ω‖ :=
            (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs])))
        _ ≤ c_self * ‖ψ t i ω‖ + ∑ j ∈ Finset.univ.erase i, c_self * ‖ψ t j ω‖ :=
            add_le_add (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg _))
              (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
                ((Finset.single_le_sum (f := fun k ↦ |C i k|) (fun _ _ ↦ abs_nonneg _) hj).trans
                  (le_add_of_nonneg_left (abs_nonneg _))) (norm_nonneg _))
        _ = c_self * ∑ j : Fin m, ‖ψ t j ω‖ := by
            rw [← Finset.mul_sum, ← mul_add,
              Finset.add_sum_erase Finset.univ (fun j ↦ ‖ψ t j ω‖) (Finset.mem_univ i)]
    have h2 : ‖algoStepSize lam0 nu t •
        onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)‖ ≤ c_grad := by
      rw [norm_smul, Real.norm_of_nonneg hlam_nn]
      exact mul_le_mul_of_nonneg_left (norm_onlineLocalGrad_le hAssump3 _ i t _) hlam_nn
    have hassoc : (1 + C i i) • ψ t i ω +
        ((∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω) +
          ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω)) +
        algoStepSize lam0 nu t • onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω) =
        ((1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω) +
          ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω) +
          algoStepSize lam0 nu t • onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω) := by
      abel
    rw [hassoc]
    calc ‖((1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω) +
          ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω) +
          algoStepSize lam0 nu t • onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)‖
        ≤ ‖((1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω) +
            ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω)‖ +
          ‖algoStepSize lam0 nu t •
            onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)‖ := norm_add_le _ _
      _ ≤ ‖(1 + C i i) • ψ t i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ t j ω‖ +
          ‖∑ j ∈ Finset.univ.erase i, C i j • (qψ t j ω - ψ t j ω)‖ +
          ‖algoStepSize lam0 nu t •
            onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ c_self * (∑ j : Fin m, ‖ψ t j ω‖) + (B_q + c_grad) := by linarith
  have hsum_sq : (∑ j : Fin m, ‖ψ t j ω‖) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖ψ t j ω‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
      (fun j ↦ ‖ψ t j ω‖)
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
    fun a b ↦ by nlinarith [sq_nonneg (a - b)]
  calc ‖ψ (t + 1) i ω‖ ^ 2
      ≤ (c_self * (∑ j : Fin m, ‖ψ t j ω‖) + (B_q + c_grad)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
    _ ≤ 2 * ((c_self * ∑ j : Fin m, ‖ψ t j ω‖) ^ 2 + (B_q + c_grad) ^ 2) := hsq2 _ _
    _ ≤ 2 * (c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖ψ t j ω‖ ^ 2 + (B_q + c_grad) ^ 2) := by
        rw [mul_pow]; nlinarith [sq_nonneg c_self]

/-- **Step I conditional Lyapunov contraction**:
$\mathbb{E}[\|\psi_{t+1} - v \bar{\psi}_{t+1}\|_C^2 \mid \mathcal{F}_t] \le
(1 - \rho_C)\|\psi_t - v \bar{\psi}_t\|_C^2 + K_{1,\lambda}\lambda_t^2 +
K_{1,d}\sum_i d_{t,i}^2$. -/
theorem step1_psi_consensus_condExp {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    ∃ K1_lam ≥ 0, ∃ K1_d ≥ 0, ∀ t : ℕ,
      μ[fun ω ↦ psiLyapError R C hRC (fun j ↦ ψ (t + 1) j ω) | ℱ t] ≤ᵐ[μ] fun ω ↦
        (1 - rhoC R C hRC) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
          K1_lam * algoStepSize lam0 nu t ^ 2 +
          K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨_, _, _, hd0_pos, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl_pos, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  have hψ_int := integrable_psi_norm_sq_of_init hProc hParams hAssump3 hψ0_int
  let M := lyapC R C hRC
  have hM : M.PosSemidef := (lyapC_posDef hRC).posSemidef
  let ρ := rhoC R C hRC
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := rhoC_mem_Ioo hRC
  have hρ_pos : 0 < ρ := hρ.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  let Pv := projRightPerron R C hRC
  let frobPv : ℝ := ∑ i : Fin m, ∑ j : Fin m, Pv i j ^ 2
  let coeffNoise : ℝ := ∑ i : Fin m, ∑ j : Fin m, noiseCoeff Pv C i j ^ 2
  let K1_lam : ℝ := ‖M‖ * frobPv * ((m : ℝ) * d_l ^ 2) / ρ
  let K1_d : ℝ := (‖M‖ * ((d : ℝ) / 4) * coeffNoise) / (1 - ρ)
  have hK1_lam_nn : 0 ≤ K1_lam :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg M)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg d_l))) hρ_pos.le
  have hK1_d_nn : 0 ≤ K1_d :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg M) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h1ρ_pos.le
  refine ⟨K1_lam, hK1_lam_nn, K1_d, hK1_d_nn, fun t ↦ ?_⟩
  have hψ_meas : ∀ s j, Measurable (ψ s j) :=
    fun s j ↦ (hp.2.1 s j).measurable.mono (ℱ.le s) le_rfl
  let U : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → Fin d → ℝ := fun _ b i ℓ ↦ (deflatedC R C hRC * psiConsensusMat R C hRC b) i ℓ
  have hU_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ U x.1 x.2) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦ ?_
    simp only [U, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
    exact ((measurable_pi_apply ℓ).comp ((measurable_pi_apply k).comp
      ((measurable_psiConsensusMat hRC fun j ↦ (measurable_pi_apply j).comp measurable_snd))))
  have hU_int : ∀ (r : Fin m) (ℓ : Fin d),
      Integrable (fun ω ↦ |U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ|) μ := by
    intro r ℓ
    have hψ1 : ∀ j, Integrable (fun ω ↦ ‖ψ t j ω‖) μ := fun j ↦
      ((hψ_int t j).add (integrable_const 1)).mono' (hψ_meas t j).norm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
          nlinarith [sq_nonneg (‖ψ t j ω‖ - 1)])
    have hdom : Integrable (fun ω ↦ ∑ k : Fin m, |deflatedC R C hRC r k| *
        (‖ψ t k ω‖ + |rightPerronVec R C hRC k| *
          ((1 / (m : ℝ)) * ∑ j : Fin m, ‖ψ t j ω‖))) μ :=
      integrable_finset_sum_real Finset.univ fun k _ ↦
        ((hψ1 k).add ((integrable_finset_sum_real Finset.univ fun j _ ↦ hψ1 j).const_mul
          _ |>.const_mul _)).const_mul _
    refine hdom.mono' (((measurable_pi_apply ℓ).comp ((measurable_pi_apply r).comp
      (hU_meas.comp ((Measurable.of_eval fun j ↦
        (hp.1 t j).measurable.mono (ℱ.le t) le_rfl).prodMk
        (Measurable.of_eval fun j ↦ hψ_meas t j))))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp [U]; rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [psiConsensusMat_apply, agentAvgPsi_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have hcoord_le : ∀ z : EuclideanSpace ℝ (Fin d), |z.ofLp ℓ| ≤ ‖z‖ := fun z ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z ℓ
    calc |(ψ t k ω).ofLp ℓ -
            rightPerronVec R C hRC k * ((1 / (m : ℝ)) * ∑ j : Fin m, (ψ t j ω).ofLp ℓ)|
        ≤ |(ψ t k ω).ofLp ℓ| +
            |rightPerronVec R C hRC k * ((1 / (m : ℝ)) * ∑ j : Fin m, (ψ t j ω).ofLp ℓ)| :=
          abs_sub _ _
      _ ≤ ‖ψ t k ω‖ + |rightPerronVec R C hRC k| *
            ((1 / (m : ℝ)) * ∑ j : Fin m, ‖ψ t j ω‖) := by
          refine add_le_add (hcoord_le _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (rightPerronVec_nonneg hRC k),
            abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))]
          refine mul_le_mul_of_nonneg_left ?_ (rightPerronVec_nonneg hRC k)
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ hcoord_le _))
            (one_div_nonneg.mpr (Nat.cast_nonneg m))
  have hstep := condExp_matLyapSq_contraction_step t hM hρ
    (fun ω ↦ psiConsensusMat_succ_eq hRC (hp.2.2.2.2.1 ω) t)
    (by simpa only [psiLyapError_eq_matLyapSq] using
      integrable_psiLyapError hRC (hψ_meas (t + 1)) (hψ_int (t + 1)))
    (measurable_psiLyapError hRC fun j ↦ (hp.2.1 t j).measurable).stronglyMeasurable
    (integrable_psiLyapError hRC (hψ_meas t) (hψ_int t))
    stronglyMeasurable_const (integrable_const _)
    (fun i ℓ ↦ Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
      ((measurable_pi_apply ℓ).comp ((measurable_pi_apply k).comp
        (measurable_psiConsensusMat hRC (hψ_meas t)))))
    (fun i ℓ ↦ by
      simp only [mul_quantNoiseMat_entry]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
          ((hp.2.2.2.1 t j).sub (hψ_meas t j))))
    (fun ω ↦ by
      rw [matLyapSq_apply, psiLyapError_apply]
      dsimp [M, ρ]
      rw [matrixVecNorm_sq, matrixVecNorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hlin : (WithLp.toLp 2 fun i ↦
          (deflatedC R C hRC * psiConsensusMat R C hRC (fun j ↦ ψ t j ω)) i ℓ) =
          (deflatedC R C hRC).toEuclideanLin
            (WithLp.toLp 2 fun i ↦ psiConsensusMat R C hRC (fun j ↦ ψ t j ω) i ℓ) := by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
      rw [hlin, ← mul_pow]
      exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (weightedNorm_deflatedC_le hRC _) 2)
    (integrable_matLyapSq_mul_quantNoiseMat hd0_pos t hM Pv C (hψ_meas t) (hp.2.2.2.1 t)
      (ae_quantizer_psi_coord_sub_le hProc hParams t))
    (condExp_matLyapSq_mul_quantNoiseMat_snd_le hProc hParams t hM Pv C)
    (condExp_mul_quantNoiseMat_snd_inner_eq_zero hProc hParams t M Pv C U hU_meas hU_int)
    (fun ω ↦ by
      change matLyapSq M (algoStepSize lam0 nu t •
        (Pv * gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω))) / ρ ≤ _
      rw [matLyapSq_smul]
      have hb : matLyapSq M (Pv * gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω)) ≤
          ‖M‖ * frobPv * ((m : ℝ) * d_l ^ 2) :=
        (matLyapSq_le_l2_opNorm_mul_frob hM _).trans
          ((mul_le_mul_of_nonneg_left ((frob_mul_le Pv _).trans
            (mul_le_mul_of_nonneg_left (frob_gradMat_le hAssump3 _ t _)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
            (norm_nonneg M)).trans_eq (by ring))
      calc algoStepSize lam0 nu t ^ 2 *
              matLyapSq M (Pv * gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω)) / ρ
          ≤ algoStepSize lam0 nu t ^ 2 * (‖M‖ * frobPv * ((m : ℝ) * d_l ^ 2)) / ρ := by gcongr
        _ = K1_lam * algoStepSize lam0 nu t ^ 2 := by dsimp [K1_lam]; ring)
  filter_upwards [hstep] with ω hω
  have hnoise_le : (1 - ρ)⁻¹ * (‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
      noiseCoeff Pv C i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))) ≤
      K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 := by
    have hlhs : ∑ i : Fin m, ∑ j : Fin m,
        noiseCoeff Pv C i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4)) ≤
        coeffNoise * ((d : ℝ) / 4 * ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2) := by
      dsimp [coeffNoise]
      calc ∑ i : Fin m, ∑ j : Fin m,
              noiseCoeff Pv C i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
          = ∑ j : Fin m, (∑ i : Fin m, noiseCoeff Pv C i j ^ 2) *
              ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ j : Fin m, (∑ i : Fin m, ∑ k : Fin m, noiseCoeff Pv C i k ^ 2) *
              ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
              (f := fun k ↦ noiseCoeff Pv C i k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        _ = (∑ i : Fin m, ∑ k : Fin m, noiseCoeff Pv C i k ^ 2) *
              ((d : ℝ) / 4 * ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hK1_eq : K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 =
        (1 - ρ)⁻¹ * (‖M‖ *
          (coeffNoise * ((d : ℝ) / 4 * ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2))) := by
      dsimp [K1_d]; field_simp [h1ρ_pos.ne']
    rw [hK1_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlhs (norm_nonneg M))
      (inv_nonneg.mpr h1ρ_pos.le)
  simp_rw [psiLyapError_eq_matLyapSq] at hω ⊢
  dsimp [M, ρ] at hω ⊢
  linarith

/-- **Step I almost-sure consensus convergence**: the `C`-Lyapunov gradient-tracker consensus
error is almost surely summable and converges to `0`, and each agent's tracker `ψ t i` converges
almost surely to `rightPerronVec R C hRC i • agentAvgPsi (ψ t)`. -/
theorem step1_psi_consensus_tendsto_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦ psiLyapError R C hRC (fun j ↦ ψ t j ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ psiLyapError R C hRC (fun j ↦ ψ t j ω)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Summable (fun t ↦
          ‖ψ t i ω - rightPerronVec R C hRC i • agentAvgPsi (fun j ↦ ψ t j ω)‖ ^ 2) ∧
        Tendsto (fun t ↦
          ‖ψ t i ω - rightPerronVec R C hRC i • agentAvgPsi (fun j ↦ ψ t j ω)‖) atTop (𝓝 0)) := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  have hψ_int := integrable_psi_norm_sq_of_init hProc hParams hAssump3 hψ0_int
  obtain ⟨K1_lam, hK1_lam, K1_d, hK1_d, hcond⟩ :=
    step1_psi_consensus_condExp hRC hProc hParams hAssump3 hψ0_int
  let ρ := rhoC R C hRC
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := rhoC_mem_Ioo hRC
  let v : ℕ → Ω → ℝ := fun t ω ↦ psiLyapError R C hRC (fun j ↦ ψ t j ω)
  let p_det : ℕ → ℝ := fun t ↦
    K1_lam * algoStepSize lam0 nu t ^ 2 +
      K1_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  have hp_sum : Summable p_det :=
    (hParams.summable_algoStepSize_sq.mul_left K1_lam).add
      (hParams.summable_sum_quantStepsize_sq.mul_left K1_d)
  have hp_nn : ∀ t, 0 ≤ p_det t := fun t ↦
    add_nonneg (mul_nonneg hK1_lam (sq_nonneg _))
      (mul_nonneg hK1_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  obtain ⟨hsum_q, htend⟩ := lemma1_almostSupermartingale_tendsto_zero (ℱ := ℱ) (v := v)
    (α := fun _ _ ↦ 0) (p := fun t _ ↦ p_det t) (q := fun _ ↦ ρ)
    (fun t ↦ (measurable_psiLyapError hRC fun j ↦ (hp.2.1 t j).measurable).stronglyMeasurable)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun t ↦ integrable_psiLyapError hRC
      (fun j ↦ (hp.2.1 t j).measurable.mono (ℱ.le t) le_rfl) (hψ_int t))
    (fun _ ↦ ae_of_all _ fun _ ↦ psiLyapError_nonneg _ _ _ _)
    (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    (fun t ↦ ae_of_all _ fun _ ↦ hp_nn t)
    (fun _ ↦ hρ.1.le)
    (fun hns ↦ hρ.1.ne' (tendsto_const_nhds_iff.mp hns.tendsto_atTop_zero))
    (ae_of_all _ fun _ ↦ summable_zero)
    (ae_of_all _ fun _ ↦ hp_sum)
    (fun t ↦ by
      filter_upwards [hcond t] with ω hω
      dsimp [v, p_det, ρ] at hω ⊢
      linarith)
  have hsum_v : ∀ᵐ ω ∂μ, Summable (fun t ↦ v t ω) := by
    filter_upwards [hsum_q] with ω hω
    exact (summable_mul_left_iff hρ.1.ne').mp hω
  refine ⟨hsum_v, htend, ?_⟩
  filter_upwards [hsum_v, htend] with ω hsumω htendω
  intro i
  have hbound : ∀ t : ℕ,
      ‖ψ t i ω - rightPerronVec R C hRC i • agentAvgPsi (fun j ↦ ψ t j ω)‖ ^ 2 ≤
        delta2C R C hRC ^ 2 * v t ω := fun t ↦
    (Finset.single_le_sum (f := fun k ↦
      ‖ψ t k ω - rightPerronVec R C hRC k • agentAvgPsi (fun j ↦ ψ t j ω)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (sum_psi_sub_sq_le_delta2C_sq_mul_psiLyapError R C hRC _)
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound (hsumω.mul_left _), ?_⟩
  have hsq_tend : Tendsto (fun t ↦
      ‖ψ t i ω - rightPerronVec R C hRC i • agentAvgPsi (fun j ↦ ψ t j ω)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htendω.const_mul (delta2C R C hRC ^ 2))
      (fun _ ↦ sq_nonneg _) hbound
  have hsqrt := hsq_tend.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end Step1Consensus

section Step2Consensus

/-- Second-moment integrability of the iterates `θ t i` by induction from `t = 0`. -/
theorem integrable_theta_norm_sq_of_init {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    ∀ (t : ℕ) (i : Fin m), Integrable (fun ω ↦ ‖θ t i ω‖ ^ 2) μ := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨_, _, _, hd0_pos, _⟩ := isValidAlgoParams_iff.mp hParams
  have hψ_int := integrable_psi_norm_sq_of_init hProc hParams hAssump3 hψ0_int
  obtain ⟨M_inv, hMinv_nn, _, _, _, _, _, hM_inv⟩ := exists_tracker_inv_uniform_bound hRC hPos
  intro t
  induction t with
  | zero => exact hθ0_int
  | succ t ih =>
    intro i
    let B_q : ℝ := ∑ j ∈ Finset.univ.erase i, |R i j| * Real.sqrt (d : ℝ) *
      quantStepsize (d0 j) (sigma j) t
    let c_self : ℝ := |1 + R i i| + ∑ j ∈ Finset.univ.erase i, |R i j|
    have hsumθ : Integrable (fun ω ↦ ∑ j : Fin m, ‖θ t j ω‖ ^ 2) μ :=
      integrable_finset_sum_real Finset.univ fun j _ ↦ ih j
    have hdom : Integrable (fun ω ↦
        4 * (c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖θ t j ω‖ ^ 2 + B_q ^ 2 +
          M_inv ^ 2 * ‖ψ (t + 1) i ω‖ ^ 2 + M_inv ^ 2 * ‖ψ t i ω‖ ^ 2)) μ :=
      (((hsumθ.const_mul _).add (integrable_const _)).add
        ((hψ_int (t + 1) i).const_mul _)).add ((hψ_int t i).const_mul _) |>.const_mul 4
    have hmeas : Measurable (fun ω ↦ ‖θ (t + 1) i ω‖ ^ 2) :=
      ((hp.1 (t + 1) i).measurable.mono (ℱ.le (t + 1)) le_rfl).norm.pow_const 2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_quantizer_theta_coord_sub_le hProc hParams t] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq_bound : ‖∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω)‖ ≤ B_q := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hj := norm_sub_le_sqrt_dim_mul_quantStepsize (hd0_pos j).le t (hω j)
      nlinarith [abs_nonneg (R i j)]
    have hsplit : ∑ j ∈ Finset.univ.erase i, R i j • qθ t j ω =
        (∑ j ∈ Finset.univ.erase i, R i j • θ t j ω) +
          ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
    have h1 : ‖(1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω‖ ≤
        c_self * ∑ j : Fin m, ‖θ t j ω‖ := by
      calc ‖(1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω‖
          ≤ |1 + R i i| * ‖θ t i ω‖ + ∑ j ∈ Finset.univ.erase i, |R i j| * ‖θ t j ω‖ :=
            (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs])))
        _ ≤ c_self * ‖θ t i ω‖ + ∑ j ∈ Finset.univ.erase i, c_self * ‖θ t j ω‖ :=
            add_le_add (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg _))
              (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
                ((Finset.single_le_sum (f := fun k ↦ |R i k|) (fun _ _ ↦ abs_nonneg _) hj).trans
                  (le_add_of_nonneg_left (abs_nonneg _))) (norm_nonneg _))
        _ = c_self * ∑ j : Fin m, ‖θ t j ω‖ := by
            rw [← Finset.mul_sum, ← mul_add,
              Finset.add_sum_erase Finset.univ (fun j ↦ ‖θ t j ω‖) (Finset.mem_univ i)]
    have hpsi_t : ‖((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) •
        (ψ (t + 1) i ω - ψ t i ω)‖ ≤ M_inv * ‖ψ (t + 1) i ω‖ + M_inv * ‖ψ t i ω‖ := by
      rw [norm_smul, Real.norm_eq_abs, one_div]
      calc |((m : ℝ) * eigenvectorTracker R t i i)⁻¹| * ‖ψ (t + 1) i ω - ψ t i ω‖
          ≤ M_inv * (‖ψ (t + 1) i ω‖ + ‖ψ t i ω‖) :=
            mul_le_mul (hM_inv i t) (norm_sub_le _ _) (norm_nonneg _) hMinv_nn
        _ = M_inv * ‖ψ (t + 1) i ω‖ + M_inv * ‖ψ t i ω‖ := by ring
    have hstep_norm : ‖θ (t + 1) i ω‖ ≤
        c_self * (∑ j : Fin m, ‖θ t j ω‖) + B_q +
          M_inv * ‖ψ (t + 1) i ω‖ + M_inv * ‖ψ t i ω‖ := by
      rw [(isAlgoTrajectory_iff.mp (hp.2.2.2.2.1 ω) t i).2, hsplit]
      have hassoc : (1 + R i i) • θ t i ω +
          ((∑ j ∈ Finset.univ.erase i, R i j • θ t j ω) +
            ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω)) -
          ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i ω - ψ t i ω) =
          (((1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω) +
            ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω)) -
          ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i ω - ψ t i ω) := by
        abel
      rw [hassoc]
      calc ‖((1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω) +
            ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω) -
            ((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) •
              (ψ (t + 1) i ω - ψ t i ω)‖
          ≤ ‖((1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω) +
              ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω)‖ +
            ‖((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) •
              (ψ (t + 1) i ω - ψ t i ω)‖ := norm_sub_le _ _
        _ ≤ ‖(1 + R i i) • θ t i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ t j ω‖ +
            ‖∑ j ∈ Finset.univ.erase i, R i j • (qθ t j ω - θ t j ω)‖ +
            ‖((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) •
              (ψ (t + 1) i ω - ψ t i ω)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ c_self * (∑ j : Fin m, ‖θ t j ω‖) + B_q +
            M_inv * ‖ψ (t + 1) i ω‖ + M_inv * ‖ψ t i ω‖ := by linarith
    have hsum_sq : (∑ j : Fin m, ‖θ t j ω‖) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖θ t j ω‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
        (fun j ↦ ‖θ t j ω‖)
    have hsq4 : ∀ a b c e : ℝ, (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
      intro a b c e
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e),
        sq_nonneg (b - c), sq_nonneg (b - e), sq_nonneg (c - e)]
    calc ‖θ (t + 1) i ω‖ ^ 2
        ≤ (c_self * (∑ j : Fin m, ‖θ t j ω‖) + B_q +
            M_inv * ‖ψ (t + 1) i ω‖ + M_inv * ‖ψ t i ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
      _ ≤ 4 * ((c_self * ∑ j : Fin m, ‖θ t j ω‖) ^ 2 + B_q ^ 2 +
            (M_inv * ‖ψ (t + 1) i ω‖) ^ 2 + (M_inv * ‖ψ t i ω‖) ^ 2) := hsq4 _ _ _ _
      _ ≤ 4 * (c_self ^ 2 * (m : ℝ) * ∑ j : Fin m, ‖θ t j ω‖ ^ 2 + B_q ^ 2 +
            M_inv ^ 2 * ‖ψ (t + 1) i ω‖ ^ 2 + M_inv ^ 2 * ‖ψ t i ω‖ ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow]
          nlinarith [sq_nonneg c_self]

private lemma integrable_cross_matLyapSq {m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    {W₁ W₂ : Ω → Matrix (Fin m) (Fin d) ℝ}
    (hm1 : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W₁ ω i ℓ))
    (hm2 : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W₂ ω i ℓ))
    (hi1 : Integrable (fun ω ↦ matLyapSq M (W₁ ω)) μ)
    (hi2 : Integrable (fun ω ↦ matLyapSq M (W₂ ω)) μ) :
    Integrable (fun ω ↦ ∑ ℓ : Fin d,
      ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W₁ ω i ℓ),
        WithLp.toLp 2 fun i ↦ W₂ ω i ℓ⟫_ℝ) μ := by
  have hsum_meas : Measurable (fun ω ↦ matLyapSq M (W₁ ω + W₂ ω)) :=
    (measurable_matLyapSq_of_fun hM).comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦
      (hm1 i ℓ).add (hm2 i ℓ))
  have hsum_int : Integrable (fun ω ↦ matLyapSq M (W₁ ω + W₂ ω)) μ :=
    ((hi1.const_mul 2).add (hi2.const_mul 2)).mono' hsum_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]
        exact matLyapSq_add_two_le hM (W₁ ω) (W₂ ω))
  have heq : (fun ω ↦ ∑ ℓ : Fin d,
      ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W₁ ω i ℓ),
        WithLp.toLp 2 fun i ↦ W₂ ω i ℓ⟫_ℝ) =
      fun ω ↦ (1 / (2 : ℝ)) *
        (matLyapSq M (W₁ ω + W₂ ω) - matLyapSq M (W₁ ω) - matLyapSq M (W₂ ω)) := by
    ext ω; linarith [matLyapSq_add_eq_cross hM (W₁ ω) (W₂ ω)]
  rw [heq]; exact ((hsum_int.sub hi1).sub hi2).const_mul _

/-- **Step II conditional Lyapunov contraction**:
$\mathbb{E}[\|\theta_{t+1} - \bar{\theta}_{t+1}\|_R^2 \mid \mathcal{F}_t] \le
(1 - \rho_R)\|\theta_t - \bar{\theta}_t\|_R^2 +
(K_{2,\psi} + K_{2,e} P_z^{2t}) \|\psi_t - v \bar{\psi}_t\|_C^2 +
K_{2,\lambda}\lambda_t^2 + K_{2,d}\sum_i d_{t,i}^2$. -/
theorem step2_theta_consensus_condExp {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    ∃ K2_psi ≥ 0, ∃ K2_err ≥ 0, ∃ P_z ∈ Set.Ioo (0 : ℝ) 1,
      ∃ K2_lam ≥ 0, ∃ K2_d ≥ 0, ∀ t : ℕ,
        μ[fun ω ↦ thetaLyapError R C hRC (leftPerronVec R C hRC) (fun j ↦ θ (t + 1) j ω) |
            ℱ t] ≤ᵐ[μ] fun ω ↦
          (1 - rhoR R C hRC) * thetaLyapError R C hRC (leftPerronVec R C hRC) (fun j ↦ θ t j ω) +
            (K2_psi + K2_err * P_z ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
            K2_lam * algoStepSize lam0 nu t ^ 2 +
            K2_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨_, _, _, hd0_pos, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl_pos, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  have hθ_int := integrable_theta_norm_sq_of_init hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  have hψ_int := integrable_psi_norm_sq_of_init hProc hParams hAssump3 hψ0_int
  obtain ⟨M_inv, hMinv_nn, C_z, hCz_pos, P_z, hPz_mem, hdiff_z, hM_inv⟩ :=
    exists_tracker_inv_uniform_bound hRC hPos
  let u := leftPerronVec R C hRC
  let M := lyapR R C hRC
  have hM : M.PosSemidef := (lyapR_posDef hRC).posSemidef
  let ρ := rhoR R C hRC
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := rhoR_mem_Ioo hRC
  have hρ_pos : 0 < ρ := hρ.1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  let Pu := projLeftPerron R C hRC
  let frobPu : ℝ := ∑ i : Fin m, ∑ j : Fin m, Pu i j ^ 2
  let frobC : ℝ := ∑ i : Fin m, ∑ j : Fin m, C i j ^ 2
  let coeffNoiseR : ℝ := ∑ i : Fin m, ∑ j : Fin m, noiseCoeff Pu R i j ^ 2
  let coeffNoiseC : ℝ := ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin m, |Pu i k| * |C k j|) ^ 2
  let K2_psi : ℝ := (3 / ρ) * (‖M‖ * (M_inv ^ 2 * frobPu) * frobC * delta2C R C hRC ^ 2)
  let K2_err : ℝ := (3 / ρ) * (‖M‖ * (C_z ^ 2 * frobPu) * frobC * delta2C R C hRC ^ 2)
  let K2_lam : ℝ := (3 / ρ) * (‖M‖ * (M_inv ^ 2 * frobPu) * ((m : ℝ) * d_l ^ 2))
  let K2_d : ℝ :=
    (1 - ρ)⁻¹ * (2 * (‖M‖ * ((d : ℝ) / 4) * (coeffNoiseR + M_inv ^ 2 * coeffNoiseC)))
  have hK2_psi_nn : 0 ≤ K2_psi := by dsimp [K2_psi]; positivity
  have hK2_err_nn : 0 ≤ K2_err := by dsimp [K2_err]; positivity
  have hK2_lam_nn : 0 ≤ K2_lam := by dsimp [K2_lam]; positivity
  have hK2_d_nn : 0 ≤ K2_d := by dsimp [K2_d]; positivity
  refine ⟨K2_psi, hK2_psi_nn, K2_err, hK2_err_nn, P_z, hPz_mem, K2_lam, hK2_lam_nn, K2_d, hK2_d_nn,
    fun t ↦ ?_⟩
  have hθ_meas : ∀ s j, Measurable (θ s j) :=
    fun s j ↦ (hp.1 s j).measurable.mono (ℱ.le s) le_rfl
  have hψ_meas : ∀ s j, Measurable (ψ s j) :=
    fun s j ↦ (hp.2.1 s j).measurable.mono (ℱ.le s) le_rfl
  let A_n2 : Matrix (Fin m) (Fin m) ℝ := -(Pu * trackerInvDiag R t)
  let U : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → Fin d → ℝ := fun a _ i ℓ ↦ (deflatedR R C hRC * thetaConsensusMat u a) i ℓ
  have hU_meas : Measurable (fun x :
      (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ U x.1 x.2) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦ ?_
    simp only [U, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
    exact ((measurable_pi_apply ℓ).comp ((measurable_pi_apply k).comp
      (measurable_thetaConsensusMat u fun j ↦ (measurable_pi_apply j).comp measurable_fst)))
  have hU_int : ∀ (r : Fin m) (ℓ : Fin d),
      Integrable (fun ω ↦ |U (fun j ↦ θ t j ω) (fun j ↦ ψ t j ω) r ℓ|) μ := by
    intro r ℓ
    have hθ1 : ∀ j, Integrable (fun ω ↦ ‖θ t j ω‖) μ := fun j ↦
      ((hθ_int t j).add (integrable_const 1)).mono' (hθ_meas t j).norm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
          nlinarith [sq_nonneg (‖θ t j ω‖ - 1)])
    have hdom : Integrable (fun ω ↦ ∑ k : Fin m, |deflatedR R C hRC r k| *
        (‖θ t k ω‖ + (1 / (m : ℝ)) * ∑ j : Fin m, |u j| * ‖θ t j ω‖)) μ :=
      integrable_finset_sum_real Finset.univ fun k _ ↦
        ((hθ1 k).add ((integrable_finset_sum_real Finset.univ fun j _ ↦
          (hθ1 j).const_mul _).const_mul _)).const_mul _
    refine hdom.mono' (((measurable_pi_apply ℓ).comp ((measurable_pi_apply r).comp
      (hU_meas.comp ((Measurable.of_eval fun j ↦ hθ_meas t j).prodMk
        (Measurable.of_eval fun j ↦ hψ_meas t j))))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    dsimp [U]; rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [thetaConsensusMat_apply, agentAvgTheta_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have hcoord_le : ∀ z : EuclideanSpace ℝ (Fin d), |z.ofLp ℓ| ≤ ‖z‖ := fun z ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z ℓ
    calc |(θ t k ω).ofLp ℓ - (1 / (m : ℝ)) * ∑ j : Fin m, u j * (θ t j ω).ofLp ℓ|
        ≤ |(θ t k ω).ofLp ℓ| + |(1 / (m : ℝ)) * ∑ j : Fin m, u j * (θ t j ω).ofLp ℓ| :=
          abs_sub _ _
      _ ≤ ‖θ t k ω‖ + (1 / (m : ℝ)) * ∑ j : Fin m, |u j| * ‖θ t j ω‖ := by
          refine add_le_add (hcoord_le _) ?_
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))]
          refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg m))
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord_le _) (abs_nonneg _))
  let W_main : Ω → Matrix (Fin m) (Fin d) ℝ :=
    fun ω ↦ deflatedR R C hRC * thetaConsensusMat u (fun j ↦ θ t j ω)
  let W_n1 : Ω → Matrix (Fin m) (Fin d) ℝ :=
    fun ω ↦ Pu * quantNoiseMat R (fun j ↦ qθ t j ω) (fun j ↦ θ t j ω)
  let W_n2 : Ω → Matrix (Fin m) (Fin d) ℝ :=
    fun ω ↦ A_n2 * quantNoiseMat C (fun j ↦ qψ t j ω) (fun j ↦ ψ t j ω)
  let W_noise : Ω → Matrix (Fin m) (Fin d) ℝ := fun ω ↦ W_n1 ω + W_n2 ω
  let W_rem : Ω → Matrix (Fin m) (Fin d) ℝ := fun ω ↦
    -(Pu * perronInvDiag R C hRC * C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω)) +
      -(Pu * trackerErrDiag R C hRC t * C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω)) +
      -(algoStepSize lam0 nu t • (Pu * trackerInvDiag R t *
        gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω)))
  let R_bound : Ω → ℝ := fun ω ↦
    (K2_psi + K2_err * P_z ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
      K2_lam * algoStepSize lam0 nu t ^ 2
  let N_1 : ℝ := ‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
    noiseCoeff Pu R i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  let N_2 : ℝ := ‖M‖ * ∑ i : Fin m, ∑ j : Fin m,
    noiseCoeff A_n2 C i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
  have hn1_int : Integrable (fun ω ↦ matLyapSq M (W_n1 ω)) μ :=
    integrable_matLyapSq_mul_quantNoiseMat hd0_pos t hM Pu R (hθ_meas t) (hp.2.2.1 t)
      (ae_quantizer_theta_coord_sub_le hProc hParams t)
  have hn2_int : Integrable (fun ω ↦ matLyapSq M (W_n2 ω)) μ :=
    integrable_matLyapSq_mul_quantNoiseMat hd0_pos t hM A_n2 C (hψ_meas t) (hp.2.2.2.1 t)
      (ae_quantizer_psi_coord_sub_le hProc hParams t)
  have hn1_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W_n1 ω i ℓ) := fun i ℓ ↦ by
    dsimp [W_n1]; simp only [mul_quantNoiseMat_entry]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
        ((hp.2.2.1 t j).sub (hθ_meas t j)))
  have hn2_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W_n2 ω i ℓ) := fun i ℓ ↦ by
    dsimp [W_n2]; simp only [mul_quantNoiseMat_entry]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
        ((hp.2.2.2.1 t j).sub (hψ_meas t j)))
  have hnoise_meas : Measurable (fun ω ↦ matLyapSq M (W_noise ω)) :=
    (measurable_matLyapSq_of_fun hM).comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun ℓ ↦
      (hn1_meas i ℓ).add (hn2_meas i ℓ))
  have hnoise_int : Integrable (fun ω ↦ matLyapSq M (W_noise ω)) μ :=
    ((hn1_int.const_mul 2).add (hn2_int.const_mul 2)).mono' hnoise_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (matLyapSq_nonneg _ _)]
        exact matLyapSq_add_two_le hM (W_n1 ω) (W_n2 ω))
  have hnoise_ce : μ[fun ω ↦ matLyapSq M (W_noise ω) | ℱ t] ≤ᵐ[μ] fun _ ↦ 2 * N_1 + 2 * N_2 := by
    have h1 := condExp_mono (m := ℱ t) hnoise_int ((hn1_int.const_mul 2).add (hn2_int.const_mul 2))
      (ae_of_all _ fun ω ↦ matLyapSq_add_two_le hM (W_n1 ω) (W_n2 ω))
    have h2 := MeasureTheory.condExp_add (hn1_int.const_mul 2) (hn2_int.const_mul 2) (ℱ t)
    have h3 := MeasureTheory.condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ matLyapSq M (W_n1 ω)) (ℱ t)
    have h4 := MeasureTheory.condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ matLyapSq M (W_n2 ω)) (ℱ t)
    have h5 := condExp_matLyapSq_mul_quantNoiseMat_fst_le hProc hParams t hM Pu R
    have h6 := condExp_matLyapSq_mul_quantNoiseMat_snd_le hProc hParams t hM A_n2 C
    filter_upwards [h1, h2, h3, h4, h5, h6] with ω ha hb hc hd he hf
    have hc' : μ[fun ω' ↦ 2 * matLyapSq M (W_n1 ω') | ℱ t] ω =
        2 * μ[fun ω' ↦ matLyapSq M (W_n1 ω') | ℱ t] ω := hc
    have hd' : μ[fun ω' ↦ 2 * matLyapSq M (W_n2 ω') | ℱ t] ω =
        2 * μ[fun ω' ↦ matLyapSq M (W_n2 ω') | ℱ t] ω := hd
    have ha' : μ[fun ω' ↦ matLyapSq M (W_noise ω') | ℱ t] ω ≤
        μ[fun ω' ↦ 2 * matLyapSq M (W_n1 ω') + 2 * matLyapSq M (W_n2 ω') | ℱ t] ω := ha
    have hb' : μ[fun ω' ↦ 2 * matLyapSq M (W_n1 ω') + 2 * matLyapSq M (W_n2 ω') | ℱ t] ω =
        μ[fun ω' ↦ 2 * matLyapSq M (W_n1 ω') | ℱ t] ω +
          μ[fun ω' ↦ 2 * matLyapSq M (W_n2 ω') | ℱ t] ω := hb
    linarith
  have hmain_meas : ∀ (i : Fin m) (ℓ : Fin d), Measurable (fun ω ↦ W_main ω i ℓ) := fun i ℓ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
      ((measurable_pi_apply ℓ).comp ((measurable_pi_apply k).comp
        (measurable_thetaConsensusMat u (hθ_meas t))))
  have hmain_le : ∀ ω, matLyapSq M (W_main ω) ≤
      (1 - ρ) ^ 2 * thetaLyapError R C hRC u (fun j ↦ θ t j ω) := by
    intro ω
    rw [matLyapSq_apply, thetaLyapError_apply]
    dsimp [W_main, M, ρ]
    rw [matrixVecNorm_sq, matrixVecNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hlin : (WithLp.toLp 2 fun i ↦
        (deflatedR R C hRC * thetaConsensusMat u (fun j ↦ θ t j ω)) i ℓ) =
        (deflatedR R C hRC).toEuclideanLin
          (WithLp.toLp 2 fun i ↦ thetaConsensusMat u (fun j ↦ θ t j ω) i ℓ) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
    rw [hlin, ← mul_pow]
    exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (weightedNorm_deflatedR_le hRC _) 2
  have hmain_int : Integrable (fun ω ↦ matLyapSq M (W_main ω)) μ := by
    have hmm : Measurable (fun ω ↦ matLyapSq M (W_main ω)) :=
      (measurable_matLyapSq_of_fun hM).comp (Measurable.of_eval fun i ↦
        Measurable.of_eval fun ℓ ↦ hmain_meas i ℓ)
    exact ((integrable_thetaLyapError hRC u (hθ_meas t) (hθ_int t)).const_mul
      ((1 - ρ) ^ 2)).mono' hmm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (matLyapSq_nonneg M _)]; exact hmain_le ω)
  let cross1 : Ω → ℝ := fun ω ↦ ∑ ℓ : Fin d,
    ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
      WithLp.toLp 2 fun i ↦ W_n1 ω i ℓ⟫_ℝ
  let cross2 : Ω → ℝ := fun ω ↦ ∑ ℓ : Fin d,
    ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
      WithLp.toLp 2 fun i ↦ W_n2 ω i ℓ⟫_ℝ
  have hcross1_int : Integrable cross1 μ :=
    integrable_cross_matLyapSq hM hmain_meas hn1_meas hmain_int hn1_int
  have hcross2_int : Integrable cross2 μ :=
    integrable_cross_matLyapSq hM hmain_meas hn2_meas hmain_int hn2_int
  have hcross_ce : μ[fun ω ↦ ∑ ℓ : Fin d,
      ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
        WithLp.toLp 2 fun i ↦ W_noise ω i ℓ⟫_ℝ | ℱ t] =ᵐ[μ] 0 := by
    have hsplit_cr : (fun ω ↦ ∑ ℓ : Fin d,
        ⟪M.toEuclideanLin (WithLp.toLp 2 fun i ↦ W_main ω i ℓ),
          WithLp.toLp 2 fun i ↦ W_noise ω i ℓ⟫_ℝ) = fun ω ↦ cross1 ω + cross2 ω := by
      ext ω
      dsimp only [cross1, cross2, W_noise]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Matrix.add_apply]
      have heq : (WithLp.toLp 2 fun i ↦ W_n1 ω i ℓ + W_n2 ω i ℓ) =
          (WithLp.toLp 2 fun i ↦ W_n1 ω i ℓ) + (WithLp.toLp 2 fun i ↦ W_n2 ω i ℓ) := by
        ext i; simp
      rw [heq, inner_add_right]
    rw [hsplit_cr]
    have hadd_ce := MeasureTheory.condExp_add hcross1_int hcross2_int (ℱ t)
    have hc1 :=
      condExp_mul_quantNoiseMat_fst_inner_eq_zero hProc hParams t M Pu R U hU_meas hU_int
    have hc2 :=
      condExp_mul_quantNoiseMat_snd_inner_eq_zero hProc hParams t M A_n2 C U hU_meas hU_int
    filter_upwards [hadd_ce, hc1, hc2] with ω ha h1 h2
    have ha' : μ[fun ω' ↦ cross1 ω' + cross2 ω' | ℱ t] ω =
        μ[cross1 | ℱ t] ω + μ[cross2 | ℱ t] ω := ha
    change _ = (0 : ℝ)
    rw [ha', show μ[cross1 | ℱ t] ω = 0 from h1, show μ[cross2 | ℱ t] ω = 0 from h2, add_zero]
  have hu_inv_le : ∀ i : Fin m, |(u i)⁻¹| ≤ M_inv := by
    intro i
    have hlim : Tendsto (fun s : ℕ ↦ M_inv + C_z * P_z ^ s) atTop (𝓝 M_inv) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hPz_mem.1.le hPz_mem.2).const_mul C_z)
    refine ge_of_tendsto hlim (Eventually.of_forall fun s ↦ ?_)
    have htri := abs_sub_le (u i)⁻¹ ((m : ℝ) * eigenvectorTracker R s i i)⁻¹ 0
    simp only [sub_zero] at htri
    have h1 := hM_inv i s
    have h2 : |(u i)⁻¹ - ((m : ℝ) * eigenvectorTracker R s i i)⁻¹| ≤ C_z * P_z ^ s := by
      rw [abs_sub_comm]; exact hdiff_z i s
    dsimp [u] at htri h2 ⊢; linarith
  have hrem_le : ∀ ω, matLyapSq M (W_rem ω) / ρ ≤ R_bound ω := by
    intro ω
    let T₁ := -(Pu * perronInvDiag R C hRC * C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω))
    let T₂ := -(Pu * trackerErrDiag R C hRC t * C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω))
    let T₃ := -(algoStepSize lam0 nu t • (Pu * trackerInvDiag R t *
      gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω)))
    have hCpsi := (frob_mul_le C (psiConsensusMat R C hRC (fun j ↦ ψ t j ω))).trans
      (mul_le_mul_of_nonneg_left (frob_psiConsensusMat_le R C hRC _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hT1 : matLyapSq M T₁ ≤
        ‖M‖ * (M_inv ^ 2 * frobPu) * frobC * delta2C R C hRC ^ 2 *
          psiLyapError R C hRC (fun j ↦ ψ t j ω) := by
      dsimp [T₁]
      rw [matLyapSq_neg, Matrix.mul_assoc (Pu * perronInvDiag R C hRC) C]
      have h1 := matLyapSq_mul_le hM (Pu * perronInvDiag R C hRC)
        (C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω))
      have h2 := frob_mul_perronInvDiag_le Pu R C hRC hMinv_nn hu_inv_le
      have h12 : ‖M‖ * ∑ i : Fin m, ∑ j : Fin m, (Pu * perronInvDiag R C hRC) i j ^ 2 ≤
          ‖M‖ * (M_inv ^ 2 * frobPu) := mul_le_mul_of_nonneg_left h2 (norm_nonneg M)
      have hle := h1.trans (mul_le_mul h12 hCpsi
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      linarith
    have hT2 : matLyapSq M T₂ ≤
        ‖M‖ * (C_z ^ 2 * P_z ^ (2 * t) * frobPu) * frobC * delta2C R C hRC ^ 2 *
          psiLyapError R C hRC (fun j ↦ ψ t j ω) := by
      dsimp [T₂]
      rw [matLyapSq_neg, Matrix.mul_assoc (Pu * trackerErrDiag R C hRC t) C]
      have h1 := matLyapSq_mul_le hM (Pu * trackerErrDiag R C hRC t)
        (C * psiConsensusMat R C hRC (fun j ↦ ψ t j ω))
      have h2 := frob_mul_trackerErrDiag_le Pu R C hRC t
        (mul_nonneg hCz_pos.le (pow_nonneg hPz_mem.1.le t)) (fun i ↦ hdiff_z i t)
      have h2' : ∑ i : Fin m, ∑ j : Fin m, (Pu * trackerErrDiag R C hRC t) i j ^ 2 ≤
          C_z ^ 2 * P_z ^ (2 * t) * frobPu := by
        refine h2.trans_eq ?_
        rw [mul_pow, ← pow_mul, mul_comm t 2]
      have h12 : ‖M‖ * ∑ i : Fin m, ∑ j : Fin m, (Pu * trackerErrDiag R C hRC t) i j ^ 2 ≤
          ‖M‖ * (C_z ^ 2 * P_z ^ (2 * t) * frobPu) := mul_le_mul_of_nonneg_left h2' (norm_nonneg M)
      have h12_nn : 0 ≤ ‖M‖ * (C_z ^ 2 * P_z ^ (2 * t) * frobPu) :=
        mul_nonneg (norm_nonneg M) (mul_nonneg (mul_nonneg (sq_nonneg _)
          (pow_nonneg hPz_mem.1.le _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            sq_nonneg _))
      have hle := h1.trans (mul_le_mul h12 hCpsi
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h12_nn)
      linarith
    have hT3 : matLyapSq M T₃ ≤
        algoStepSize lam0 nu t ^ 2 * (‖M‖ * (M_inv ^ 2 * frobPu) * ((m : ℝ) * d_l ^ 2)) := by
      dsimp [T₃]; rw [matLyapSq_neg, matLyapSq_smul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 := matLyapSq_mul_le hM (Pu * trackerInvDiag R t)
        (gradMat gradL (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω))
      have h2 := frob_mul_trackerInvDiag_le Pu R t hMinv_nn (fun i ↦ hM_inv i t)
      have h3 := frob_gradMat_le hAssump3 (fun j k ↦ X j k ω) t (fun j ↦ θ t j ω)
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg M)) h3
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hsum3 : matLyapSq M (W_rem ω) ≤
        3 * matLyapSq M T₁ + 3 * matLyapSq M T₂ + 3 * matLyapSq M T₃ :=
      matLyapSq_add_three_le hM T₁ T₂ T₃
    have h3ρ : 0 ≤ 3 / ρ := by positivity
    have p1 : (3 / ρ) * matLyapSq M T₁ ≤ K2_psi * psiLyapError R C hRC (fun j ↦ ψ t j ω) :=
      (mul_le_mul_of_nonneg_left hT1 h3ρ).trans_eq (by dsimp [K2_psi]; ring)
    have p2 : (3 / ρ) * matLyapSq M T₂ ≤
        K2_err * P_z ^ (2 * t) * psiLyapError R C hRC (fun j ↦ ψ t j ω) :=
      (mul_le_mul_of_nonneg_left hT2 h3ρ).trans_eq (by dsimp [K2_err]; ring)
    have p3 : (3 / ρ) * matLyapSq M T₃ ≤ K2_lam * algoStepSize lam0 nu t ^ 2 :=
      (mul_le_mul_of_nonneg_left hT3 h3ρ).trans_eq (by dsimp [K2_lam]; ring)
    calc matLyapSq M (W_rem ω) / ρ
        ≤ (3 * matLyapSq M T₁ + 3 * matLyapSq M T₂ + 3 * matLyapSq M T₃) / ρ :=
          div_le_div_of_nonneg_right hsum3 hρ_pos.le
      _ = (3 / ρ) * matLyapSq M T₁ + (3 / ρ) * matLyapSq M T₂ + (3 / ρ) * matLyapSq M T₃ := by
          ring
      _ ≤ K2_psi * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
            K2_err * P_z ^ (2 * t) * psiLyapError R C hRC (fun j ↦ ψ t j ω) +
            K2_lam * algoStepSize lam0 nu t ^ 2 := by linarith
      _ = R_bound ω := by dsimp [R_bound]; ring
  have hY_int :
      Integrable (fun ω ↦ matLyapSq M (thetaConsensusMat u (fun j ↦ θ (t + 1) j ω))) μ := by
    simpa only [thetaLyapError_eq_matLyapSq] using
      integrable_thetaLyapError hRC u (hθ_meas (t + 1)) (hθ_int (t + 1))
  have hR_meas : StronglyMeasurable[ℱ t] R_bound :=
    ((measurable_psiLyapError hRC fun j ↦ (hp.2.1 t j).measurable).stronglyMeasurable.const_mul
      _).add stronglyMeasurable_const
  have hR_int : Integrable R_bound μ :=
    ((integrable_psiLyapError hRC (hψ_meas t) (hψ_int t)).const_mul _).add (integrable_const _)
  have hstep := condExp_matLyapSq_contraction_step t hM hρ
    (fun ω ↦ thetaConsensusMat_succ_decomp hRC (hp.2.2.2.2.1 ω) t)
    hY_int
    (measurable_thetaLyapError hRC u fun j ↦ (hp.1 t j).measurable).stronglyMeasurable
    (integrable_thetaLyapError hRC u (hθ_meas t) (hθ_int t))
    hR_meas hR_int hmain_meas
    (fun i ℓ ↦ (hn1_meas i ℓ).add (hn2_meas i ℓ))
    hmain_le hnoise_int hnoise_ce hcross_ce hrem_le
  have hN1_le : N_1 ≤ ‖M‖ * (coeffNoiseR * ((d : ℝ) / 4 *
      ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2)) := by
    dsimp [N_1, coeffNoiseR]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg M)
    calc ∑ i : Fin m, ∑ j : Fin m,
            noiseCoeff Pu R i j ^ 2 * ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
        = ∑ j : Fin m, (∑ i : Fin m, noiseCoeff Pu R i j ^ 2) *
            ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ j : Fin m, (∑ i : Fin m, ∑ k : Fin m, noiseCoeff Pu R i k ^ 2) *
            ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun k ↦ noiseCoeff Pu R i k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ = (∑ i : Fin m, ∑ k : Fin m, noiseCoeff Pu R i k ^ 2) *
            ((d : ℝ) / 4 * ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hN2_le : N_2 ≤ ‖M‖ * (M_inv ^ 2 * coeffNoiseC * ((d : ℝ) / 4 *
      ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2)) := by
    dsimp [N_2, coeffNoiseC, A_n2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg M)
    calc ∑ i : Fin m, ∑ j : Fin m,
            noiseCoeff (-(Pu * trackerInvDiag R t)) C i j ^ 2 *
              ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4))
        ≤ ∑ i : Fin m, ∑ j : Fin m,
            (M_inv ^ 2 * (∑ k : Fin m, |Pu i k| * |C k j|) ^ 2) *
              ((d : ℝ) * (quantStepsize (d0 j) (sigma j) t ^ 2 / 4)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (noiseCoeff_neg_mul_trackerInvDiag_sq_le Pu C R t hMinv_nn (fun k ↦ hM_inv k t) i j)
              (by positivity)
      _ = M_inv ^ 2 * ∑ j : Fin m, (∑ i : Fin m, (∑ k : Fin m, |Pu i k| * |C k j|) ^ 2) *
            ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ M_inv ^ 2 * ∑ j : Fin m,
            (∑ i : Fin m, ∑ l : Fin m, (∑ k : Fin m, |Pu i k| * |C k l|) ^ 2) *
              ((d : ℝ) / 4 * quantStepsize (d0 j) (sigma j) t ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg M_inv)
          exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
            (f := fun l ↦ (∑ k : Fin m, |Pu i k| * |C k l|) ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)
      _ = M_inv ^ 2 * (∑ i : Fin m, ∑ l : Fin m, (∑ k : Fin m, |Pu i k| * |C k l|) ^ 2) *
            ((d : ℝ) / 4 * ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  have hnoise_le : (1 - ρ)⁻¹ * (2 * N_1 + 2 * N_2) ≤
      K2_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 := by
    have hK2_eq : K2_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2 =
        (1 - ρ)⁻¹ * (2 * (‖M‖ * (coeffNoiseR * ((d : ℝ) / 4 *
          ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2))) +
        2 * (‖M‖ * (M_inv ^ 2 * coeffNoiseC * ((d : ℝ) / 4 *
          ∑ j : Fin m, quantStepsize (d0 j) (sigma j) t ^ 2)))) := by
      dsimp [K2_d]; ring
    rw [hK2_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (by linarith))
      (inv_nonneg.mpr h1ρ_pos.le)
  filter_upwards [hstep] with ω hω
  simp_rw [thetaLyapError_eq_matLyapSq] at hω ⊢
  dsimp [R_bound, u, M, ρ] at hω ⊢
  linarith

/-- **Step II almost-sure consensus convergence**: the `R`-Lyapunov iterate consensus error is
almost surely summable and converges to `0`, and each agent's iterate `θ t i` converges almost
surely to `agentAvgTheta (leftPerronVec R C hRC) (θ t)`. -/
theorem step2_theta_consensus_tendsto_zero {m d : ℕ} {Data Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦
      thetaLyapError R C hRC (leftPerronVec R C hRC) (fun j ↦ θ t j ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦
        thetaLyapError R C hRC (leftPerronVec R C hRC) (fun j ↦ θ t j ω)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Summable (fun t ↦
          ‖θ t i ω - agentAvgTheta (leftPerronVec R C hRC) (fun j ↦ θ t j ω)‖ ^ 2) ∧
        Tendsto (fun t ↦
          ‖θ t i ω - agentAvgTheta (leftPerronVec R C hRC) (fun j ↦ θ t j ω)‖) atTop (𝓝 0)) := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  have hθ_int := integrable_theta_norm_sq_of_init hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  obtain ⟨hψ_sum, _, _⟩ := step1_psi_consensus_tendsto_zero hRC hProc hParams hAssump3 hψ0_int
  obtain ⟨K2_psi, hK2_psi, K2_err, hK2_err, P_z, hPz_mem, K2_lam, hK2_lam, K2_d, hK2_d, hcond⟩ :=
    step2_theta_consensus_condExp hRC hPos hProc hParams hAssump3 hθ0_int hψ0_int
  let u := leftPerronVec R C hRC
  let ρ := rhoR R C hRC
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := rhoR_mem_Ioo hRC
  let v : ℕ → Ω → ℝ := fun t ω ↦ thetaLyapError R C hRC u (fun j ↦ θ t j ω)
  let p_det : ℕ → ℝ := fun t ↦
    K2_lam * algoStepSize lam0 nu t ^ 2 +
      K2_d * ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2
  let p : ℕ → Ω → ℝ := fun t ω ↦
    (K2_psi + K2_err * P_z ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω) + p_det t
  have hpdet_sum : Summable p_det :=
    (hParams.summable_algoStepSize_sq.mul_left K2_lam).add
      (hParams.summable_sum_quantStepsize_sq.mul_left K2_d)
  have hp_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ p t ω) := by
    filter_upwards [hψ_sum] with ω hω
    have hpsi_t : Summable (fun t ↦
        (K2_psi + K2_err * P_z ^ (2 * t)) * psiLyapError R C hRC (fun j ↦ ψ t j ω)) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by positivity [hPz_mem.1.le])
        (psiLyapError_nonneg _ _ _ _)) (fun t ↦ ?_) (hω.mul_left (K2_psi + K2_err))
      have hPz_le : P_z ^ (2 * t) ≤ 1 := pow_le_one₀ hPz_mem.1.le hPz_mem.2.le
      exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hPz_le hK2_err])
        (psiLyapError_nonneg _ _ _ _)
    exact hpsi_t.add hpdet_sum
  have hp_nn : ∀ t, 0 ≤ᵐ[μ] p t := fun t ↦ ae_of_all _ fun ω ↦ by
    have h1 : 0 ≤ (K2_psi + K2_err * P_z ^ (2 * t)) *
        psiLyapError R C hRC (fun j ↦ ψ t j ω) :=
      mul_nonneg (add_nonneg hK2_psi (mul_nonneg hK2_err (pow_nonneg hPz_mem.1.le _)))
        (psiLyapError_nonneg _ _ _ _)
    have h2 : 0 ≤ p_det t :=
      add_nonneg (mul_nonneg hK2_lam (sq_nonneg _))
        (mul_nonneg hK2_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact add_nonneg h1 h2
  obtain ⟨hsum_q, htend⟩ := lemma1_almostSupermartingale_tendsto_zero (ℱ := ℱ) (v := v)
    (α := fun _ _ ↦ 0) (p := p) (q := fun _ ↦ ρ)
    (fun t ↦ (measurable_thetaLyapError hRC u fun j ↦ (hp.1 t j).measurable).stronglyMeasurable)
    (fun _ ↦ stronglyMeasurable_const)
    (fun t ↦ ((measurable_psiLyapError hRC fun j ↦
      (hp.2.1 t j).measurable).stronglyMeasurable.const_mul _).add stronglyMeasurable_const)
    (fun t ↦ integrable_thetaLyapError hRC u
      (fun j ↦ (hp.1 t j).measurable.mono (ℱ.le t) le_rfl) (hθ_int t))
    (fun _ ↦ ae_of_all _ fun _ ↦ thetaLyapError_nonneg _ _ _ _ _)
    (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    hp_nn (fun _ ↦ hρ.1.le)
    (fun hns ↦ hρ.1.ne' (tendsto_const_nhds_iff.mp hns.tendsto_atTop_zero))
    (ae_of_all _ fun _ ↦ summable_zero) hp_sum
    (fun t ↦ by
      filter_upwards [hcond t] with ω hω
      dsimp [v, p, p_det, ρ, u] at hω ⊢
      linarith)
  have hsum_v : ∀ᵐ ω ∂μ, Summable (fun t ↦ v t ω) := by
    filter_upwards [hsum_q] with ω hω
    exact (summable_mul_left_iff hρ.1.ne').mp hω
  refine ⟨hsum_v, htend, ?_⟩
  filter_upwards [hsum_v, htend] with ω hsumω htendω
  intro i
  have hbound : ∀ t : ℕ,
      ‖θ t i ω - agentAvgTheta u (fun j ↦ θ t j ω)‖ ^ 2 ≤ delta2R R C hRC ^ 2 * v t ω := fun t ↦
    (Finset.single_le_sum (f := fun k ↦ ‖θ t k ω - agentAvgTheta u (fun j ↦ θ t j ω)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (sum_theta_sub_sq_le_delta2R_sq_mul_thetaLyapError R C hRC u _)
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound (hsumω.mul_left _), ?_⟩
  have hsq_tend : Tendsto (fun t ↦ ‖θ t i ω - agentAvgTheta u (fun j ↦ θ t j ω)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htendω.const_mul (delta2R R C hRC ^ 2))
      (fun _ ↦ sq_nonneg _) hbound
  have hsqrt := hsq_tend.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end Step2Consensus

end

end Papers.arxiv_2605_29845
