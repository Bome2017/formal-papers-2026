module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.ActorCritic
public import Papers.arxiv_2601_05868.AdjointHessian
public import Papers.arxiv_2601_05868.PolicyGradientBenchmark

/-!
# End-to-End Cross-Module Synthesis for `arXiv:2601.05868v1`

This module provides end-to-end cross-module synthesis theorems uniting the Bayesian inverse
problem, low-rank Laplace and active-subspace/PCA/LANO dimension reduction, finite-horizon
deterministic policy gradient and actor-critic reinforcement learning pipeline, and contaminant
advection-diffusion adjoint/Hessian analysis of Kaichen Shen and Peng Chen, *Sequential Bayesian
Optimal Experimental Design in Infinite Dimensions via Policy Gradient Reinforcement Learning*
(`arXiv:2601.05868v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2601_05868.synthesis_hilbert_sboed_surrogate_dOpt`: bridges the Hilbert Matérn
  prior (`d_x = 2, α = 2, γ = 0.1, δ = 0.8`), 4-stage `K = 19` observation schedule, sequential
  Bayesian posterior updating, incremental vs. terminal D-optimality telescoping, active subspace
  and PCA projections, full-space vs. reduced Sylvester D-optimality, and MAP proxy stability.
- `Papers.arxiv_2601_05868.synthesis_actor_critic_pgrl_contaminant_safety`: instantiates the
  4-stage 3-sensor (`S = 3, N = 4, K = 19`) contaminant case-study actor (`actorInputDim 4 6 19 =
  79`, flattened `193`, hidden `[1930, 1930]`) and critic (`criticInputDim 4 6 19 = 85`, flattened
  `199`, hidden `[1990, 1990]`) architectures on `lanoPgrlRollout`, proves strict interior sensor
  safety in `casePhysicalDomain`, establishes the closed-loop Laplace/spectral D-optimality reward
  equivalence, and pairs it with the critic-error bound and two-stage Gaussian DPG benchmark.
- `Papers.arxiv_2601_05868.synthesis_contaminant_pde_adjoint_flow`: unites the perforated
  two-building contaminant domain `casePhysicalDomain`, steady Navier–Stokes wall-normal
  orthogonality under reversed boundary velocities `boundaryVelG2 = -boundaryVelG1` on a domain
  `(Ω_ns, n_ns)` satisfying `IsCaseBoundaryWallNormal`, Robin prior operator self-adjointness and
  weak/strong gradient and Hessian duality on a smooth Gauss–Green domain `(Ω, D)`, Gauss–Newton
  positive semidefiniteness, the repaired incremental forward problem (`2 m \tilde{m}` initial
  condition), and sensitivity/backward-adjoint conservation along a smooth divergence-free flow `v`.
- `Papers.arxiv_2601_05868.synthesis_contaminant_pde_adjoint_flow_nonvacuous`: witnesses joint
  non-vacuity on `casePhysicalDomain`, `ball 0 1`, `swirlingDiskVelocity`, and `robinDiskWitness`.

## Source correspondence

Integrates Sections 2–7 of `main-r1.tex`.

## Formalization Notes

Documents and integrates the Section 6.4 (`\eqref{eq: incremental forward problem weak form}`)
counterexample and repaired initial condition from `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05868

/-! ### 1. Hilbert-Space Bayesian SBOED, Surrogate Reduction, and Sylvester D-Optimality -/

section SynthesisBayesianSurrogate

/-- **End-to-end Bayesian SBOED and LANO surrogate D-optimality synthesis**: unites the Hilbert
Matérn prior (`d_x = 2, α = 2, γ = 0.1, δ = 0.8`), `caseStageSchedule` (`N = 4, K = 19`)
sequential Bayesian updating coherence, incremental-vs.-terminal D-optimality telescoping,
active subspace and PCA dual dimension reductions, LANO reduced-space Sylvester D-optimality
equivalence, and prior-sample vs. MAP proxy perturbation stability. -/
theorem synthesis_hilbert_sboed_surrogate_dOpt
    {d_m d_u r_m r_u d_enc_m d_enc_u d_z d_a d_ff : ℕ}
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff 19)
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hC : C_prior.PosDef) (m_prior : Fin d_m → ℝ)
    {J_bar : Matrix (Fin d_m) (Fin d_m) ℝ} {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ}
    {lam_as : Fin r_m → ℝ} (has : IsActiveSubspaceBasis C_prior J_bar Ψ_m lam_as)
    {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} (hpca : IsPcaBasis Ψ_u)
    {Γ_noise : Matrix (Fin 6) (Fin 6) ℝ} (hΓ : Γ_noise.PosDef)
    (B_seq : Fin 4 → Matrix (Fin 6) (Fin d_u) ℝ)
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) (β_MAP : Fin r_m → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0) ≤
      reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0) + ε • 1)
    (h₂₁ : reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0) ≤
      reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0) + ε • 1)
    {V : Matrix (Fin r_m) (Fin r_m) ℝ} {lam_red : Fin r_m → ℝ}
    (hV : Matrix.IsPencilEigenbasis
      (reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0)) 1 V lam_red) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
    let μ_prior := maternHilbertPrior (0 : lp (fun _ : ℕ ↦ ℝ) 2) 2 caseGamma caseDelta 2
    let B_obs : lp (fun _ : ℕ ↦ ℝ) 2 → EuclideanSpace ℝ (Fin 6) :=
      fun v ↦ WithLp.toLp 2 fun _ ↦ v 0
    let F_obs : Fin 19 → lp (fun _ : ℕ ↦ ℝ) 2 → EuclideanSpace ℝ (Fin 6) :=
      fun k ↦ hilbertPtoMap B_obs fun m ↦ caseObsTime k • m
    let J_red := net.predictReducedJacobian Real.tanh (Real.elu 1) eps
      (asProject C_prior m_prior Ψ_m m_samp) β_u0
    (Summable (maternWeylEigenvalue 2 caseGamma caseDelta 2) ∧ IsGaussian μ_prior) ∧
    (∑ n : Fin 4, (caseStageSchedule n).card = 19) ∧
    (∀ y : Fin 19 → EuclideanSpace ℝ (Fin 6),
      let μ₂ := bayesianPosterior (bayesianPosterior μ_prior Γ_noise
        (caseStageSchedule 0 ∪ caseStageSchedule 1) F_obs y) Γ_noise
        (caseStageSchedule 2 ∪ caseStageSchedule 3) F_obs y
      0 < modelEvidence μ_prior Γ_noise Finset.univ F_obs y ∧
        μ₂ = bayesianPosterior μ_prior Γ_noise Finset.univ F_obs y) ∧
    (∀ {D Y : Type*} (covFn : ∀ n, ExperimentHistory D Y n → Matrix (Fin d_m) (Fin d_m) ℝ),
      (∀ n x, (covFn n x).PosDef) → ∀ (π : PolicySeq D Y 4) (y_seq : Fin 4 → Y),
      episodeReturn (fun n x d y ↦ logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x))
        (incrementalTerminalReward 4) π y_seq =
      episodeReturn (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn 4 xN) (covFn 0 (emptyHistory D Y))) π y_seq) ∧
    (asProject C_prior m_prior Ψ_m (asReconstruct m_prior Ψ_m β_MAP) = β_MAP ∧
      pcaProject (0 : Fin d_u → ℝ) Ψ_u (pcaReconstruct 0 Ψ_u β_u0) = β_u0) ∧
    (lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq caseStageSchedule eps β_u0
        m_samp =
      covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B_seq caseStageSchedule Ψ_u Ψ_m J_red)) ∧
      lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq caseStageSchedule eps β_u0
        m_samp = spectralDOptimality lam_red) ∧
    |(1 / 2 : ℝ) * Real.log (1 + reducedGaussNewtonHessian Γ_noise B_seq caseStageSchedule Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0)).det -
      lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq caseStageSchedule eps β_u0
        m_samp| ≤ ((r_m : ℝ) / 2) * Real.log (1 + ε) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  intro _ _ μ_prior B_obs F_obs J_red
  have hΨ_m := (isActiveSubspaceBasis_iff.mp has).1
  have hF_meas : ∀ k : Fin 19, Measurable (F_obs k) := fun k ↦ by
    have hcont : Continuous (F_obs k) := by
      dsimp only [F_obs, B_obs]
      rw [hilbertPtoMap_def]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ?_)
      have hev : (fun m : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (caseObsTime k • m) 0) =
          fun m ↦ caseObsTime k * lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 m := by
        ext m; simp
      rw [hev]
      exact continuous_const.mul (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
    exact hcont.measurable
  refine ⟨⟨summable_maternWeylEigenvalue_two_two caseGamma_pos caseDelta_pos,
      instIsGaussianMaternHilbertPrior _ 2 caseGamma caseDelta 2⟩,
    sum_card_caseStageSchedule, fun y ↦ ?_, fun covFn hPD π y_seq ↦
      episodeReturn_incremental_eq_terminal covFn hPD π y_seq,
    ⟨asProject_asReconstruct hΨ_m m_prior β_MAP, pcaProject_pcaReconstruct hpca 0 β_u0⟩,
    lanoPgrlTerminalReward_eq_covDOptimality net hC m_prior hΨ_m Ψ_u hΓ B_seq caseStageSchedule
      eps β_u0 m_samp hV,
    abs_lanoPgrlTerminalReward_sub_map_le net C_prior m_prior Ψ_m Ψ_u hΓ B_seq caseStageSchedule
      eps β_u0 m_samp β_MAP hε h₁₂ h₂₁⟩
  have hdisj : Disjoint (caseStageSchedule 0 ∪ caseStageSchedule 1)
      (caseStageSchedule 2 ∪ caseStageSchedule 3) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_union.mp hk1 with h0 | h1 <;> rcases Finset.mem_union.mp hk2 with h2 | h3
    · exact Finset.disjoint_left.mp (pairwiseDisjoint_caseStageSchedule (Set.mem_univ 0)
        (Set.mem_univ 2) (by decide)) h0 h2
    · exact Finset.disjoint_left.mp (pairwiseDisjoint_caseStageSchedule (Set.mem_univ 0)
        (Set.mem_univ 3) (by decide)) h0 h3
    · exact Finset.disjoint_left.mp (pairwiseDisjoint_caseStageSchedule (Set.mem_univ 1)
        (Set.mem_univ 2) (by decide)) h1 h2
    · exact Finset.disjoint_left.mp (pairwiseDisjoint_caseStageSchedule (Set.mem_univ 1)
        (Set.mem_univ 3) (by decide)) h1 h3
  have hunion : (caseStageSchedule 0 ∪ caseStageSchedule 1) ∪
      (caseStageSchedule 2 ∪ caseStageSchedule 3) = Finset.univ := by
    rw [← biUnion_caseStageSchedule]
    ext k; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((hk | hk) | (hk | hk))
      · exact ⟨0, hk⟩
      · exact ⟨1, hk⟩
      · exact ⟨2, hk⟩
      · exact ⟨3, hk⟩
    · rintro ⟨n, hn⟩; fin_cases n
      · exact Or.inl (Or.inl hn)
      · exact Or.inl (Or.inr hn)
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr hn)
  refine ⟨modelEvidence_pos μ_prior hΓ Finset.univ hF_meas y, ?_⟩
  rw [bayesianPosterior_stage_update μ_prior hΓ hdisj hF_meas y, hunion]

end SynthesisBayesianSurrogate

/-! ### 2. Actor-Critic PGRL Pipeline & Contaminant Domain Sensor Box Safety -/

section SynthesisActorCriticSafety

/-- **End-to-end actor-critic LANO-PGRL and contaminant 3-sensor safety synthesis** (`N = 4, S = 3,
K = 19`): verifies `actorInputDim 4 6 19 = 79`, `criticInputDim 4 6 19 = 85`, and the flattened
stage-observation widths `actorInputDim 4 6 (19 * 3) = 193`, `criticInputDim 4 6 (19 * 3) = 199`
with two-hidden-layer `10 d_in` widths `[1930, 1930]` and `[1990, 1990]`, strict interior
membership of every closed-loop Algorithm 1 sensor trajectory point
`WithLp.toLp 2 (sensorTrajectory p₀ d_ep k s) ∈ casePhysicalDomain` avoiding both building obstacles
`caseBuildingOne` and `caseBuildingTwo`, exact Laplace D-optimality reward equivalence, zero critic
TD-MSE loss on constant terminal predictions, strict exponential learning-rate decay, and positivity
of the benchmark deterministic policy gradient. -/
theorem synthesis_actor_critic_pgrl_contaminant_safety
    {d_m d_u r_m r_u d_enc_m d_enc_u d_z d_a d_ff : ℕ}
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff 19)
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hC : C_prior.PosDef) (m_prior : Fin d_m → ℝ)
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1)
    (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    {Γ_noise : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ_noise.PosDef)
    (B_map : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin d_u) ℝ)
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) (noise : Fin 19 → Fin 3 → ℝ)
    (actorChain : NeuralNetwork.ANNChain (actorInputDim 4 6 (19 * 3)) 6)
    (criticChain : NeuralNetwork.ANNChain (criticInputDim 4 6 (19 * 3)) 1)
    (hactor_arch : actorChain.hiddenLength = 2 ∧ actorChain.hiddenDim = [1930, 1930])
    (hcritic_arch : criticChain.hiddenLength = 2 ∧ criticChain.hiddenDim = [1990, 1990]) :
    let a₁ : Fin 3 → ℝ := ![0.025, 0.600, 0.025]
    let b₁ : Fin 3 → ℝ := ![0.575, 0.975, 0.975]
    let a₂ : Fin 3 → ℝ := ![0.425, 0.150, 0.025]
    let b₂ : Fin 3 → ℝ := ![0.975, 0.575, 0.125]
    let p₀ : Fin 3 → Fin 2 → ℝ := ![![0.300, 0.700], ![0.800, 0.375], ![0.500, 0.075]]
    let bound : Fin 6 → ℝ := sensorStepBound 4 a₁ b₁ a₂ b₂ p₀
    let π := evalActorNet actorChain bound
    let ep := lanoPgrlRollout net C_prior m_prior Ψ_m u_bar Ψ_u Γ_noise B_map caseStageSchedule
      eps β_u0 π m_samp noise
    let d_ep : Fin 4 → Fin 6 → ℝ := fun n ↦ (ep.1 n).1
    (actorInputDim 4 6 19 = 79 ∧ criticInputDim 4 6 19 = 85 ∧
      actorInputDim 4 6 (19 * 3) = 193 ∧ criticInputDim 4 6 (19 * 3) = 199 ∧
      actorChain.hiddenLength = 2 ∧ actorChain.hiddenDim = [1930, 1930] ∧
      criticChain.hiddenLength = 2 ∧ criticChain.hiddenDim = [1990, 1990]) ∧
    (∀ (k : Fin 5) (s : Fin 3),
      sensorTrajectory p₀ d_ep k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
        sensorTrajectory p₀ d_ep k s 1 ∈ Set.Icc (a₂ s) (b₂ s) ∧
        WithLp.toLp 2 (sensorTrajectory p₀ d_ep k s) ∈ casePhysicalDomain) ∧
    (0 ≤ ep.2 ∧ ep.2 = covDOptimality C_prior (laplacePostCov C_prior
      (surrogateFullGaussNewtonHessian Γ_noise C_prior (fun n ↦ B_map (d_ep n)) caseStageSchedule
        Ψ_u Ψ_m (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0)))) ∧
    criticTdLoss (fun _ : Fin 1 ↦ fun _ : Fin 4 ↦ ep.2) 0 (fun _ ↦ ep.2) = 0 ∧
    (0 < expLrSchedule actorInitLr lrDecayFactor 1 ∧
      expLrSchedule actorInitLr lrDecayFactor 1 < expLrSchedule actorInitLr lrDecayFactor 0) ∧
    (0 < deriv (fun t : ℝ ↦ mdpDensityObjective volume benchGaussKernel (fun _ _ _ _ ↦ 0)
      benchGTerm (unifiedParamPolicySeq benchPolicyParam ![t])) 0) := by
  intro a₁ b₁ a₂ b₂ p₀ bound π ep d_ep
  have hdims : actorInputDim 4 6 19 = 79 ∧ criticInputDim 4 6 19 = 85 ∧
      actorInputDim 4 6 (19 * 3) = 193 ∧ criticInputDim 4 6 (19 * 3) = 199 := by
    norm_num [actorInputDim_def, criticInputDim_def]
  have hd_eq : d_ep = rolloutDesign π (surrogateClosedLoopObs π B_map caseStageSchedule
      (net.predictState u_bar Ψ_u Real.tanh (Real.elu 1) eps
        (asProject C_prior m_prior Ψ_m m_samp) β_u0)
      noise) := by
    ext n q; dsimp only [d_ep, ep]
    rw [fst_lanoPgrlRollout_design, surrogateClosedLoopDesign_eq_rolloutDesign]
  have hsafe : ∀ (k : Fin 5) (s : Fin 3),
      sensorTrajectory p₀ d_ep k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
        sensorTrajectory p₀ d_ep k s 1 ∈ Set.Icc (a₂ s) (b₂ s) ∧
        WithLp.toLp 2 (sensorTrajectory p₀ d_ep k s) ∈ casePhysicalDomain := fun k s ↦ by
    have hbox : sensorTrajectory p₀ d_ep k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
        sensorTrajectory p₀ d_ep k s 1 ∈ Set.Icc (a₂ s) (b₂ s) := by
      rw [hd_eq]
      have hp₀ : p₀ s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧ p₀ s 1 ∈ Set.Icc (a₂ s) (b₂ s) := by
        fin_cases s <;> simp [p₀, a₁, b₁, a₂, b₂] <;> norm_num
      exact actorPolicy_sensorTrajectory_mem_box (by omega) a₁ b₁ a₂ b₂ p₀ actorChain _ hp₀.1
        hp₀.2 k
    refine ⟨hbox.1, hbox.2, ?_⟩
    rw [casePhysicalDomain_def, mem_ofPred_eq]
    have hx := hbox.1; have hy := hbox.2
    rw [mem_Icc] at hx hy
    have h0eq :
        (WithLp.toLp 2 (sensorTrajectory p₀ d_ep k s)) 0 = sensorTrajectory p₀ d_ep k s 0 := rfl
    have h1eq :
        (WithLp.toLp 2 (sensorTrajectory p₀ d_ep k s)) 1 = sensorTrajectory p₀ d_ep k s 1 := rfl
    rw [h0eq, h1eq]
    fin_cases s
    · have h0l : (0.025 : ℝ) ≤ sensorTrajectory p₀ d_ep k 0 0 := by
        simpa [a₁] using hx.1
      have h0u : sensorTrajectory p₀ d_ep k 0 0 ≤ (0.575 : ℝ) := by
        simpa [b₁] using hx.2
      have h1l : (0.425 : ℝ) ≤ sensorTrajectory p₀ d_ep k 0 1 := by
        simpa [a₂] using hy.1
      have h1u : sensorTrajectory p₀ d_ep k 0 1 ≤ (0.975 : ℝ) := by
        simpa [b₂] using hy.2
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · change 0 < sensorTrajectory p₀ d_ep k 0 0; linarith
      · change sensorTrajectory p₀ d_ep k 0 0 < 1; linarith
      · change 0 < sensorTrajectory p₀ d_ep k 0 1; linarith
      · change sensorTrajectory p₀ d_ep k 0 1 < 1; linarith
      · change sensorTrajectory p₀ d_ep k 0 0 ∈ Icc (0.25 : ℝ) 0.50 ∧
          sensorTrajectory p₀ d_ep k 0 1 ∈ Icc (0.15 : ℝ) 0.40 at h
        linarith [h1l, h.2.2]
      · change sensorTrajectory p₀ d_ep k 0 0 ∈ Icc (0.60 : ℝ) 0.75 ∧
          sensorTrajectory p₀ d_ep k 0 1 ∈ Icc (0.60 : ℝ) 0.85 at h
        linarith [h0u, h.1.1]
    · have h0l : (0.600 : ℝ) ≤ sensorTrajectory p₀ d_ep k 1 0 := by
        simpa [a₁] using hx.1
      have h0u : sensorTrajectory p₀ d_ep k 1 0 ≤ (0.975 : ℝ) := by
        simpa [b₁] using hx.2
      have h1l : (0.150 : ℝ) ≤ sensorTrajectory p₀ d_ep k 1 1 := by
        simpa [a₂] using hy.1
      have h1u : sensorTrajectory p₀ d_ep k 1 1 ≤ (0.575 : ℝ) := by
        simpa [b₂] using hy.2
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · change 0 < sensorTrajectory p₀ d_ep k 1 0; linarith
      · change sensorTrajectory p₀ d_ep k 1 0 < 1; linarith
      · change 0 < sensorTrajectory p₀ d_ep k 1 1; linarith
      · change sensorTrajectory p₀ d_ep k 1 1 < 1; linarith
      · change sensorTrajectory p₀ d_ep k 1 0 ∈ Icc (0.25 : ℝ) 0.50 ∧
          sensorTrajectory p₀ d_ep k 1 1 ∈ Icc (0.15 : ℝ) 0.40 at h
        linarith [h0l, h.1.2]
      · change sensorTrajectory p₀ d_ep k 1 0 ∈ Icc (0.60 : ℝ) 0.75 ∧
          sensorTrajectory p₀ d_ep k 1 1 ∈ Icc (0.60 : ℝ) 0.85 at h
        linarith [h1u, h.2.1]
    · have h0l : (0.025 : ℝ) ≤ sensorTrajectory p₀ d_ep k 2 0 := by
        simpa [a₁] using hx.1
      have h0u : sensorTrajectory p₀ d_ep k 2 0 ≤ (0.975 : ℝ) := by
        simpa [b₁] using hx.2
      have h1l : (0.025 : ℝ) ≤ sensorTrajectory p₀ d_ep k 2 1 := by
        simpa [a₂] using hy.1
      have h1u : sensorTrajectory p₀ d_ep k 2 1 ≤ (0.125 : ℝ) := by
        simpa [b₂] using hy.2
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · change 0 < sensorTrajectory p₀ d_ep k 2 0; linarith
      · change sensorTrajectory p₀ d_ep k 2 0 < 1; linarith
      · change 0 < sensorTrajectory p₀ d_ep k 2 1; linarith
      · change sensorTrajectory p₀ d_ep k 2 1 < 1; linarith
      · change sensorTrajectory p₀ d_ep k 2 0 ∈ Icc (0.25 : ℝ) 0.50 ∧
          sensorTrajectory p₀ d_ep k 2 1 ∈ Icc (0.15 : ℝ) 0.40 at h
        linarith [h1u, h.2.1]
      · change sensorTrajectory p₀ d_ep k 2 0 ∈ Icc (0.60 : ℝ) 0.75 ∧
          sensorTrajectory p₀ d_ep k 2 1 ∈ Icc (0.60 : ℝ) 0.85 at h
        linarith [h1u, h.2.1]
  have hep_eq_lano : ep.2 = lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise
      (fun n ↦ B_map (d_ep n)) caseStageSchedule eps β_u0 m_samp := by
    dsimp only [ep, d_ep]; rw [lanoPgrlRollout_def]
  have hep_nn : 0 ≤ ep.2 := by
    rw [hep_eq_lano]
    exact lanoPgrlTerminalReward_nonneg net C_prior m_prior Ψ_m Ψ_u hΓ _ caseStageSchedule eps
      β_u0 m_samp
  have hep_eq : ep.2 = covDOptimality C_prior (laplacePostCov C_prior
      (surrogateFullGaussNewtonHessian Γ_noise C_prior (fun n ↦ B_map (d_ep n)) caseStageSchedule
        Ψ_u Ψ_m (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0))) := by
    rw [hep_eq_lano, lanoPgrlTerminalReward_def,
      covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m]
  have htd : criticTdLoss (fun _ : Fin 1 ↦ fun _ : Fin 4 ↦ ep.2) 0 (fun _ ↦ ep.2) = 0 :=
    (criticTdLoss_zero_stage_eq_zero_iff Nat.zero_lt_one _ _).mpr fun _ _ ↦ rfl
  have hlr : 0 < expLrSchedule actorInitLr lrDecayFactor 1 ∧
      expLrSchedule actorInitLr lrDecayFactor 1 < expLrSchedule actorInitLr lrDecayFactor 0 :=
    ⟨expLrSchedule_pos (by rw [actorInitLr_def]; norm_num) (by rw [lrDecayFactor_def]; norm_num) 1,
      strictAnti_expLrSchedule (by rw [actorInitLr_def]; norm_num)
        (by rw [lrDecayFactor_def]; norm_num) (by rw [lrDecayFactor_def]; norm_num) Nat.zero_lt_one⟩
  exact ⟨⟨hdims.1, hdims.2.1, hdims.2.2.1, hdims.2.2.2, hactor_arch.1, hactor_arch.2,
      hcritic_arch.1, hcritic_arch.2⟩, hsafe,
    ⟨hep_nn, hep_eq⟩, htd, hlr, benchmark_two_stage_gaussian_dpg.2.1⟩

end SynthesisActorCriticSafety

/-! ### 3. Contaminant PDE, Adjoint Conservation, and Incremental Erratum Synthesis -/

section SynthesisContaminantPde

/-- **End-to-end contaminant PDE, Robin prior self-adjointness, adjoint conservation, and erratum
synthesis**: unites the two-building unit-square domain `casePhysicalDomain`, steady Navier–Stokes
wall-normal orthogonality under reversed boundary velocities `boundaryVelG2 = -boundaryVelG1` on a
boundary-value domain `(Ω_ns, n_ns)` satisfying `IsCaseBoundaryWallNormal`, Robin-symmetric elliptic
Matérn operator `ellipticMaternOp`, weak/strong gradient and Hessian identities on a smooth
Gauss–Green domain `(Ω, D)`, Gauss–Newton positive semidefiniteness, the unit-disk counterexample
and repaired initial condition `2 * m * m_tilde` for
`\eqref{eq: incremental forward problem weak form}`, and sensitivity/backward-adjoint conservation
along a smooth divergence-free tangential velocity field `v` on `(Ω, D)`. -/
theorem synthesis_contaminant_pde_adjoint_flow
    {Ω_ns : Set (EuclideanSpace ℝ (Fin 2))}
    {n_ns : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol₁ : IsSteadyNavierStokesSolution Ω_ns caseReynolds boundaryVelG1 v₁ q₁)
    (hsol₂ : IsSteadyNavierStokesSolution Ω_ns caseReynolds boundaryVelG2 v₂ q₂)
    (hwall : ∀ x ∈ frontier Ω_ns, IsCaseBoundaryWallNormal x (n_ns x))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {D : MeasureTheory.GaussGreenBundle 2}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv_cd : ContDiff ℝ 1 v)
    (hdiv : ∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0)
    (hvn : ∀ x ∈ frontier Ω, ⟪v x, D.outwardNormal x⟫_ℝ = 0)
    {m_prior p0 m m_hat m_tilde : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : ContDiff ℝ 4 m) (hm_prior : ContDiff ℝ 4 m_prior)
    (hm_hat : ContDiff ℝ 2 m_hat) (hm_tilde : ContDiff ℝ 4 m_tilde)
    (hp0 : Continuous p0)
    (hbc_Am : ∀ x ∈ frontier Ω,
      caseGamma * ⟪gradient (ellipticMaternOp caseGamma caseDelta
        (fun z ↦ m z - m_prior z)) x, D.outwardNormal x⟫_ℝ +
        caseRobinBeta caseGamma caseDelta *
          ellipticMaternOp caseGamma caseDelta (fun z ↦ m z - m_prior z) x = 0)
    (hbc_Atilde : ∀ x ∈ frontier Ω,
      caseGamma * ⟪gradient (ellipticMaternOp caseGamma caseDelta m_tilde) x,
        D.outwardNormal x⟫_ℝ +
        caseRobinBeta caseGamma caseDelta * ellipticMaternOp caseGamma caseDelta m_tilde x = 0)
    (hbc_hat : ∀ x ∈ frontier Ω,
      caseGamma * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ +
        caseRobinBeta caseGamma caseDelta * m_hat x = 0)
    {K d_y : ℕ} (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (active : Finset (Fin K))
    {u_hat p_tilde u_sens p_adj : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_hat_t : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp_tilde_t : ContDiff ℝ 1 (Function.uncurry p_tilde))
    (hfwd_hat : repairedIncrementalForwardWeak Ω caseTerminalTime caseDiffusivity v
      u_hat p_tilde = 0)
    (hic_hat : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hadj_tilde : incrementalAdjointWeak Ω caseTerminalTime caseDiffusivity 0.01 v t_obs B
      active u_hat p_tilde u_hat = 0)
    (hp_tilde_T : ∀ x ∈ Ω, p_tilde caseTerminalTime x = 0)
    (hu_sens_t : ContDiff ℝ 1 (Function.uncurry u_sens))
    (hp_adj_t : ContDiff ℝ 1 (Function.uncurry p_adj))
    (hu_sens_x : ∀ τ ∈ Ioo 0 caseTerminalTime, ContDiff ℝ 2 (u_sens τ))
    (hp_adj_x : ∀ τ ∈ Ioo 0 caseTerminalTime, ContDiff ℝ 2 (p_adj τ))
    (hu_sens_pde : ∀ τ ∈ Ioo 0 caseTerminalTime, ∀ x ∈ Ω,
      advectionDiffusionOp caseDiffusivity v u_sens τ x = 0)
    (hp_adj_pde : ∀ τ ∈ Ioo 0 caseTerminalTime, ∀ x ∈ Ω,
      backwardAdjointOp caseDiffusivity v p_adj τ x = 0)
    (hu_sens_bc : ∀ τ ∈ Ioo 0 caseTerminalTime, ∀ x ∈ frontier Ω,
      ⟪gradient (u_sens τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hp_adj_bc : ∀ τ ∈ Ioo 0 caseTerminalTime, ∀ x ∈ frontier Ω,
      ⟪gradient (p_adj τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hsens0 : ∀ x ∈ Ω, u_sens 0 x = 2 * m x * m_hat x)
    (hadjT : ∀ x ∈ Ω, p_adj caseTerminalTime x = u_sens caseTerminalTime x) :
    (IsOpen casePhysicalDomain ∧ Bornology.IsBounded casePhysicalDomain ∧
      0 < caseRobinBeta caseGamma caseDelta) ∧
    ((∀ x, boundaryVelG2 x = -boundaryVelG1 x) ∧
      (∀ x ∈ frontier Ω_ns, ⟪v₁ x, n_ns x⟫_ℝ = 0) ∧
      (∀ x ∈ frontier Ω_ns, ⟪v₂ x, n_ns x⟫_ℝ = 0)) ∧
    (∫ x in Ω, ellipticMaternOp caseGamma caseDelta (fun z ↦ m z - m_prior z) x *
        ellipticMaternOp caseGamma caseDelta m_hat x) =
      ∫ x in Ω, ellipticMaternOp caseGamma caseDelta
        (ellipticMaternOp caseGamma caseDelta (fun z ↦ m z - m_prior z)) x * m_hat x ∧
    costGradWeak Ω caseGamma caseDelta m_prior p0 m m_hat =
      ∫ x in Ω, costGradStrong caseGamma caseDelta m_prior p0 m x * m_hat x ∧
    costHessWeak Ω caseGamma caseDelta p0 (p_tilde 0) m m_tilde m_hat =
      ∫ x in Ω, costHessStrong caseGamma caseDelta p0 (p_tilde 0) m m_tilde x * m_hat x ∧
    0 ≤ gaussNewtonHessWeak Ω caseGamma caseDelta (p_tilde 0) m m_hat m_hat ∧
    (¬ ∃ u_tilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 (Function.uncurry u_tilde) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u_tilde 0 x = 0) ∧
      ∀ p_hat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 (Function.uncurry p_hat) →
        (∀ x : EuclideanSpace ℝ (Fin 2), p_hat caseTerminalTime x = 0) →
        paperIncrementalForwardWeak (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          caseTerminalTime caseDiffusivity 0
          (fun _ ↦ casePriorMean) (fun _ ↦ 1) u_tilde p_hat = 0) ∧
    (∃ u_tilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ (Function.uncurry u_tilde) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        u_tilde 0 x = 2 * casePriorMean * 1) ∧
      ∀ p_hat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        repairedIncrementalForwardWeak (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          caseTerminalTime caseDiffusivity 0 u_tilde p_hat = 0) ∧
    (∫ x in Ω, (u_sens caseTerminalTime x) ^ 2) =
      ∫ x in Ω, (2 * m x * p_adj 0 x) * m_hat x := by
  have hvn₁ := steadyNavierStokes_boundary_normal_eq_zero hsol₁ (Or.inl rfl) hwall
  have hvn₂ := steadyNavierStokes_boundary_normal_eq_zero hsol₂ (Or.inr rfl) hwall
  refine ⟨⟨isOpen_casePhysicalDomain, isBounded_casePhysicalDomain,
      caseRobinBeta_caseGamma_caseDelta_pos⟩,
    ⟨boundaryVelG2_apply, hvn₁, hvn₂⟩,
    ellipticMaternOp_sq_robin hΩ_bd hGG caseGamma caseDelta (caseRobinBeta caseGamma caseDelta)
      hm hm_prior hm_hat hbc_Am hbc_hat,
    costGradWeak_eq_strong_robin hΩ_bd hGG caseGamma caseDelta (caseRobinBeta caseGamma caseDelta)
      hm hm_prior hm_hat hp0 hbc_Am hbc_hat,
    costHessWeak_eq_strong_robin hΩ_bd hGG caseGamma caseDelta (caseRobinBeta caseGamma caseDelta)
      hm.continuous hm_tilde hm_hat hp0
      (hp_tilde_t.continuous.comp (continuous_const.prodMk continuous_id)) hbc_Atilde hbc_hat,
    gaussNewtonHessWeak_self_nonneg hΩ_open hΩ_bd caseTerminalTime_pos.le hv_cd.continuous
      t_obs B active caseGamma caseDelta hu_hat_t hp_tilde_t hfwd_hat hic_hat hadj_tilde
      hp_tilde_T,
    not_exists_paperIncrementalForwardWeak_ball2.2,
    exists_repairedIncrementalForwardWeak_ball2,
    adjoint_jacobian_norm_sq_eq hΩ_open hΩ_bd hGG caseTerminalTime_pos.le hv_cd hdiv hvn
      hu_sens_t hp_adj_t hu_sens_x hp_adj_x hu_sens_pde hp_adj_pde hu_sens_bc hp_adj_bc
      hsens0 hadjT⟩

/-- **Joint non-vacuity witness** for the decoupled contaminant PDE synthesis: on
`casePhysicalDomain`, the outer/interior wall normal satisfies `IsCaseBoundaryWallNormal` and both
`boundaryVelG1` and `boundaryVelG2` are wall-orthogonal; on the smooth Gauss–Green unit disk
`(ball 0 1, TauCeti.PDE.ballGaussGreenBundle 0 1)`, `swirlingDiskVelocity` is smooth, nonzero,
divergence-free, and tangential, `robinDiskWitness` provides a non-constant homogeneous Robin field
satisfying `ellipticMaternOp_robin_symm`, and the sensitivity-adjoint identity holds with strictly
positive $L^2(\Omega)$ energy. -/
theorem synthesis_contaminant_pde_adjoint_flow_nonvacuous :
    let n_ns : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ if x 0 = 0 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let D : MeasureTheory.GaussGreenBundle 2 := TauCeti.PDE.ballGaussGreenBundle 0 1
    let β := caseRobinBeta caseGamma caseDelta
    let w := robinDiskWitness caseGamma β
    (IsOpen casePhysicalDomain ∧ Bornology.IsBounded casePhysicalDomain ∧
      casePhysicalDomain.Nonempty ∧
      ∀ x ∈ frontier casePhysicalDomain,
        IsCaseBoundaryWallNormal x (n_ns x) ∧
          ⟪boundaryVelG1 x, n_ns x⟫_ℝ = 0 ∧ ⟪boundaryVelG2 x, n_ns x⟫_ℝ = 0) ∧
    (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ MeasureTheory.IsGaussGreenBoundaryDomain Ω D) ∧
    (ContDiff ℝ ∞ swirlingDiskVelocity ∧
      swirlingDiskVelocity (EuclideanSpace.single 0 1) ≠ 0 ∧
      (∀ x ∈ Ω, MeasureTheory.fderivDivergence swirlingDiskVelocity x = 0) ∧
      (∀ x ∈ frontier Ω, ⟪swirlingDiskVelocity x, D.outwardNormal x⟫_ℝ = 0)) ∧
    (w 0 ≠ w (EuclideanSpace.single 0 1) ∧
      (∫ x in Ω, w x * ellipticMaternOp caseGamma caseDelta w x) =
        ∫ x in Ω, ellipticMaternOp caseGamma caseDelta w x * w x) ∧
    ((∫ x in Ω, ((fun _ _ ↦ (6 : ℝ)) caseTerminalTime x) ^ 2) =
        ∫ x in Ω, (2 * (fun _ ↦ casePriorMean) x * (fun _ _ ↦ (6 : ℝ)) 0 x) *
          (fun _ ↦ (1 : ℝ)) x ∧
      0 < ∫ x in Ω, ((fun _ _ ↦ (6 : ℝ)) caseTerminalTime x) ^ 2) := by
  intro n_ns Ω D β w
  have hwall : ∀ x ∈ frontier casePhysicalDomain, IsCaseBoundaryWallNormal x (n_ns x) := by
    intro x _; dsimp only [n_ns]; rw [isCaseBoundaryWallNormal_iff]
    by_cases hx0 : x 0 = 0
    · exact Or.inl ⟨hx0, by simp [hx0]⟩
    · by_cases hx1 : x 0 = 1
      · refine Or.inr (Or.inl ⟨hx1, ?_⟩)
        simp [hx0]
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0, hx1⟩)))
  have hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D :=
    TauCeti.PDE.isGaussGreenBoundaryDomain_ball (by omega) 0 zero_lt_one
  have hsw := swirlingDiskVelocity_div_free_tangential
  have hrob := robinDiskWitness_satisfies_robin (γ := caseGamma)
    caseRobinBeta_caseGamma_caseDelta_pos.ne'
  have hadj := adjoint_jacobian_norm_sq_eq (Ω := Ω) (D := D) isOpen_ball isBounded_ball hGG
    (t := caseTerminalTime) (κ := caseDiffusivity) caseTerminalTime_pos.le
    (hsw.1.of_le (by norm_num)) (fun x _ ↦ hsw.2.2.1 x) hsw.2.2.2
    (m := fun _ ↦ casePriorMean) (m_hat := fun _ ↦ (1 : ℝ))
    (u_hat := fun _ _ ↦ (6 : ℝ)) (p := fun _ _ ↦ (6 : ℝ))
    contDiff_const contDiff_const (fun _ _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const)
    (fun _ _ _ _ ↦ by simp [advectionDiffusionOp_apply, deriv_const, gradient_const_eq_zero])
    (fun _ _ _ _ ↦ by simp [backwardAdjointOp_apply, deriv_const, gradient_const_eq_zero])
    (fun _ _ _ _ ↦ by simp [gradient_const_eq_zero])
    (fun _ _ _ _ ↦ by simp [gradient_const_eq_zero])
    (fun _ _ ↦ by norm_num [casePriorMean_def]) (fun _ _ ↦ rfl)
  have hpos_int : 0 < ∫ x in Ω, ((fun _ _ ↦ (6 : ℝ)) caseTerminalTime x) ^ 2 := by
    have hvol : 0 < volume.real Ω :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    simp only [setIntegral_const, smul_eq_mul]
    positivity
  refine ⟨⟨isOpen_casePhysicalDomain, isBounded_casePhysicalDomain, nonempty_casePhysicalDomain,
      fun x hx ↦ ⟨hwall x hx, inner_boundaryVelG1_wall_normal_eq_zero (hwall x hx),
        inner_boundaryVelG2_wall_normal_eq_zero (hwall x hx)⟩⟩,
    ⟨isOpen_ball, isBounded_ball, hGG⟩,
    ⟨hsw.1, hsw.2.1, fun x _ ↦ hsw.2.2.1 x, hsw.2.2.2⟩,
    ⟨hrob.2.1, ellipticMaternOp_robin_symm isBounded_ball hGG caseGamma caseDelta β
      (hrob.1.of_le (by norm_num)) (hrob.1.of_le (by norm_num)) hrob.2.2 hrob.2.2⟩,
    hadj, hpos_int⟩

end SynthesisContaminantPde

end Papers.arxiv_2601_05868

end
