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
public import Papers.arxiv_2605_29845.ConvergenceSteps
public import Papers.arxiv_2605_29845.ConvergenceDescent
public import Papers.arxiv_2605_29845.ConvergenceInitBall

/-!
# Convergence Analysis (Step IV and Theorem 1)

Formalizes Theorem 1(a)–(b) (almost sure convergence of objective values, consensus errors,
gradient norms, squared empirical-gradient norms, and accumulation points) from
`theorem1_on_init_ball` for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `theorem1_convergence`: full Theorem 1(a)–(b) convergence together with the summability bounds
  used in Remark 2 (`(917)`, `(921)`, `(925)`).
- `theorem1_part_a`: Theorem 1(a) (existence of $\lim_{t \to \infty} F(\bar{\theta}_t)$ and
  almost-sure consensus $\theta_t^i - \bar{\theta}_t \to 0$,
  $\psi_t^i - v_i \bar{\psi}_t \to 0$).
- `theorem1_part_b`: Theorem 1(b) ($\liminf_{t \to \infty} \|\nabla F(\bar{\theta}_t)\| = 0$,
  optimality of every accumulation point of $\{\bar{\theta}_t\}$, and
  $\lim_{t \to \infty} F(\theta_t^i) = F(\theta^*)$ a.s.).

## Source correspondence

- `...tex`: Theorem 1 (`theorem 1`) and Appendix Step IV
  (`step3_conculsion`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

section Step3AndTheorem1

/-- **Theorem 1 (Full convergence and summability bounds)**: Under Assumptions 1–4 and
positivity of the normalized left Perron eigenvector (`HasPositiveLeftEigenvector R`),
Algorithm 1 satisfies almost surely:
1. $F(\bar{\theta}_t) \to F(\theta^*)$, and for every agent $i$,
   $\|\theta_t^i - \bar{\theta}_t\| \to 0$, $\|\psi_t^i - v_i \bar{\psi}_t\| \to 0$, and
   $F(\theta_t^i) \to F(\theta^*)$;
2. the consensus errors $\|\theta_t^i - \bar{\theta}_t\|^2$ and
   $\|\psi_t^i - v_i \bar{\psi}_t\|^2$ are summable, and both
   $\sum_t \lambda_t \|\nabla F(\bar{\theta}_t)\|^2 < \infty$ and
   $\sum_t \lambda_t \|\bar{g}_t\|^2 < \infty$;
3. $\liminf_{t \to \infty} \|\nabla F(\bar{\theta}_t)\| = 0$ and every accumulation point of
   $\{\bar{\theta}_t\}$ is a global minimizer of $F$. -/
theorem theorem1_convergence {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    let u := leftPerronVec R C hRC
    let v := rightPerronVec R C hRC
    let barθ := fun t ω ↦ agentAvgTheta u (fun j ↦ θ t j ω)
    let barψ := fun t ω ↦ agentAvgPsi (fun j ↦ ψ t j ω)
    let gbar := fun t ω ↦ ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
      onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ t i ω)
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar))) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Summable (fun t ↦ ‖θ t i ω - barθ t ω‖ ^ 2) ∧
        Tendsto (fun t ↦ ‖θ t i ω - barθ t ω‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Summable (fun t ↦ ‖ψ t i ω - v i • barψ t ω‖ ^ 2) ∧
        Tendsto (fun t ↦ ‖ψ t i ω - v i • barψ t ω‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ algoStepSize lam0 nu t * ‖gbar t ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop = 0) ∧
      (∀ᵐ ω ∂μ, ∀ θ_hat : EuclideanSpace ℝ (Fin d),
        MapClusterPt θ_hat atTop (fun t ↦ barθ t ω) → IsMinOn F Set.univ θ_hat) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m, Tendsto (fun t ↦ F (θ t i ω)) atTop (𝓝 (F θStar))) := by
  intro u v barθ barψ gbar
  have hm_pos : 0 < m := hRC.pos_card
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨hMin, hConv, hBdd⟩ := hasOptimalAndBoundedLevelSets_iff.mp hAssump1
  obtain ⟨_, hL, hgradF_at, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hasBoundedVarianceLipschitzGrad_iff.mp hAssump2
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  obtain ⟨hlam0, _, _, _, _, _, _⟩ := isValidAlgoParams_iff.mp hParams
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z ↦
    (hgradF_at z).differentiableAt.continuousAt
  have hgradF_cont : Continuous gradF := Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε / L, div_pos hε hL, fun z' hz' ↦ by
      rw [dist_eq_norm] at hz' ⊢
      exact (norm_gradF_sub_le hm_pos hAssump2 z' z).trans_lt
        ((mul_lt_mul_of_pos_left hz' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))⟩
  have hae_K : ∀ᵐ ω ∂μ, ∀ K : ℕ,
      ((∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))) →
        (∃ c ≥ 0, Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar + c))) ∧
          Summable (fun t ↦ algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2) ∧
          Summable (fun t ↦ algoStepSize lam0 nu t * ‖gbar t ω‖ ^ 2) :=
    ae_all_iff.mpr fun K ↦ theorem1_on_init_ball hAssump1 hAssump2 hAssump3 hRC hPos hParams hProc
      hθ0_int hψ0_int K
  obtain ⟨_, _, hstep1⟩ := step1_psi_consensus_tendsto_zero hRC hProc hParams hAssump3 hψ0_int
  obtain ⟨_, _, hstep2⟩ := step2_theta_consensus_tendsto_zero hRC hPos hProc hParams hAssump3
    hθ0_int hψ0_int
  have hae_all : ∀ᵐ ω ∂μ,
      (∃ c ≥ 0, Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar + c))) ∧
      Summable (fun t ↦ algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2) ∧
      Summable (fun t ↦ algoStepSize lam0 nu t * ‖gbar t ω‖ ^ 2) ∧
      (∀ i : Fin m, Summable (fun t ↦ ‖θ t i ω - barθ t ω‖ ^ 2) ∧
        Tendsto (fun t ↦ ‖θ t i ω - barθ t ω‖) atTop (𝓝 0)) := by
    filter_upwards [hae_K, hstep2] with ω hKω h2ω
    let M₀ : ℝ := max
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖θ 0 i ω‖)
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖ψ 0 i ω‖)
    obtain ⟨K, hKM⟩ := exists_nat_ge M₀
    have hinitK : (∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ)) :=
      ⟨fun i ↦ ((Finset.le_sup' (fun j : Fin m ↦ ‖θ 0 j ω‖) (Finset.mem_univ i)).trans
          (le_max_left _ _)).trans hKM,
        fun i ↦ ((Finset.le_sup' (fun j : Fin m ↦ ‖ψ 0 j ω‖) (Finset.mem_univ i)).trans
          (le_max_right _ _)).trans hKM⟩
    obtain ⟨h1, h2, h3⟩ := hKω K hinitK
    exact ⟨h1, h2, h3, h2ω⟩
  have hns_lam : ¬ Summable (algoStepSize lam0 nu) := hParams.not_summable_algoStepSize
  have hcore : ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar)) ∧
      Summable (fun t ↦ algoStepSize lam0 nu t * ‖gradF (barθ t ω)‖ ^ 2) ∧
      Summable (fun t ↦ algoStepSize lam0 nu t * ‖gbar t ω‖ ^ 2) ∧
      Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop = 0 ∧
      (∀ θ_hat : EuclideanSpace ℝ (Fin d),
        MapClusterPt θ_hat atTop (fun t ↦ barθ t ω) → IsMinOn F Set.univ θ_hat) ∧
      (∀ i : Fin m, Tendsto (fun t ↦ F (θ t i ω)) atTop (𝓝 (F θStar))) := by
    filter_upwards [hae_all] with ω ⟨⟨c, _, hF_lim⟩, hgrad_sum, hgbar_sum, hθ_cons⟩
    have hfreq_small : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ t ≥ N, ‖gradF (barθ t ω)‖ < ε := by
      intro N ε hε
      by_contra hnone
      push Not at hnone
      have hdom : ∀ k : ℕ, ε ^ 2 * algoStepSize lam0 nu (k + N) ≤
          algoStepSize lam0 nu (k + N) * ‖gradF (barθ (k + N) ω)‖ ^ 2 := fun k ↦ by
        have hlam_nn : 0 ≤ algoStepSize lam0 nu (k + N) := by rw [algoStepSize_apply]; positivity
        have hsq : ε ^ 2 ≤ ‖gradF (barθ (k + N) ω)‖ ^ 2 :=
          pow_le_pow_left₀ hε.le (hnone (k + N) (Nat.le_add_left N k)) 2
        calc ε ^ 2 * algoStepSize lam0 nu (k + N)
            = algoStepSize lam0 nu (k + N) * ε ^ 2 := mul_comm _ _
          _ ≤ algoStepSize lam0 nu (k + N) * ‖gradF (barθ (k + N) ω)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hlam_nn
      have htail : Summable (fun k ↦ ε ^ 2 * algoStepSize lam0 nu (k + N)) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg ε) (by
          rw [algoStepSize_apply]; positivity)) hdom ((summable_nat_add_iff N).mpr hgrad_sum)
      exact hns_lam ((summable_nat_add_iff N).mp
        ((summable_mul_left_iff (pow_pos hε 2).ne').mp htail))
    have hliminf_eq : Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop = 0 := by
      have hge0 : 0 ≤ Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop := by
        refine Filter.le_liminf_of_le ?_ (Eventually.of_forall fun t ↦ norm_nonneg _)
        exact Filter.isCoboundedUnder_ge_of_le atTop fun t ↦
          norm_gradF_le_dl hm_pos hAssump2 hAssump3 (barθ t ω)
      have hle0 : Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine Filter.liminf_le_of_frequently_le ?_
          (Filter.isBoundedUnder_of ⟨0, fun t ↦ norm_nonneg _⟩)
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨t, htN, hlt⟩ := hfreq_small N ε hε
        exact ⟨t, htN, hlt.le⟩
      exact le_antisymm hle0 hge0
    let chooseStep : ℕ → ℕ := Nat.rec
      (Classical.choose (hfreq_small 0 1 one_pos))
      (fun k prev ↦ Classical.choose (hfreq_small (prev + 1) (1 / ((k : ℝ) + 2))
        (by positivity)))
    have hchoose_spec : ∀ k : ℕ, ‖gradF (barθ (chooseStep k) ω)‖ < 1 / ((k : ℝ) + 1) := by
      intro k; cases k with
      | zero =>
        simpa [chooseStep] using (Classical.choose_spec (hfreq_small 0 1 one_pos)).2
      | succ k =>
        have hs := (Classical.choose_spec
          (hfreq_small (chooseStep k + 1) (1 / ((k : ℝ) + 2)) (by positivity))).2
        have hcast : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
        simpa [chooseStep, Nat.cast_succ, hcast] using hs
    have hchoose_mono : StrictMono chooseStep := strictMono_nat_of_lt_succ fun k ↦ by
      have hge := (Classical.choose_spec
        (hfreq_small (chooseStep k + 1) (1 / ((k : ℝ) + 2)) (by positivity))).1
      dsimp only [chooseStep]
      exact Nat.lt_of_succ_le hge
    have hchoose_grad0 : Tendsto (fun k ↦ gradF (barθ (chooseStep k) ω)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hchoose_spec k).le)
    obtain ⟨B, hB⟩ := hF_lim.bddAbove_range
    obtain ⟨R_bdd, hR_bdd⟩ := (hBdd B).subset_closedBall 0
    have hin_ball : ∀ k : ℕ,
        barθ (chooseStep k) ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_bdd :=
      fun k ↦ hR_bdd (hB ⟨chooseStep k, rfl⟩)
    obtain ⟨θ_sub, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R_bdd).tendsto_subseq hin_ball
    have hgrad_sub : gradF θ_sub = 0 := by
      have h1 := (hgradF_cont.continuousAt.tendsto).comp hφ_lim
      have h2 := hchoose_grad0.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hMin_sub : IsMinOn F Set.univ θ_sub :=
      isMinOn_of_convexOn_gradF_eq_zero hConv (hgradF_at θ_sub) hgrad_sub
    have hF_sub_eq : F θ_sub = F θStar :=
      le_antisymm (hMin_sub (Set.mem_univ θStar)) (hMin (Set.mem_univ θ_sub))
    have hc_eq : F θStar + c = F θStar := by
      have h1 := ((hF_cont.continuousAt.tendsto).comp hφ_lim).trans_eq (by rw [hF_sub_eq])
      have h2 := hF_lim.comp ((hchoose_mono.comp hφ_mono).tendsto_atTop)
      exact tendsto_nhds_unique h2 h1
    have hF_star : Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 (F θStar)) := by
      simpa only [hc_eq] using hF_lim
    have hacc_min : ∀ θ_hat : EuclideanSpace ℝ (Fin d),
        MapClusterPt θ_hat atTop (fun t ↦ barθ t ω) → IsMinOn F Set.univ θ_hat := by
      intro θ_hat hcp y _
      have hcp_F : ClusterPt (F θ_hat) (Filter.map (fun t ↦ F (barθ t ω)) atTop) := by
        simpa only [Filter.map_map, Function.comp_def] using
          (ClusterPt.map (H := hcp) hF_cont.continuousAt Filter.tendsto_map)
      have hcp_nhds : ClusterPt (F θ_hat) (𝓝 (F θStar)) := hcp_F.mono hF_star
      have hne : (𝓝 (F θ_hat) ⊓ 𝓝 (F θStar)).NeBot := hcp_nhds.neBot
      have heq_val : F θ_hat = F θStar :=
        tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left)
          (tendsto_id.mono_left inf_le_right)
      rw [heq_val]
      exact hMin (Set.mem_univ y)
    have hF_agents : ∀ i : Fin m, Tendsto (fun t ↦ F (θ t i ω)) atTop (𝓝 (F θStar)) := by
      intro i
      have hdiff0 : Tendsto (fun t ↦ F (θ t i ω) - F (barθ t ω)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim_rhs : Tendsto (fun t ↦ d_l * ‖θ t i ω - barθ t ω‖ +
            (L / 2) * ‖θ t i ω - barθ t ω‖ ^ 2) atTop (𝓝 0) := by
          simpa only [mul_zero, sq, add_zero] using
            ((hθ_cons i).2.const_mul d_l).add (((hθ_cons i).2.pow 2).const_mul (L / 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
          (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        simpa [Real.norm_eq_abs] using
          abs_sub_objective_le hm_pos hAssump2 hAssump3 (barθ t ω) (θ t i ω)
      simpa using hF_star.add hdiff0
    exact ⟨hF_star, hgrad_sum, hgbar_sum, hliminf_eq, hacc_min, hF_agents⟩
  refine ⟨hcore.mono fun ω h ↦ h.1, hstep2, hstep1,
    hcore.mono fun ω h ↦ h.2.1, hcore.mono fun ω h ↦ h.2.2.1,
    hcore.mono fun ω h ↦ h.2.2.2.1, hcore.mono fun ω h ↦ h.2.2.2.2.1,
    hcore.mono fun ω h ↦ h.2.2.2.2.2⟩

/-- **Theorem 1(a)**: Almost surely, $\lim_{t \to \infty} F(\bar{\theta}_t)$ exists and
$\lim_{t \to \infty} \|\theta_t^i - \bar{\theta}_t\| =
\lim_{t \to \infty} \|\psi_t^i - v_i \bar{\psi}_t\| = 0$ for every agent $i \in [m]$. -/
theorem theorem1_part_a {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    let u := leftPerronVec R C hRC
    let v := rightPerronVec R C hRC
    let barθ := fun t ω ↦ agentAvgTheta u (fun j ↦ θ t j ω)
    let barψ := fun t ω ↦ agentAvgPsi (fun j ↦ ψ t j ω)
    (∀ᵐ ω ∂μ, ∃ L_F : ℝ, Tendsto (fun t ↦ F (barθ t ω)) atTop (𝓝 L_F)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Tendsto (fun t ↦ ‖θ t i ω - barθ t ω‖) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m,
        Tendsto (fun t ↦ ‖ψ t i ω - v i • barψ t ω‖) atTop (𝓝 0)) := by
  obtain ⟨hF, hθ, hψ, _, _, _, _, _⟩ := theorem1_convergence
    hAssump1 hAssump2 hAssump3 hRC hPos hParams hProc hθ0_int hψ0_int
  exact ⟨hF.mono fun _ h ↦ ⟨F θStar, h⟩, hθ.mono fun _ h i ↦ (h i).2,
    hψ.mono fun _ h i ↦ (h i).2⟩

/-- **Theorem 1(b)**: Almost surely, $\liminf_{t \to \infty} \|\nabla F(\bar{\theta}_t)\| = 0$,
every accumulation point of $\{\bar{\theta}_t\}$ is an optimal solution to `(1)`, and
$\lim_{t \to \infty} F(\theta_t^i) = F(\theta^*)$ for every agent $i \in [m]$. -/
theorem theorem1_part_b {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hθ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖θ 0 i ω‖ ^ 2) μ)
    (hψ0_int : ∀ i : Fin m, Integrable (fun ω ↦ ‖ψ 0 i ω‖ ^ 2) μ) :
    let u := leftPerronVec R C hRC
    let barθ := fun t ω ↦ agentAvgTheta u (fun j ↦ θ t j ω)
    (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖gradF (barθ t ω)‖) atTop = 0) ∧
      (∀ᵐ ω ∂μ, ∀ θ_hat : EuclideanSpace ℝ (Fin d),
        MapClusterPt θ_hat atTop (fun t ↦ barθ t ω) → IsMinOn F Set.univ θ_hat) ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin m, Tendsto (fun t ↦ F (θ t i ω)) atTop (𝓝 (F θStar))) := by
  obtain ⟨_, _, _, _, _, hli, hacc, hFa⟩ := theorem1_convergence
    hAssump1 hAssump2 hAssump3 hRC hPos hParams hProc hθ0_int hψ0_int
  exact ⟨hli, hacc, hFa⟩

end Step3AndTheorem1

end

end Papers.arxiv_2605_29845
