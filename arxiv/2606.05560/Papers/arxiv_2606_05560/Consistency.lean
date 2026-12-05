module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05560.PathProperties
public import Papers.arxiv_2606_05560.SimulationModels
public import Papers.arxiv_2606_05560.UniformConvergence

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Consistency of the Minimum Wasserstein Estimator and Concrete Model Realizations

Formalization of Theorem 2 (`\label{thm:consistency}`, Section 4.2, proof in
`\label{apx:proof_consistency}`, Appendix C.6) of Takuo Matsubara, Peiwen Jiang,
Minh-Ngoc Tran, and Wilson Ye Chen, *Wasserstein Exponential Smoothing for Distributional Time
Series Forecasting* (`arXiv:2606.05560v2`), together with existence of Minimum Wasserstein
Estimators on compact subsets of $[0, 1]$ and concrete joint realizations on the i.i.d. Gaussian
shift and random sine benchmark models.

## Main declarations

* `Papers.arxiv_2606_05560.wesLimitLoss_strict_min`: unique strict minimization of
  $L_\infty(\theta) = \frac{C_\infty}{\theta(2 - \theta)}(\theta - \theta_*)^2 + C_\infty$ at
  $\theta = \theta_* \in (0, 1)$ whenever $C_\infty > 0$.
* `Papers.arxiv_2606_05560.continuousOn_quantileLp_wesFilter`,
  `Papers.arxiv_2606_05560.continuousOn_wesPredictiveLoss`, and
  `Papers.arxiv_2606_05560.exists_isMinimumWassersteinEstimatorOn`: continuity of $\theta \mapsto
  L_T(\theta, \omega)$ on $[0, 1]$ and existence of Minimum Wasserstein Estimators on any nonempty
  compact subset $K \subseteq [0, 1]$.
* `WesStandingAssumption.tendstoInMeasure_of_isMinimumWassersteinEstimatorOn` and
  `WesStandingAssumption.tendstoInMeasure_isMinimumWassersteinEstimator`
  (in `Papers.arxiv_2606_05560`):
  consistency in probability $\hat{\theta}_T \overset{p}{\longrightarrow} \theta_*$ of the Minimum
  Wasserstein Estimator (`\label{thm:consistency}`).
* `Papers.arxiv_2606_05560.stdShift_uniformConvergence_and_consistency` and
  `Papers.arxiv_2606_05560.simSine_uniformConvergence_and_consistency`: concrete joint witnesses
  satisfying `WesStandingAssumption`, atomlessness, strictly positive Cesàro variance limit
  $C_\infty > 0$, uniform convergence in probability, MWE existence, and consistency on
  `stdShiftMeasure` and `simSineMeasure`.

## Source correspondence

From `{main.tex,appendix.tex}` (`arXiv:2606.05560v2`):

* Section 4.2, Appendix C.6 (`\label{thm:consistency}`,
  `\label{apx:proof_consistency}`):
  `Papers.arxiv_2606_05560.wesLimitLoss_strict_min`,
  `WesStandingAssumption.tendstoInMeasure_of_isMinimumWassersteinEstimatorOn`,
  `WesStandingAssumption.tendstoInMeasure_isMinimumWassersteinEstimator`.
* Section 3.3, Section 4.2 (`\label{def:minimum_Wasserstein_estimator}`):
  `Papers.arxiv_2606_05560.continuousOn_wesPredictiveLoss`,
  `Papers.arxiv_2606_05560.exists_isMinimumWassersteinEstimatorOn`.
* Section 5, Appendix D.1 (`\label{sec:simulation}`,
  `\label{apx:simulation_maps}`):
  `Papers.arxiv_2606_05560.stdShift_uniformConvergence_and_consistency`,
  `Papers.arxiv_2606_05560.simSineVariance`,
  `Papers.arxiv_2606_05560.simSineVariance_ge`,
  `Papers.arxiv_2606_05560.simSine_uniformConvergence_and_consistency`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_05560

/-! ### 1. Strict Identification and Continuity / Existence of the MWE -/

/-- Strict identification of $\theta_* \in (0, 1)$ by the limiting predictive loss
$L_\infty(\theta) = \frac{C_\infty}{\theta(2 - \theta)}(\theta - \theta_*)^2 + C_\infty$ whenever
$C_\infty > 0$ (`appendix.tex:965`). -/
theorem wesLimitLoss_strict_min {C_inf : ℝ} (hC : 0 < C_inf)
    {θ_star : ℝ} (hθ_star0 : 0 < θ_star) (hθ_star1 : θ_star < 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hne : θ ≠ θ_star) :
    wesLimitLoss C_inf θ_star θ_star < wesLimitLoss C_inf θ_star θ := by
  rw [wesLimitLoss_def, wesLimitLoss_def, sub_self, sq, mul_zero, mul_zero, zero_add]
  have hden : 0 < θ * (2 - θ) := by nlinarith
  have hsq : 0 < (θ - θ_star) ^ 2 := sq_pos_iff.2 (sub_ne_zero.2 hne)
  exact lt_add_of_pos_left C_inf (mul_pos (div_pos hC hden) hsq)

/-- Continuity on $[0, 1]$ of the $L^2((0, 1))$ quantile curve
`θ ↦ quantileLp (wesFilter μ₀_theta θ ν t)` of the WES filter. -/
theorem continuousOn_quantileLp_wesFilter (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    ContinuousOn
      (fun θ : ℝ ↦ TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ ν t))
      (Icc (0 : ℝ) 1) := by
  induction t with
  | zero =>
      simpa using (continuousOn_const : ContinuousOn
        (fun _ : ℝ ↦ TauCeti.WassersteinSpace.quantileLp μ₀_theta) (Icc (0 : ℝ) 1))
  | succ t ih =>
      have hstep : ContinuousOn (fun θ : ℝ ↦
          (1 - θ) • TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ ν t) +
            θ • TauCeti.WassersteinSpace.quantileLp (ν (t + 1))) (Icc (0 : ℝ) 1) :=
        ((continuousOn_const.sub continuousOn_id).smul ih).add
          (continuousOn_id.smul continuousOn_const)
      refine hstep.congr fun θ hθ ↦ ?_
      rw [wesFilter_succ, MeasureTheory.quantileLp_wassersteinInterp _ _ hθ]

/-- Continuity on $[0, 1]$ of the empirical one-step-ahead predictive Wasserstein loss
`θ ↦ wesPredictiveLoss μ₀_theta ν θ T ω`. -/
theorem continuousOn_wesPredictiveLoss {Ω : Type*} (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (T : ℕ) (ω : Ω) :
    ContinuousOn (fun θ : ℝ ↦ wesPredictiveLoss μ₀_theta ν θ T ω) (Icc (0 : ℝ) 1) := by
  by_cases hT : T = 0
  · subst hT
    have hz : (fun θ : ℝ ↦ wesPredictiveLoss μ₀_theta ν θ 0 ω) = fun _ ↦ 0 :=
      funext fun θ ↦ wesPredictiveLoss_zero _ _ θ ω
    rw [hz]
    exact continuousOn_const
  · have hpos : 0 < T := Nat.pos_of_ne_zero hT
    have hnorm2 : Continuous (fun f : QuantileL2 ↦ ‖f‖ ^ 2) := continuous_norm.pow 2
    have hterm : ∀ t : ℕ, ContinuousOn (fun θ : ℝ ↦
        ‖TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) -
          TauCeti.WassersteinSpace.quantileLp (ν (t + 1) ω)‖ ^ 2) (Icc (0 : ℝ) 1) := fun t ↦
      hnorm2.comp_continuousOn
        ((continuousOn_quantileLp_wesFilter μ₀_theta (fun k ↦ ν k ω) t).sub continuousOn_const)
    have hfin : ∀ s : Finset ℕ, ContinuousOn (fun θ : ℝ ↦ ∑ t ∈ s,
        ‖TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) -
          TauCeti.WassersteinSpace.quantileLp (ν (t + 1) ω)‖ ^ 2) (Icc (0 : ℝ) 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert t s hts ih =>
          exact ((hterm t).add ih).congr fun θ _ ↦ Finset.sum_insert hts
    have hsum : ContinuousOn (fun θ : ℝ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ‖TauCeti.WassersteinSpace.quantileLp (wesFilter μ₀_theta θ (fun k ↦ ν k ω) t) -
          TauCeti.WassersteinSpace.quantileLp (ν (t + 1) ω)‖ ^ 2) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hfin (Finset.range T))
    refine hsum.congr fun θ _ ↦ ?_
    exact wesPredictiveLoss_eq_sum_norm_sq μ₀_theta ν θ hpos ω

/-- Existence of a Minimum Wasserstein Estimator over any nonempty compact subset
`K ⊆ [0, 1]` at every horizon `T`. -/
theorem exists_isMinimumWassersteinEstimatorOn {Ω : Type*}
    (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty) (hK_sub : K ⊆ Icc (0 : ℝ) 1)
    (T : ℕ) :
    ∃ θ_hat : Ω → ℝ, IsMinimumWassersteinEstimatorOn μ₀_theta ν K T θ_hat := by
  have hmin : ∀ ω : Ω, ∃ θ₀ ∈ K,
      ∀ θ ∈ K, wesPredictiveLoss μ₀_theta ν θ₀ T ω ≤
        wesPredictiveLoss μ₀_theta ν θ T ω := fun ω ↦
    hK.exists_isMinOn hK_ne ((continuousOn_wesPredictiveLoss μ₀_theta ν T ω).mono hK_sub)
  choose θ_hat hmem hle using hmin
  exact ⟨θ_hat, (isMinimumWassersteinEstimatorOn_iff _ _ _ _ _).2 fun ω ↦ ⟨hmem ω, hle ω⟩⟩

/-! ### 2. Consistency of the Minimum Wasserstein Estimator
(`\label{thm:consistency}`, `main.tex:579-582`) -/

/-- **Consistency of Restricted Minimum Wasserstein Estimators (`\label{thm:consistency}`)**:
on any compact subset $K \subseteq (0, 1)$ containing $\theta_*$, under `WesStandingAssumption` and
a strictly positive Cesàro variance limit $C_\infty > 0$, any estimator sequence $\hat{\theta}_T$
minimizing $L_T(\cdot, \omega)$ on $K$ for all sufficiently large $T$ converges in probability to
$\theta_*$. -/
theorem WesStandingAssumption.tendstoInMeasure_of_isMinimumWassersteinEstimatorOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star0 : 0 < θ_star)
    (hθ_star1 : θ_star < 1) (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    {C_inf : ℝ} (hC : 0 < C_inf)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf))
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (0 : ℝ) 1) (hθ_starK : θ_star ∈ K)
    {θ_hat : ℕ → Ω → ℝ}
    (h_est : ∀ᶠ T in atTop,
      IsMinimumWassersteinEstimatorOn μ₀_theta (wesObservable E θ_star μ₀) K T (θ_hat T)) :
    TendstoInMeasure P θ_hat atTop (fun _ ↦ θ_star) := by
  have := hE.isProbabilityMeasure
  have hθ_star_icc : θ_star ∈ Icc (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1.le⟩
  obtain ⟨U, _, hU_bound, hU_tend⟩ :=
    hE.exists_uniform_envelope_wesPredictiveLoss
      hθ_star_icc μ₀ μ₀_theta hcesaro hK hK_sub
  have h_inK : Tendsto (fun T ↦ P.real {ω | θ_hat T ω ∉ K}) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (h_est.mono fun T hT ↦ ?_)
    have hempty : {ω | θ_hat T ω ∉ K} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ((isMinimumWassersteinEstimatorOn_iff _ _ _ _ _).1 hT ω).1
    dsimp only
    rw [hempty, measureReal_empty]
  have h_min : ∀ᶠ T in atTop, ∀ ω, θ_hat T ω ∈ K →
      wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) (θ_hat T ω) T ω ≤
        wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ_star T ω + (0 : ℝ) :=
    h_est.mono fun T hT ω _ ↦ by
      rw [add_zero]
      exact ((isMinimumWassersteinEstimatorOn_iff _ _ _ _ _).1 hT ω).2 θ_star hθ_starK
  exact ProbabilityTheory.tendstoInMeasure_argmin_of_isCompact P hK hθ_starK
    (continuousOn_wesLimitLoss C_inf θ_star hK_sub)
    (fun θ hθ hne ↦ wesLimitLoss_strict_min hC hθ_star0 hθ_star1 (hK_sub hθ).1 (hK_sub hθ).2 hne)
    hU_bound hU_tend h_inK
    (ProbabilityTheory.tendstoInMeasure_const_of_tendsto P tendsto_const_nhds) h_min

/-- **Consistency of the Minimum Wasserstein Estimator (`\label{thm:consistency}`,
`main.tex:579-582`, proof in `appendix.tex:956-971`)**:
under `WesStandingAssumption` and existence of a strictly positive Cesàro variance limit
$C_\infty = \lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \sigma_t^2 > 0$, if $\hat{\theta}_T$ is
a Minimum Wasserstein Estimator over $(0, 1)$ for sufficiently large $T$ and there exists a compact
subset $K \subseteq (0, 1)$ containing $\theta_*$ and eventually containing $\hat{\theta}_T(\omega)$
with probability tending to $1$ (in particular, $\hat{\theta}_T(\omega) \in K$ for all $\omega$ and
large $T$), then $\hat{\theta}_T \overset{p}{\longrightarrow} \theta_*$. -/
theorem WesStandingAssumption.tendstoInMeasure_isMinimumWassersteinEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star0 : 0 < θ_star)
    (hθ_star1 : θ_star < 1) (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    {C_inf : ℝ} (hC : 0 < C_inf)
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf))
    {θ_hat : ℕ → Ω → ℝ}
    (h_est : ∀ᶠ T in atTop,
      IsMinimumWassersteinEstimator μ₀_theta (wesObservable E θ_star μ₀) T (θ_hat T))
    (h_compact : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0 : ℝ) 1 ∧ θ_star ∈ K ∧
      Tendsto (fun T ↦ P.real {ω | θ_hat T ω ∉ K}) atTop (nhds 0)) :
    TendstoInMeasure P θ_hat atTop (fun _ ↦ θ_star) := by
  have := hE.isProbabilityMeasure
  obtain ⟨K, hK, hK_sub, hθ_starK, h_inK⟩ := h_compact
  have hθ_star_icc : θ_star ∈ Icc (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1.le⟩
  obtain ⟨U, _, hU_bound, hU_tend⟩ :=
    hE.exists_uniform_envelope_wesPredictiveLoss
      hθ_star_icc μ₀ μ₀_theta hcesaro hK hK_sub
  have h_min : ∀ᶠ T in atTop, ∀ ω, θ_hat T ω ∈ K →
      wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) (θ_hat T ω) T ω ≤
        wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ_star T ω + (0 : ℝ) :=
    h_est.mono fun T hT ω _ ↦ by
      rw [add_zero]
      exact ((isMinimumWassersteinEstimator_iff _ _ _ _).1 hT ω).2 θ_star ⟨hθ_star0, hθ_star1⟩
  exact ProbabilityTheory.tendstoInMeasure_argmin_of_isCompact P hK hθ_starK
    (continuousOn_wesLimitLoss C_inf θ_star hK_sub)
    (fun θ hθ hne ↦ wesLimitLoss_strict_min hC hθ_star0 hθ_star1 (hK_sub hθ).1 (hK_sub hθ).2 hne)
    hU_bound hU_tend h_inK
    (ProbabilityTheory.tendstoInMeasure_const_of_tendsto P tendsto_const_nhds) h_min

/-! ### 3. Joint Non-Vacuity Witnesses on the Shift and Sine Simulation Models -/

/-- Exact constant spatial residual variance $\sigma_{\mathrm{Sine}}^2 =
\frac{(3/10)^2}{2\pi^2} \mathbb{E}[\sum_{j=1}^3 W_j^2]$ of the random sine benchmark
($k = 3$, $a = 3 / 10$). -/
def simSineVariance : ℝ :=
  ((3 / 10 : ℝ) ^ 2 / (2 * Real.pi ^ 2)) *
    ∫ w : Fin 3 → ℝ, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3

/-- Strictly positive lower bound `3 / (200 * π^2) ≤ simSineVariance` via Cauchy–Schwarz on the
$3$-simplex. -/
theorem simSineVariance_ge : 3 / (200 * Real.pi ^ 2) ≤ simSineVariance := by
  have hmeas : AEStronglyMeasurable (fun w : Fin 3 → ℝ ↦ ∑ j : Fin 3, w j ^ 2)
      (normalizedUniformSimplexMeasure 3) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).pow_const 2).aestronglyMeasurable
  have hint : Integrable (fun w : Fin 3 → ℝ ↦ ∑ j : Fin 3, w j ^ 2)
      (normalizedUniformSimplexMeasure 3) := by
    refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [ae_simplex_normalizedUniformSimplexMeasure 3] with w ⟨hw0, hw1⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j))]
    exact sum_sq_le_one_of_simplex hw0 hw1
  have hlow : ∀ᵐ w ∂normalizedUniformSimplexMeasure 3,
      (1 / 3 : ℝ) ≤ ∑ j : Fin 3, w j ^ 2 := by
    filter_upwards [ae_simplex_normalizedUniformSimplexMeasure 3] with w ⟨_, hw1⟩
    simp only [Fin.sum_univ_three] at hw1 ⊢
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 1 - w 2), sq_nonneg (w 2 - w 0)]
  have hint_ge : (1 / 3 : ℝ) ≤
      ∫ w : Fin 3 → ℝ, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3 := by
    calc (1 / 3 : ℝ) = ∫ _, (1 / 3 : ℝ) ∂normalizedUniformSimplexMeasure 3 := by simp
      _ ≤ ∫ w : Fin 3 → ℝ, (∑ j : Fin 3, w j ^ 2) ∂normalizedUniformSimplexMeasure 3 :=
          integral_mono_ae (integrable_const _) hint hlow
  unfold simSineVariance
  have h1 : 3 / (200 * Real.pi ^ 2) = ((3 / 10 : ℝ) ^ 2 / (2 * Real.pi ^ 2)) * (1 / 3) := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left hint_ge (by positivity)

/-- Joint concrete instantiation of all hypotheses and conclusions of Fréchet-mean stationarity,
Monge transport, uniform convergence in probability, MWE existence, and MWE consistency on the
i.i.d. unit-variance Gaussian shift model (`stdShiftMeasure`, `stdShiftMaps`) with
$\mu_0 = \mu_0^\theta = \mathrm{Normal}(0, 1)$, $\theta_* = 1 / 2$, and $K = [1 / 4, 3 / 4]$. -/
theorem stdShift_uniformConvergence_and_consistency :
    let hE := stdShiftStandingAssumption
    let μ₀ := stdNormalWasserstein
    let θ_star : ℝ := 1 / 2
    let K : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
    (∀ t ω, NullSingletonClass
        ((wesPredictor stdShiftMaps θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      (∀ {θ : ℝ}, θ ∈ K → ∀ t ω, NullSingletonClass
        ((wesFilter μ₀ θ (fun s ↦ wesObservable stdShiftMaps θ_star μ₀ s ω) t :
          ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      (∀ t, 1 ≤ t → IsWesFrechetMean stdShiftMeasure (wesObservable stdShiftMaps θ_star μ₀ t) μ₀) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
        atTop (nhds (1 : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → Tendsto (fun T : ℕ ↦
        stdShiftMeasure.real {ω | ∃ θ ∈ K,
          ε ≤ |wesPredictiveLoss μ₀ (wesObservable stdShiftMaps θ_star μ₀) θ T ω -
            wesLimitLoss 1 θ_star θ|}) atTop (nhds 0)) ∧
      ∃ θ_hat : ℕ → (ℕ → ℝ) → ℝ,
        (∀ T, IsMinimumWassersteinEstimatorOn μ₀ (wesObservable stdShiftMaps θ_star μ₀)
          K T (θ_hat T)) ∧
        TendstoInMeasure stdShiftMeasure θ_hat atTop (fun _ ↦ θ_star) := by
  have := stdShiftStandingAssumption.isProbabilityMeasure
  let μ₀ := stdNormalWasserstein
  let θ_star : ℝ := 1 / 2
  let K : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  have hθ_star0 : (0 : ℝ) < θ_star := by norm_num
  have hθ_star1 : θ_star < 1 := by norm_num
  have hθ_icc : θ_star ∈ Icc (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1.le⟩
  have hθ_ico : θ_star ∈ Ico (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1⟩
  have hK : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨θ_star, by norm_num, by norm_num⟩
  have hK_sub : K ⊆ Ioo (0 : ℝ) 1 := fun θ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hK_icc : K ⊆ Icc (0 : ℝ) 1 := fun θ hθ ↦ Ioo_subset_Icc_self (hK_sub hθ)
  have hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ i ∈ Finset.Icc 1 T, stdShiftStandingAssumption.σ i ^ 2) atTop (nhds (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [stdShiftStandingAssumption_σ, one_pow, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    field_simp [hT0]
  have h_est : ∀ T, ∃ θ_T : (ℕ → ℝ) → ℝ,
      IsMinimumWassersteinEstimatorOn μ₀ (wesObservable stdShiftMaps θ_star μ₀) K T θ_T :=
    fun T ↦ exists_isMinimumWassersteinEstimatorOn μ₀
      (wesObservable stdShiftMaps θ_star μ₀) hK hK_ne hK_icc T
  choose θ_hat hθ_hat using h_est
  refine ⟨?_, ?_, ?_, hcesaro, ?_, θ_hat, hθ_hat, ?_⟩
  · exact fun t ω ↦ nullSingletonClass_wesPredictor stdShiftMaps hθ_ico μ₀
      nullSingletonClass_stdNormalWasserstein t ω
  · intro θ hθ t ω
    exact nullSingletonClass_wesFilter μ₀ nullSingletonClass_stdNormalWasserstein
      (Ioo_subset_Ico_self (hK_sub hθ)) _ t
  · exact fun t ht ↦ (stdShiftStandingAssumption.wesObservable_frechetMean_stationarity
      hθ_icc μ₀ ht).1
  · intro ε hε
    exact (stdShiftStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss
      hθ_icc μ₀ μ₀ hcesaro hK hK_sub hε).2
  · exact stdShiftStandingAssumption.tendstoInMeasure_of_isMinimumWassersteinEstimatorOn
      hθ_star0 hθ_star1 μ₀ μ₀ zero_lt_one hcesaro hK hK_sub ⟨by norm_num, by norm_num⟩
      (Eventually.of_forall hθ_hat)

/-- Joint concrete instantiation of all hypotheses and conclusions of strict pushforward
monotonicity, atomlessness, Fréchet-mean stationarity, strictly positive Cesàro variance limit
$C_\infty = \sigma_{\mathrm{Sine}}^2 \ge \frac{3}{200\pi^2} > 0$, uniform convergence in
probability, MWE existence, and MWE consistency on the random sine simulation benchmark
(`simSineMeasure`, `simSineMaps`, $k = 3$, $a = 3 / 10$). -/
theorem simSine_uniformConvergence_and_consistency :
    let hE := simSineStandingAssumption
    let μ₀ := stdNormalWasserstein
    let θ_star : ℝ := 1 / 2
    let K : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
    (∀ t, ∀ᵐ ω ∂simSineMeasure, StrictMono (simSineMaps t ω)) ∧
      (∀ t ω, NullSingletonClass
        ((wesPredictor simSineMaps θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      (∀ t, 1 ≤ t → IsWesFrechetMean simSineMeasure (wesObservable simSineMaps θ_star μ₀ t) μ₀) ∧
      0 < simSineVariance ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
        atTop (nhds simSineVariance) ∧
      (∀ {ε : ℝ}, 0 < ε → Tendsto (fun T : ℕ ↦
        simSineMeasure.real {ω | ∃ θ ∈ K,
          ε ≤ |wesPredictiveLoss μ₀ (wesObservable simSineMaps θ_star μ₀) θ T ω -
            wesLimitLoss simSineVariance θ_star θ|}) atTop (nhds 0)) ∧
      ∃ θ_hat : ℕ → (ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ,
        (∀ T, IsMinimumWassersteinEstimatorOn μ₀ (wesObservable simSineMaps θ_star μ₀)
          K T (θ_hat T)) ∧
        TendstoInMeasure simSineMeasure θ_hat atTop (fun _ ↦ θ_star) := by
  have := simSineStandingAssumption.isProbabilityMeasure
  let μ₀ := stdNormalWasserstein
  let θ_star : ℝ := 1 / 2
  let K : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  have hθ_star0 : (0 : ℝ) < θ_star := by norm_num
  have hθ_star1 : θ_star < 1 := by norm_num
  have hθ_icc : θ_star ∈ Icc (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1.le⟩
  have hθ_ico : θ_star ∈ Ico (0 : ℝ) 1 := ⟨hθ_star0.le, hθ_star1⟩
  have hK : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨θ_star, by norm_num, by norm_num⟩
  have hK_sub : K ⊆ Ioo (0 : ℝ) 1 := fun θ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hK_icc : K ⊆ Icc (0 : ℝ) 1 := fun θ hθ ↦ Ioo_subset_Icc_self (hK_sub hθ)
  have hC_pos : 0 < simSineVariance :=
    lt_of_lt_of_le (by positivity) simSineVariance_ge
  have hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ i ∈ Finset.Icc 1 T, simSineStandingAssumption.σ i ^ 2) atTop (nhds simSineVariance) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩)
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsum : ∑ i ∈ Finset.Icc 1 T, simSineStandingAssumption.σ i ^ 2 =
        (T : ℝ) * simSineVariance := by
      rw [Finset.sum_congr rfl fun i _ ↦ simSineStandingAssumption_σ_sq i, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rfl
    dsimp only
    rw [hsum]
    field_simp [hT0]
  have h_est : ∀ T, ∃ θ_T : (ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ,
      IsMinimumWassersteinEstimatorOn μ₀ (wesObservable simSineMaps θ_star μ₀) K T θ_T :=
    fun T ↦ exists_isMinimumWassersteinEstimatorOn μ₀
      (wesObservable simSineMaps θ_star μ₀) hK hK_ne hK_icc T
  choose θ_hat hθ_hat using h_est
  refine ⟨ae_strictMono_simSineMaps, ?_, ?_, hC_pos, hcesaro, ?_, θ_hat, hθ_hat, ?_⟩
  · exact fun t ω ↦ nullSingletonClass_wesPredictor simSineMaps hθ_ico μ₀
      nullSingletonClass_stdNormalWasserstein t ω
  · exact fun t ht ↦ (simSineStandingAssumption.wesObservable_frechetMean_stationarity
      hθ_icc μ₀ ht).1
  · intro ε hε
    exact (simSineStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss
      hθ_icc μ₀ μ₀ hcesaro hK hK_sub hε).2
  · exact simSineStandingAssumption.tendstoInMeasure_of_isMinimumWassersteinEstimatorOn
      hθ_star0 hθ_star1 μ₀ μ₀ hC_pos hcesaro hK hK_sub ⟨by norm_num, by norm_num⟩
      (Eventually.of_forall hθ_hat)

end Papers.arxiv_2606_05560
