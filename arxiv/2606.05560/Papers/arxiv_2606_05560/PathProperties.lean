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

public import Papers.arxiv_2606_05560.Moments

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic

/-!
# Regularity of WES Sample Paths, Pointwise Quantile Identities, and Monge Bridges

This module formalizes Section 4.1 (`\label{sec:sample_path_regularity}`, proofs in
Appendices C.2–C.3), together with the pointwise quantile identities on $(0, 1)$ and
atomless Monge-pushforward recursions from Sections 3.2–3.5 and Appendix A of Matsubara, Jiang,
Tran, and Chen (`arXiv:2606.05560v2`).

## Main declarations

* `Papers.arxiv_2606_05560.wesFrechetVariance`,
  `Papers.arxiv_2606_05560.wesFrechetVariance_def`,
  `Papers.arxiv_2606_05560.IsWesFrechetMean`, `Papers.arxiv_2606_05560.isWesFrechetMean_iff`:
  population 2-Fréchet variance and mean in `TauCeti.WassersteinSpace 2 ℝ`.
* `Papers.arxiv_2606_05560.quantileLp_wesPredictor_eq_sum`,
  `Papers.arxiv_2606_05560.quantileLp_wesObservable_eq_sum`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.condExp_inner_quantileResidualLp_past_eq_zero`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.integral_quantileLp_wesObservable_eq`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.integrable_dist_sq_wesObservable`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.wesObservable_frechetMean_stationarity`:
  telescoping expansions, past-residual orthogonality, and Fréchet-mean stationarity.
* `Papers.arxiv_2606_05560.WesStandingAssumption.residual_autocovariance`: exact residual
  autocovariance for $0 \le s < t$ (with the corrected `-` sign on the cross-term; see
  `README.md#formalization-notes` and `Errata.lean`).
* `Papers.arxiv_2606_05560.quantile_wassersteinInterp_eq`,
  `Papers.arxiv_2606_05560.quantile_wesProcess_eq`,
  `Papers.arxiv_2606_05560.quantile_model_decomposition_eq`: pointwise quantile identities at
  every $q \in (0, 1)$.
* `Papers.arxiv_2606_05560.nullSingletonClass_wesPredictor`,
  `Papers.arxiv_2606_05560.coe_wesPredictor_eq_map_mongeTransport1D`,
  `Papers.arxiv_2606_05560.nullSingletonClass_wesFilter`,
  `Papers.arxiv_2606_05560.coe_wesFilter_eq_map_mongeTransport1D`: atomless Monge-pushforward
  recursions for the WES predictor and WES filter.

## Source correspondence

From `{main.tex,appendix.tex}` (`arXiv:2606.05560v2`):

* Section 3.4 (`\label{def:wesp}`): `Papers.arxiv_2606_05560.nullSingletonClass_wesPredictor`,
  `Papers.arxiv_2606_05560.coe_wesPredictor_eq_map_mongeTransport1D`.
* Section 3.5 (`\label{lem:quantile_process}`):
  `Papers.arxiv_2606_05560.quantile_wassersteinInterp_eq`,
  `Papers.arxiv_2606_05560.quantile_wesProcess_eq`.
* Section 3.2 (WES Filter): `Papers.arxiv_2606_05560.nullSingletonClass_wesFilter`,
  `Papers.arxiv_2606_05560.coe_wesFilter_eq_map_mongeTransport1D`.
* Section 4.1, Appendix C.2 (`\label{prop:stationarity}`):
  `Papers.arxiv_2606_05560.wesFrechetVariance`, `Papers.arxiv_2606_05560.IsWesFrechetMean`,
  `Papers.arxiv_2606_05560.quantileLp_wesPredictor_eq_sum`,
  `Papers.arxiv_2606_05560.quantileLp_wesObservable_eq_sum`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.integral_quantileLp_wesObservable_eq`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.integrable_dist_sq_wesObservable`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.wesObservable_frechetMean_stationarity`.
* Section 4.1, Appendix C.3 (`\label{prop:residual_autocovariance}`):
  `Papers.arxiv_2606_05560.WesStandingAssumption.residual_autocovariance`.
* Appendix A.1 (`\label{lem:residual_property}` item 2):
  `Papers.arxiv_2606_05560.WesStandingAssumption.condExp_inner_quantileResidualLp_past_eq_zero`.
* Appendix A.2 (`\label{prop:model_quantile_decomposition}`):
  `Papers.arxiv_2606_05560.quantile_model_decomposition_eq`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_05560

/-! ### 1. Population 2-Fréchet Mean and Variance in `W_2(ℝ)` (`main.tex:499-504`) -/

/-- Population 2-Fréchet variance objective $\rho \mapsto \mathbb{E}[W_2^2(\rho, \nu)]$ of a
random measure $\nu : \Omega \to W_2(\mathbb{R})$ (`main.tex:502`). -/
def wesFrechetVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (ρ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  MeasureTheory.wassersteinFrechetVariance P ν ρ

/-- Predicate stating that `μ₀ : TauCeti.WassersteinSpace 2 ℝ` is a population 2-Fréchet mean of
the random measure `ν : Ω → TauCeti.WassersteinSpace 2 ℝ` under `P` (`main.tex:502`). -/
def IsWesFrechetMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (μ₀ : TauCeti.WassersteinSpace 2 ℝ) : Prop :=
  MeasureTheory.IsWassersteinFrechetMean P ν μ₀

/-- Unfolding of `wesFrechetVariance`. -/
theorem wesFrechetVariance_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    wesFrechetVariance P ν ρ = ∫ ω, dist ρ (ν ω) ^ 2 ∂P := by
  unfold wesFrechetVariance
  exact MeasureTheory.wassersteinFrechetVariance_def P ν ρ

/-- Unfolding of `IsWesFrechetMean`. -/
@[simp]
theorem isWesFrechetMean_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (μ₀ : TauCeti.WassersteinSpace 2 ℝ) :
    IsWesFrechetMean P ν μ₀ ↔
      Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P ∧
        ∀ ρ, wesFrechetVariance P ν μ₀ ≤ wesFrechetVariance P ν ρ :=
  MeasureTheory.isWassersteinFrechetMean_iff P ν μ₀

/-! ### 2. Fréchet-Mean Stationarity (`\label{prop:stationarity}`, `main.tex:511-514`) -/

/-- Telescoping expansion of the predictor quantile function $U_t$ in terms of $U_0$ and the
quantile residuals $F_1, \dots, F_t$ (`appendix.tex:413-414`). -/
theorem quantileLp_wesPredictor_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ t ω) =
      TauCeti.WassersteinSpace.quantileLp μ₀ +
        θ_star • ∑ i ∈ Finset.Icc 1 t,
          quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω := by
  have hproc := (quantileLp_wesProcess_eq E hθ μ₀ ω).2
  induction t with
  | zero => simp
  | succ t ih =>
      obtain ⟨_, hU⟩ := hproc (t + 1) (Nat.le_add_left 1 t)
      simp only [Nat.add_sub_cancel] at hU
      rw [hU, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), smul_add, add_assoc]

/-- Telescoping expansion of the observable quantile function $V_t$ in $L^2((0, 1))$ for $t \ge 1$
(`appendix.tex:414`). -/
theorem quantileLp_wesObservable_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ t ω) =
      TauCeti.WassersteinSpace.quantileLp μ₀ +
        quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω +
        θ_star • ∑ i ∈ Finset.Icc 1 (t - 1),
          quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨hV, _⟩ := (quantileLp_wesProcess_eq E hθ μ₀ ω).2 (k + 1) ht
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hV ⊢
  rw [hV, quantileLp_wesPredictor_eq_sum E hθ μ₀ k ω]
  abel

private lemma integral_quantileResidualLp_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω, quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω ∂P = 0 := by
  have := hE.isProbabilityMeasure
  let F_i := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i
  let m : QuantileL2 := ∫ ω, F_i ω ∂P
  have hint : Integrable F_i P := (hE.integrable_quantileResidualLp hθ μ₀ hi).1
  have horth : ∫ ω, @inner ℝ QuantileL2 _ (F_i ω) m ∂P = 0 :=
    (hE.condExp_inner_quantileResidualLp_eq_zero hθ μ₀ hi
      stronglyMeasurable_const (memLp_const m)).2
  have hcomm : ∫ ω, @inner ℝ QuantileL2 _ (F_i ω) m ∂P = @inner ℝ QuantileL2 _ m m := by
    have h1 : (fun ω ↦ @inner ℝ QuantileL2 _ (F_i ω) m) = fun ω ↦ (innerSL ℝ m) (F_i ω) := by
      ext ω
      exact real_inner_comm m (F_i ω)
    rw [h1, (innerSL ℝ m).integral_comp_comm hint]
    rfl
  rw [hcomm, inner_self_eq_zero] at horth
  exact horth

/-- **Conditional and unconditional orthogonality of past quantile residuals
(`\label{lem:residual_property}` item 2, `appendix.tex:100, 104`)**:
under `WesStandingAssumption`, for any $1 \le s < t$ and $\theta_* \in [0, 1]$,
$\mathbb{E}[\langle F_t, F_s \rangle_2 \mid \mathcal{F}_{t-1}] = 0$ almost surely and
$\mathbb{E}[\langle F_t, F_s \rangle_2] = 0$. -/
theorem WesStandingAssumption.condExp_inner_quantileResidualLp_past_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s < t) :
    P[fun ω ↦ ⟪quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω,
        quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) s ω⟫_ℝ |
        wesHistorySigma E (t - 1)] =ᵐ[P] 0 ∧
      ∫ ω, ⟪quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω,
        quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) s ω⟫_ℝ ∂P = 0 := by
  have := hE.isProbabilityMeasure
  have hsm : StronglyMeasurable[wesHistorySigma E (t - 1)]
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) s) :=
    (stronglyMeasurable_quantileResidualLp_wesProcess E hθ μ₀ hs).mono
      (wesHistorySigma_mono E (by omega))
  have hlp : MemLp
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) s) 2 P :=
    (hE.memLp_four_quantileResidualLp hθ μ₀ hs).mono_exponent (by norm_num)
  exact hE.condExp_inner_quantileResidualLp_eq_zero hθ μ₀ (by omega : 1 ≤ t) hsm hlp

private lemma integral_inner_quantileResidualLp_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ∫ ω, @inner ℝ QuantileL2 _
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) j ω)
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω) ∂P = 0 :=
  (hE.condExp_inner_quantileResidualLp_past_eq_zero hθ μ₀ hi hij).2

/-- Under `WesStandingAssumption`, the Bochner expectation in $L^2((0, 1))$ of the observable
quantile function $V_t$ equals $U_0 = \mathrm{quantileLp}(\mu_0)$ for every $t \ge 1$. -/
theorem WesStandingAssumption.integral_quantileLp_wesObservable_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ t ω) ∂P =
      TauCeti.WassersteinSpace.quantileLp μ₀ := by
  have := hE.isProbabilityMeasure
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  have hint_Ft : Integrable (F t) P := (hE.integrable_quantileResidualLp hθ μ₀ ht).1
  have hint_sum : Integrable (fun ω ↦ θ_star • ∑ i ∈ Finset.Icc 1 (t - 1), F i ω) P :=
    (MeasureTheory.integrable_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ μ₀ hi.1).1).smul θ_star
  have h_eq : (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ t ω)) =
      fun ω ↦ (TauCeti.WassersteinSpace.quantileLp μ₀ + F t ω) +
        θ_star • ∑ i ∈ Finset.Icc 1 (t - 1), F i ω :=
    funext (quantileLp_wesObservable_eq_sum E hθ μ₀ ht)
  rw [h_eq,
    integral_add (f := fun ω ↦ TauCeti.WassersteinSpace.quantileLp μ₀ + F t ω)
      (g := fun ω ↦ θ_star • ∑ i ∈ Finset.Icc 1 (t - 1), F i ω)
      ((integrable_const _).add hint_Ft) hint_sum,
    integral_add (f := fun _ ↦ TauCeti.WassersteinSpace.quantileLp μ₀) (g := F t)
      (integrable_const _) hint_Ft,
    integral_const, probReal_univ, one_smul, integral_quantileResidualLp_eq_zero hE hθ μ₀ ht,
    integral_smul,
    MeasureTheory.integral_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ μ₀ hi.1).1]
  have hsum_zero : (∑ i ∈ Finset.Icc 1 (t - 1), ∫ ω, F i ω ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact integral_quantileResidualLp_eq_zero hE hθ μ₀ hi.1
  rw [hsum_zero, smul_zero, add_zero, add_zero]

private lemma inner_integrable_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → QuantileL2} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ @inner ℝ QuantileL2 _ (X ω) (Y ω)) P := by
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable.norm).1 hX.norm
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable.norm).1 hY.norm
  have hpol : (fun ω ↦ @inner ℝ QuantileL2 _ (X ω) (Y ω)) =
      fun ω ↦ (‖X ω + Y ω‖ ^ 2 - ‖X ω - Y ω‖ ^ 2) * 4⁻¹ := by
    ext ω; rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have haesm : AEStronglyMeasurable (fun ω ↦ @inner ℝ QuantileL2 _ (X ω) (Y ω)) P := by
    rw [hpol]
    exact (((continuous_norm.pow 2).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.add hY.aestronglyMeasurable)).sub
      ((continuous_norm.pow 2).comp_aestronglyMeasurable
        (hX.aestronglyMeasurable.sub hY.aestronglyMeasurable))).mul_const 4⁻¹
  refine Integrable.mono' ((hX2.add hY2).div_const 2) haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply, Pi.div_apply]
  nlinarith [abs_real_inner_le_norm (X ω) (Y ω), sq_nonneg (‖X ω‖ - ‖Y ω‖)]

/-- Under `WesStandingAssumption`, $W_2^2(\mu_0, \nu_t)$ is integrable for every $t \ge 1$ and the
population 2-Fréchet variance at $\mu_0$ equals
$V(\nu_t) = \theta_*^2 \sum_{i=1}^{t-1} \sigma_i^2 + \sigma_t^2 < \infty$
(`main.tex:513, 519`). -/
theorem WesStandingAssumption.integrable_dist_sq_wesObservable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ dist μ₀ (wesObservable E θ_star μ₀ t ω) ^ 2) P ∧
      wesFrechetVariance P (wesObservable E θ_star μ₀ t) μ₀ =
        θ_star ^ 2 * (∑ i ∈ Finset.Icc 1 (t - 1), hE.σ i ^ 2) + hE.σ t ^ 2 := by
  have := hE.isProbabilityMeasure
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let S : Ω → QuantileL2 := fun ω ↦ ∑ i ∈ Finset.Icc 1 (t - 1), F i ω
  have hS_sm : StronglyMeasurable[wesHistorySigma E (t - 1)] S := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact (stronglyMeasurable_quantileResidualLp_wesProcess E hθ μ₀ hi.1).mono
      (wesHistorySigma_mono E hi.2)
  have hS_lp : MemLp S 2 P := by
    refine MeasureTheory.memLp_finsetSum _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact (hE.memLp_four_quantileResidualLp hθ μ₀ hi.1).mono_exponent (by norm_num)
  have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq hS_lp.aestronglyMeasurable.norm).1 hS_lp.norm
  have hFt_sq_int : Integrable (fun ω ↦ ‖F t ω‖ ^ 2) P :=
    (hE.integrable_quantileResidualLp hθ μ₀ ht).2.1
  have hFtS_int : Integrable (fun ω ↦ @inner ℝ QuantileL2 _ (F t ω) (S ω)) P :=
    inner_integrable_of_memLp_two
      ((hE.memLp_four_quantileResidualLp hθ μ₀ ht).mono_exponent (by norm_num)) hS_lp
  have hdist_eq : (fun ω ↦ dist μ₀ (wesObservable E θ_star μ₀ t ω) ^ 2) =
      fun ω ↦ (‖F t ω‖ ^ 2 + θ_star ^ 2 * ‖S ω‖ ^ 2) +
        2 * θ_star * @inner ℝ QuantileL2 _ (F t ω) (S ω) := by
    ext ω
    rw [← TauCeti.WassersteinSpace.dist_quantileLp, dist_comm, dist_eq_norm,
      quantileLp_wesObservable_eq_sum E hθ μ₀ ht ω]
    have hsub : (TauCeti.WassersteinSpace.quantileLp μ₀ + F t ω + θ_star • S ω) -
        TauCeti.WassersteinSpace.quantileLp μ₀ = F t ω + θ_star • S ω := by abel
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  have hint_dist : Integrable (fun ω ↦ dist μ₀ (wesObservable E θ_star μ₀ t ω) ^ 2) P := by
    rw [hdist_eq]
    exact (hFt_sq_int.add (hS_sq_int.const_mul (θ_star ^ 2))).add (hFtS_int.const_mul (2 * θ_star))
  have hS_norm_sq : ∫ ω, ‖S ω‖ ^ 2 ∂P = ∑ i ∈ Finset.Icc 1 (t - 1), hE.σ i ^ 2 := by
    have h_ind : ∀ k : ℕ,
        ∫ ω, ‖∑ i ∈ Finset.Icc 1 k, F i ω‖ ^ 2 ∂P = ∑ i ∈ Finset.Icc 1 k, hE.σ i ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          let Sk : Ω → QuantileL2 := fun ω ↦ ∑ i ∈ Finset.Icc 1 k, F i ω
          have hSk_sm : StronglyMeasurable[wesHistorySigma E k] Sk := by
            refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            exact (stronglyMeasurable_quantileResidualLp_wesProcess E hθ μ₀ hi.1).mono
              (wesHistorySigma_mono E hi.2)
          have hSk_lp : MemLp Sk 2 P := by
            refine MeasureTheory.memLp_finsetSum _ fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            exact (hE.memLp_four_quantileResidualLp hθ μ₀ hi.1).mono_exponent (by norm_num)
          have hSk_sq : Integrable (fun ω ↦ ‖Sk ω‖ ^ 2) P :=
            (memLp_two_iff_integrable_sq hSk_lp.aestronglyMeasurable.norm).1 hSk_lp.norm
          have hFk1_sq : Integrable (fun ω ↦ ‖F (k + 1) ω‖ ^ 2) P :=
            (hE.integrable_quantileResidualLp hθ μ₀ (Nat.le_add_left 1 k)).2.1
          have hFk1Sk_int : Integrable (fun ω ↦ @inner ℝ QuantileL2 _ (F (k + 1) ω) (Sk ω)) P :=
            inner_integrable_of_memLp_two
              ((hE.memLp_four_quantileResidualLp hθ μ₀
                (Nat.le_add_left 1 k)).mono_exponent (by norm_num)) hSk_lp
          have horth_k : ∫ ω, @inner ℝ QuantileL2 _ (F (k + 1) ω) (Sk ω) ∂P = 0 := by
            have h := (hE.condExp_inner_quantileResidualLp_eq_zero hθ μ₀
              (Nat.le_add_left 1 k) hSk_sm hSk_lp).2
            simpa only [Nat.add_sub_cancel] using h
          have hstep : (fun ω ↦ ‖∑ i ∈ Finset.Icc 1 (k + 1), F i ω‖ ^ 2) =
              fun ω ↦ (‖Sk ω‖ ^ 2 + ‖F (k + 1) ω‖ ^ 2) +
                2 * @inner ℝ QuantileL2 _ (F (k + 1) ω) (Sk ω) := by
            ext ω
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), norm_add_sq_real, real_inner_comm]
            change ‖Sk ω‖ ^ 2 + 2 * @inner ℝ QuantileL2 _ (F (k + 1) ω) (Sk ω) +
              ‖F (k + 1) ω‖ ^ 2 = _
            ring
          rw [hstep, integral_add (hSk_sq.fun_add hFk1_sq) (hFk1Sk_int.const_mul 2),
            integral_add hSk_sq hFk1_sq, integral_const_mul, ih,
            (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ μ₀
              (Nat.le_add_left 1 k)).2.1,
            horth_k, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
          ring
    exact h_ind (t - 1)
  have horth_FtS : ∫ ω, @inner ℝ QuantileL2 _ (F t ω) (S ω) ∂P = 0 :=
    (hE.condExp_inner_quantileResidualLp_eq_zero hθ μ₀ ht hS_sm hS_lp).2
  refine ⟨hint_dist, ?_⟩
  rw [wesFrechetVariance_def, hdist_eq,
    integral_add (hFt_sq_int.fun_add (hS_sq_int.const_mul (θ_star ^ 2)))
      (hFtS_int.const_mul (2 * θ_star)),
    integral_add hFt_sq_int (hS_sq_int.const_mul (θ_star ^ 2)),
    integral_const_mul, integral_const_mul,
    (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ μ₀ ht).2.1,
    hS_norm_sq, horth_FtS]
  ring

/-- **Fréchet-Mean Stationarity (`\label{prop:stationarity}`, `main.tex:511-514`)**:
under `WesStandingAssumption`, for every $t \ge 1$ and $\theta_* \in [0, 1]$, the initial
distribution $\mu_0$ is the unique population 2-Fréchet mean of the random observable $\nu_t$ in
$W_2(\mathbb{R})$, and its Fréchet variance $V(\nu_t)$ is finite. -/
theorem WesStandingAssumption.wesObservable_frechetMean_stationarity {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) :
    IsWesFrechetMean P (wesObservable E θ_star μ₀ t) μ₀ ∧
      ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
        IsWesFrechetMean P (wesObservable E θ_star μ₀ t) ρ ↔ ρ = μ₀ := by
  have := hE.isProbabilityMeasure
  have hν_meas : AEMeasurable (wesObservable E θ_star μ₀ t) P :=
    (measurable_wesObservable E hθ μ₀ t).aemeasurable
  have hint := (hE.integrable_dist_sq_wesObservable hθ μ₀ ht).1
  have hmean := hE.integral_quantileLp_wesObservable_eq hθ μ₀ ht
  have huniq : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      IsWesFrechetMean P (wesObservable E θ_star μ₀ t) ρ ↔ ρ = μ₀ :=
    fun ρ ↦ MeasureTheory.isWassersteinFrechetMean_iff_eq_of_integral_quantileLp
      P hν_meas hint hmean ρ
  exact ⟨(huniq μ₀).2 rfl, huniq⟩

/-! ### 3. Residual Autocovariance (`\label{prop:residual_autocovariance}`, `main.tex:536-542`) -/

private lemma integral_quantileResidualCumulative_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (k : ℕ) :
    ∫ ω, quantileResidualCumulative (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) θ k ω ∂P = 0 := by
  have := hE.isProbabilityMeasure
  induction k with
  | zero => simp
  | succ k ih =>
      have hG := (hE.integrable_quantileResidualCumulative hθ μ₀ θ k).1
      have hF := (hE.integrable_quantileResidualLp hθ μ₀ (Nat.le_add_left 1 k)).1
      have h_eq : (fun ω ↦ quantileResidualCumulative (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) θ (k + 1) ω) =
          fun ω ↦ (1 - θ) • quantileResidualCumulative (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) θ k ω +
            quantileResidualLp (wesPredictor E θ_star μ₀)
              (wesObservable E θ_star μ₀) (k + 1) ω :=
        funext (quantileResidualCumulative_succ _ _ θ k)
      rw [h_eq,
        integral_add (f := fun ω ↦ (1 - θ) • quantileResidualCumulative
          (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ k ω)
          (g := quantileResidualLp (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) (k + 1))
          (hG.smul (1 - θ)) hF,
        integral_smul, ih, smul_zero,
        integral_quantileResidualLp_eq_zero hE hθ μ₀ (Nat.le_add_left 1 k), add_zero]

private lemma quantileResidualCumulative_split {Ω : Type*}
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    quantileResidualCumulative μ ν θ t ω =
      (1 - θ) ^ (t - s) • quantileResidualCumulative μ ν θ s ω +
        ∑ i ∈ Finset.Icc (s + 1) t, (1 - θ) ^ (t - i) • quantileResidualLp μ ν i ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => simp
  | succ d ih =>
      have hsub_sd : s + d + 1 - s = d + 1 := by omega
      rw [← add_assoc, quantileResidualCumulative_succ, ih,
        Finset.sum_Icc_succ_top (by omega : s + 1 ≤ s + d + 1),
        Nat.add_sub_cancel_left, hsub_sd, Nat.sub_self, pow_zero, one_smul, smul_add, smul_smul,
        ← pow_succ' (1 - θ), Finset.smul_sum, add_assoc]
      have hsum :
          (∑ x ∈ Finset.Icc (s + 1) (s + d),
            (1 - θ) • (1 - θ) ^ (s + d - x) • quantileResidualLp μ ν x ω) =
          ∑ i ∈ Finset.Icc (s + 1) (s + d),
            (1 - θ) ^ (s + d + 1 - i) • quantileResidualLp μ ν i ω := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [smul_smul, ← pow_succ' (1 - θ), Nat.succ_sub hi.2]
      rw [hsum]

/-- **Residual Autocovariance (`\label{prop:residual_autocovariance}`, `main.tex:536-542`,
proof in `appendix.tex:428-483`)**:
for any $\theta \in (0, 1)$, $\theta_* \in [0, 1]$, and $0 \le s < t$,
$$\mathbb{E}\big[\langle U_t^\theta - V_{t+1}, U_s^\theta - V_{s+1} \rangle_2\big] =
(1 - \theta)^{t+s} \|\Delta_0\|^2 + (\theta - \theta_*)^2 (1 - \theta)^{t-s} m_s^\theta -
\frac{\theta - \theta_*}{1 - \theta} (1 - \theta)^{t-s} \sigma_{s+1}^2,$$
where $\Delta_0 := \mathrm{quantileLp}(\mu_0^\theta) - \mathrm{quantileLp}(\mu_0)$ and
$m_s^\theta = \mathrm{residualCumulativeSecondMoment}\ \sigma\ \theta\ s$. -/
theorem WesStandingAssumption.residual_autocovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star θ : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {s t : ℕ} (hst : s < t) :
    let Δ₀ : QuantileL2 :=
      TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
    let R : ℕ → Ω → QuantileL2 := fun k ω ↦
      TauCeti.WassersteinSpace.quantileLp
          (wesFilter μ₀_theta θ (fun j ↦ wesObservable E θ_star μ₀ j ω) k) -
        TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ (k + 1) ω)
    ∫ ω, @inner ℝ QuantileL2 _ (R t ω) (R s ω) ∂P =
      (1 - θ) ^ (t + s) * ‖Δ₀‖ ^ 2 +
        (θ - θ_star) ^ 2 * (1 - θ) ^ (t - s) * residualCumulativeSecondMoment hE.σ θ s -
        ((θ - θ_star) / (1 - θ)) * (1 - θ) ^ (t - s) * hE.σ (s + 1) ^ 2 := by
  have := hE.isProbabilityMeasure
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
  let R : ℕ → Ω → QuantileL2 := fun k ω ↦
    TauCeti.WassersteinSpace.quantileLp
        (wesFilter μ₀_theta θ (fun j ↦ wesObservable E θ_star μ₀ j ω) k) -
      TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ (k + 1) ω)
  have hF_lp2 : ∀ k : ℕ, 1 ≤ k → MemLp (F k) 2 P := fun k hk ↦
    (hE.memLp_four_quantileResidualLp hθ_star μ₀ hk).mono_exponent (by norm_num)
  have hG_lp2 : ∀ k : ℕ, MemLp (G k) 2 P := fun k ↦
    (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ k).mono_exponent (by norm_num)
  have hFt1_orth_const : ∀ z : QuantileL2,
      ∫ ω, @inner ℝ QuantileL2 _ (F (t + 1) ω) z ∂P = 0 := fun z ↦
    (hE.condExp_inner_quantileResidualLp_eq_zero hθ_star μ₀ (Nat.le_add_left 1 t)
      stronglyMeasurable_const (memLp_const z)).2
  have hFs1_orth_const : ∀ z : QuantileL2,
      ∫ ω, @inner ℝ QuantileL2 _ (F (s + 1) ω) z ∂P = 0 := fun z ↦
    (hE.condExp_inner_quantileResidualLp_eq_zero hθ_star μ₀ (Nat.le_add_left 1 s)
      stronglyMeasurable_const (memLp_const z)).2
  have hFt1_Gs : ∫ ω, @inner ℝ QuantileL2 _ (F (t + 1) ω) (G s ω) ∂P = 0 :=
    (hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1).2.1 (by omega : s < t + 1)
  have hFt1_Fs1 : ∫ ω, @inner ℝ QuantileL2 _ (F (t + 1) ω) (F (s + 1) ω) ∂P = 0 :=
    integral_inner_quantileResidualLp_eq_zero_of_lt hE hθ_star μ₀
      (Nat.le_add_left 1 s) (by omega : s + 1 < t + 1)
  have hGt_const : ∫ ω, @inner ℝ QuantileL2 _ (G t ω) Δ₀ ∂P = 0 := by
    have h1 : (fun ω ↦ @inner ℝ QuantileL2 _ (G t ω) Δ₀) = fun ω ↦ (innerSL ℝ Δ₀) (G t ω) := by
      ext ω
      exact real_inner_comm Δ₀ (G t ω)
    rw [h1,
      (innerSL ℝ Δ₀).integral_comp_comm
        (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).1,
      integral_quantileResidualCumulative_eq_zero hE hθ_star μ₀ θ t, map_zero]
  have hGs_const : ∫ ω, @inner ℝ QuantileL2 _ Δ₀ (G s ω) ∂P = 0 := by
    have h1 : (fun ω ↦ @inner ℝ QuantileL2 _ Δ₀ (G s ω)) = fun ω ↦ (innerSL ℝ Δ₀) (G s ω) := rfl
    rw [h1,
      (innerSL ℝ Δ₀).integral_comp_comm
        (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ s).1,
      integral_quantileResidualCumulative_eq_zero hE hθ_star μ₀ θ s, map_zero]
  -- Evaluate `(*_1) = E[⟪G t, G s⟫]`
  have hstar1 : ∫ ω, @inner ℝ QuantileL2 _ (G t ω) (G s ω) ∂P =
      (1 - θ) ^ (t - s) * residualCumulativeSecondMoment hE.σ θ s := by
    have hsplit : (fun ω ↦ @inner ℝ QuantileL2 _ (G t ω) (G s ω)) =
        fun ω ↦ (1 - θ) ^ (t - s) * ‖G s ω‖ ^ 2 +
          ∑ i ∈ Finset.Icc (s + 1) t,
            (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (G s ω) := by
      ext ω
      dsimp only [G]
      rw [quantileResidualCumulative_split _ _ θ hst.le ω, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    have hint_tail : ∀ i ∈ Finset.Icc (s + 1) t,
        Integrable (fun ω ↦ (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (G s ω)) P := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (inner_integrable_of_memLp_two (hF_lp2 i (by omega)) (hG_lp2 s)).const_mul _
    rw [hsplit,
      integral_add (f := fun ω ↦ (1 - θ) ^ (t - s) * ‖G s ω‖ ^ 2)
        (g := fun ω ↦ ∑ i ∈ Finset.Icc (s + 1) t,
          (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (G s ω))
        ((hE.integrable_quantileResidualCumulative hθ_star μ₀ θ s).2.1.const_mul _)
        (MeasureTheory.integrable_finsetSum _ hint_tail),
      integral_const_mul,
      ((hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1).2.2.1 s).1,
      MeasureTheory.integral_finsetSum _ hint_tail]
    have htail_zero : (∑ i ∈ Finset.Icc (s + 1) t,
        ∫ ω, (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (G s ω) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [integral_const_mul,
        (hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1).2.1 (by omega : s < i),
        mul_zero]
    rw [htail_zero, add_zero]
  -- Evaluate `(*_2) = E[⟪G t, F (s + 1)⟫]`
  have hstar2 : ∫ ω, @inner ℝ QuantileL2 _ (G t ω) (F (s + 1) ω) ∂P =
      ((1 - θ) ^ (t - s) / (1 - θ)) * hE.σ (s + 1) ^ 2 := by
    have hsplit : (fun ω ↦ @inner ℝ QuantileL2 _ (G t ω) (F (s + 1) ω)) =
        fun ω ↦ (1 - θ) ^ (t - s) * @inner ℝ QuantileL2 _ (G s ω) (F (s + 1) ω) +
          ∑ i ∈ Finset.Icc (s + 1) t,
            (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (F (s + 1) ω) := by
      ext ω
      dsimp only [G]
      rw [quantileResidualCumulative_split _ _ θ hst.le ω, inner_add_left,
        real_inner_smul_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    have hint_tail : ∀ i ∈ Finset.Icc (s + 1) t,
        Integrable (fun ω ↦ (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (F (s + 1) ω)) P := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (inner_integrable_of_memLp_two
        (hF_lp2 i (by omega)) (hF_lp2 (s + 1) (Nat.le_add_left 1 s))).const_mul _
    have horth_GsFs1 : ∫ ω, @inner ℝ QuantileL2 _ (G s ω) (F (s + 1) ω) ∂P = 0 := by
      have hcomm : (fun ω ↦ @inner ℝ QuantileL2 _ (G s ω) (F (s + 1) ω)) =
          fun ω ↦ @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω) :=
        funext fun ω ↦ real_inner_comm (F (s + 1) ω) (G s ω)
      rw [hcomm]
      exact (hE.quantileResidualCumulative_moments hθ_star μ₀ hθ0 hθ1).2.1 (Nat.lt_succ_self s)
    rw [hsplit,
      integral_add (f := fun ω ↦ (1 - θ) ^ (t - s) * @inner ℝ QuantileL2 _ (G s ω) (F (s + 1) ω))
        (g := fun ω ↦ ∑ i ∈ Finset.Icc (s + 1) t,
          (1 - θ) ^ (t - i) * @inner ℝ QuantileL2 _ (F i ω) (F (s + 1) ω))
        ((inner_integrable_of_memLp_two (hG_lp2 s)
          (hF_lp2 (s + 1) (Nat.le_add_left 1 s))).const_mul _)
        (MeasureTheory.integrable_finsetSum _ hint_tail),
      integral_const_mul, horth_GsFs1, mul_zero, zero_add,
      MeasureTheory.integral_finsetSum _ hint_tail,
      Finset.sum_eq_single (s + 1)]
    · rw [integral_const_mul]
      have hself : (fun ω ↦ @inner ℝ QuantileL2 _ (F (s + 1) ω) (F (s + 1) ω)) =
          fun ω ↦ ‖F (s + 1) ω‖ ^ 2 :=
        funext fun ω ↦ real_inner_self_eq_norm_sq (F (s + 1) ω)
      rw [hself, (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
        (Nat.le_add_left 1 s)).2.1]
      have h1θ_ne : 1 - θ ≠ 0 := by linarith
      have hpow_eq : (1 - θ) ^ (t - (s + 1)) = (1 - θ) ^ (t - s) / (1 - θ) := by
        have hsub : t - s = (t - (s + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_div_cancel_right₀ _ h1θ_ne]
      rw [hpow_eq]
    · intro i hi hne
      rw [Finset.mem_Icc] at hi
      rw [integral_const_mul,
        integral_inner_quantileResidualLp_eq_zero_of_lt hE hθ_star μ₀
          (Nat.le_add_left 1 s) (by omega : s + 1 < i),
        mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.2 ⟨le_rfl, hst⟩))
  -- Bilinear expansion of `E[⟪R t, R s⟫]`
  let X₁ : Ω → QuantileL2 := fun _ ↦ (1 - θ) ^ t • Δ₀
  let X₂ : Ω → QuantileL2 := fun ω ↦ (θ - θ_star) • G t ω
  let X₃ : Ω → QuantileL2 := fun ω ↦ -F (t + 1) ω
  let Y₁ : Ω → QuantileL2 := fun _ ↦ (1 - θ) ^ s • Δ₀
  let Y₂ : Ω → QuantileL2 := fun ω ↦ (θ - θ_star) • G s ω
  let Y₃ : Ω → QuantileL2 := fun ω ↦ -F (s + 1) ω
  have hX₁ : MemLp X₁ 2 P := memLp_const _
  have hX₂ : MemLp X₂ 2 P := (hG_lp2 t).const_smul (θ - θ_star)
  have hX₃ : MemLp X₃ 2 P := (hF_lp2 (t + 1) (Nat.le_add_left 1 t)).neg
  have hY₁ : MemLp Y₁ 2 P := memLp_const _
  have hY₂ : MemLp Y₂ 2 P := (hG_lp2 s).const_smul (θ - θ_star)
  have hY₃ : MemLp Y₃ 2 P := (hF_lp2 (s + 1) (Nat.le_add_left 1 s)).neg
  have hRt : ∀ ω, R t ω = (X₁ ω + X₂ ω) + X₃ ω := fun ω ↦ by
    dsimp only [R, X₁, X₂, X₃, Δ₀, G, F]
    rw [model_quantile_decomposition E hθ_star hθ_mem μ₀ μ₀_theta t ω, sub_eq_add_neg]
  have hRs : ∀ ω, R s ω = (Y₁ ω + Y₂ ω) + Y₃ ω := fun ω ↦ by
    dsimp only [R, Y₁, Y₂, Y₃, Δ₀, G, F]
    rw [model_quantile_decomposition E hθ_star hθ_mem μ₀ μ₀_theta s ω, sub_eq_add_neg]
  have h_expand : (fun ω ↦ @inner ℝ QuantileL2 _ (R t ω) (R s ω)) =
      fun ω ↦
        (((@inner ℝ QuantileL2 _ (X₁ ω) (Y₁ ω) + @inner ℝ QuantileL2 _ (X₁ ω) (Y₂ ω)) +
          @inner ℝ QuantileL2 _ (X₁ ω) (Y₃ ω)) +
        ((@inner ℝ QuantileL2 _ (X₂ ω) (Y₁ ω) + @inner ℝ QuantileL2 _ (X₂ ω) (Y₂ ω)) +
          @inner ℝ QuantileL2 _ (X₂ ω) (Y₃ ω))) +
        ((@inner ℝ QuantileL2 _ (X₃ ω) (Y₁ ω) + @inner ℝ QuantileL2 _ (X₃ ω) (Y₂ ω)) +
          @inner ℝ QuantileL2 _ (X₃ ω) (Y₃ ω)) := by
    ext ω
    rw [hRt ω, hRs ω, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right]
  have hi11 := inner_integrable_of_memLp_two hX₁ hY₁
  have hi12 := inner_integrable_of_memLp_two hX₁ hY₂
  have hi13 := inner_integrable_of_memLp_two hX₁ hY₃
  have hi21 := inner_integrable_of_memLp_two hX₂ hY₁
  have hi22 := inner_integrable_of_memLp_two hX₂ hY₂
  have hi23 := inner_integrable_of_memLp_two hX₂ hY₃
  have hi31 := inner_integrable_of_memLp_two hX₃ hY₁
  have hi32 := inner_integrable_of_memLp_two hX₃ hY₂
  have hi33 := inner_integrable_of_memLp_two hX₃ hY₃
  have hi1_row := (hi11.fun_add hi12).fun_add hi13
  have hi2_row := (hi21.fun_add hi22).fun_add hi23
  have hi3_row := (hi31.fun_add hi32).fun_add hi33
  have h11 : ∫ ω, @inner ℝ QuantileL2 _ (X₁ ω) (Y₁ ω) ∂P = (1 - θ) ^ (t + s) * ‖Δ₀‖ ^ 2 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₁ ω) (Y₁ ω)) =
        fun _ ↦ (1 - θ) ^ (t + s) * ‖Δ₀‖ ^ 2 := by
      ext ω; dsimp only [X₁, Y₁]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_add]
      ring
    rw [h, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h12 : ∫ ω, @inner ℝ QuantileL2 _ (X₁ ω) (Y₂ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₁ ω) (Y₂ ω)) =
        fun ω ↦ ((1 - θ) ^ t * (θ - θ_star)) * @inner ℝ QuantileL2 _ Δ₀ (G s ω) := by
      ext ω; dsimp only [X₁, Y₂]; rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [h, integral_const_mul, hGs_const, mul_zero]
  have h13 : ∫ ω, @inner ℝ QuantileL2 _ (X₁ ω) (Y₃ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₁ ω) (Y₃ ω)) =
        fun ω ↦ (-(1 - θ) ^ t) * @inner ℝ QuantileL2 _ (F (s + 1) ω) Δ₀ := by
      ext ω; dsimp only [X₁, Y₃]
      rw [inner_neg_right, real_inner_smul_left, real_inner_comm Δ₀ (F (s + 1) ω)]; ring
    rw [h, integral_const_mul, hFs1_orth_const Δ₀, mul_zero]
  have h21 : ∫ ω, @inner ℝ QuantileL2 _ (X₂ ω) (Y₁ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₂ ω) (Y₁ ω)) =
        fun ω ↦ ((θ - θ_star) * (1 - θ) ^ s) * @inner ℝ QuantileL2 _ (G t ω) Δ₀ := by
      ext ω; dsimp only [X₂, Y₁]; rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [h, integral_const_mul, hGt_const, mul_zero]
  have h22 : ∫ ω, @inner ℝ QuantileL2 _ (X₂ ω) (Y₂ ω) ∂P =
      (θ - θ_star) ^ 2 * (1 - θ) ^ (t - s) * residualCumulativeSecondMoment hE.σ θ s := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₂ ω) (Y₂ ω)) =
        fun ω ↦ (θ - θ_star) ^ 2 * @inner ℝ QuantileL2 _ (G t ω) (G s ω) := by
      ext ω; dsimp only [X₂, Y₂]; rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [h, integral_const_mul, hstar1]; ring
  have h23 : ∫ ω, @inner ℝ QuantileL2 _ (X₂ ω) (Y₃ ω) ∂P =
      -((θ - θ_star) / (1 - θ)) * (1 - θ) ^ (t - s) * hE.σ (s + 1) ^ 2 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₂ ω) (Y₃ ω)) =
        fun ω ↦ (-(θ - θ_star)) * @inner ℝ QuantileL2 _ (G t ω) (F (s + 1) ω) := by
      ext ω; dsimp only [X₂, Y₃]; rw [inner_neg_right, real_inner_smul_left]; ring
    rw [h, integral_const_mul, hstar2]; ring
  have h31 : ∫ ω, @inner ℝ QuantileL2 _ (X₃ ω) (Y₁ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₃ ω) (Y₁ ω)) =
        fun ω ↦ (-(1 - θ) ^ s) * @inner ℝ QuantileL2 _ (F (t + 1) ω) Δ₀ := by
      ext ω; dsimp only [X₃, Y₁]; rw [inner_neg_left, real_inner_smul_right]; ring
    rw [h, integral_const_mul, hFt1_orth_const Δ₀, mul_zero]
  have h32 : ∫ ω, @inner ℝ QuantileL2 _ (X₃ ω) (Y₂ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₃ ω) (Y₂ ω)) =
        fun ω ↦ (-(θ - θ_star)) * @inner ℝ QuantileL2 _ (F (t + 1) ω) (G s ω) := by
      ext ω; dsimp only [X₃, Y₂]; rw [inner_neg_left, real_inner_smul_right]; ring
    rw [h, integral_const_mul, hFt1_Gs, mul_zero]
  have h33 : ∫ ω, @inner ℝ QuantileL2 _ (X₃ ω) (Y₃ ω) ∂P = 0 := by
    have h : (fun ω ↦ @inner ℝ QuantileL2 _ (X₃ ω) (Y₃ ω)) =
        fun ω ↦ @inner ℝ QuantileL2 _ (F (t + 1) ω) (F (s + 1) ω) := by
      ext ω; dsimp only [X₃, Y₃]; rw [inner_neg_left, inner_neg_right, neg_neg]
    rw [h, hFt1_Fs1]
  dsimp only
  rw [h_expand,
    integral_add (hi1_row.fun_add hi2_row) hi3_row, integral_add hi1_row hi2_row,
    integral_add (hi11.fun_add hi12) hi13, integral_add hi11 hi12,
    integral_add (hi21.fun_add hi22) hi23, integral_add hi21 hi22,
    integral_add (hi31.fun_add hi32) hi33, integral_add hi31 hi32,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  ring

/-! ### 4. Pointwise Quantile Identities and Atomless Monge Representations -/

private lemma continuousWithinAt_Iio_quantile_aux (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousWithinAt μ.quantile (Iio q) q := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcdf_lt : cdf μ (μ.quantile q - ε) < q :=
    (Measure.lt_quantile_iff μ hq0 hq1).1 (sub_lt_self _ hε)
  have hδ : 0 < min q (q - cdf μ (μ.quantile q - ε)) :=
    lt_min hq0 (sub_pos.2 hcdf_lt)
  refine ⟨min q (q - cdf μ (μ.quantile q - ε)), hδ, fun {r} hr_mem hr_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hr_dist ⊢
  have hr0 : 0 < r := by linarith [hr_dist.1, min_le_left q (q - cdf μ (μ.quantile q - ε))]
  have hr1 : r < 1 := lt_trans hr_mem hq1
  have hcdf_r : cdf μ (μ.quantile q - ε) < r := by
    linarith [hr_dist.1, min_le_right q (q - cdf μ (μ.quantile q - ε))]
  have h_lt : μ.quantile q - ε < μ.quantile r :=
    (Measure.lt_quantile_iff μ hr0 hr1).2 hcdf_r
  have h_le : μ.quantile r ≤ μ.quantile q :=
    (Measure.quantile_le_iff μ hr0 hr1).2 (le_trans hr_mem.le (Measure.le_cdf_quantile μ hq1))
  exact ⟨by linarith, by linarith⟩

/-- Pointwise affine quantile formula on `(0, 1)` for one-dimensional Wasserstein displacement
interpolation: for any `μ ν : TauCeti.WassersteinSpace 2 ℝ`, `θ ∈ [0, 1]`, and `q ∈ (0, 1)`,
$Q_{\mu_\theta}(q) = (1 - \theta) Q_\mu(q) + \theta Q_\nu(q)$. -/
theorem quantile_wassersteinInterp_eq (μ ν : TauCeti.WassersteinSpace 2 ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ((MeasureTheory.wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
      (1 - θ) * ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q +
        θ * ((ν : ProbabilityMeasure ℝ) : Measure ℝ).quantile q := by
  let mθ : Measure ℝ :=
    ((MeasureTheory.wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₀ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₁ : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let g : ℝ → ℝ := fun r ↦ (1 - θ) * m₀.quantile r + θ * m₁.quantile r
  have hf_cont : ContinuousWithinAt mθ.quantile (Iio q) q :=
    continuousWithinAt_Iio_quantile_aux mθ hq.1 hq.2
  have hg_cont : ContinuousWithinAt g (Iio q) q :=
    (continuousWithinAt_const.mul (continuousWithinAt_Iio_quantile_aux m₀ hq.1 hq.2)).add
      (continuousWithinAt_const.mul (continuousWithinAt_Iio_quantile_aux m₁ hq.1 hq.2))
  have hae : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), mθ.quantile r = g r :=
    MeasureTheory.quantile_wassersteinInterp_ae μ ν hθ
  have hfreq : ∃ᶠ r in nhdsWithin q (Iio q), mθ.quantile r = g r := by
    rw [Filter.Frequently]
    intro h_ev
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h_ev
    let c : ℝ := max (q - ε) 0
    have hcq : c < q := max_lt (sub_lt_self q hε) hq.1
    have hIoo_sub : Ioo c q ⊆ {r : ℝ | mθ.quantile r ≠ g r} ∩ Ioo (0 : ℝ) 1 := by
      intro r hr
      have hc0 : 0 ≤ c := le_max_right _ _
      have hcε : q - ε ≤ c := le_max_left _ _
      have hball : r ∈ Metric.ball q ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact ⟨hsub ⟨hball, hr.2⟩, ⟨lt_of_le_of_lt hc0 hr.1, lt_trans hr.2 hq.2⟩⟩
    have hnull_ae : (volume.restrict (Ioo (0 : ℝ) 1)) {r : ℝ | mθ.quantile r ≠ g r} = 0 :=
      ae_iff.1 hae
    rw [Measure.restrict_apply' measurableSet_Ioo] at hnull_ae
    have hvol_zero : volume (Ioo c q) = 0 := measure_mono_null hIoo_sub hnull_ae
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol_zero
    linarith
  exact tendsto_nhds_unique_of_frequently_eq hf_cont hg_cont hfreq

/-- **Pointwise Error-Correction Form of WES (`\label{lem:quantile_process}`, `main.tex:413-415`)**:
for any $\theta_* \in [0, 1]$, $t \ge 1$, $\omega \in \Omega$, and every $q \in (0, 1)$,
$V_t(q) = U_{t-1}(q) + F_t(q)$ and $U_t(q) = U_{t-1}(q) + \theta_* F_t(q)$. -/
theorem quantile_wesProcess_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (((wesObservable E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
        ((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q +
          quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q) ∧
      (((wesPredictor E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
        ((wesPredictor E θ_star μ₀ (t - 1) ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q +
          θ_star *
            quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine ⟨?_, ?_⟩
  · simp only [Nat.succ_eq_add_one, quantileResidual_apply, Nat.add_sub_cancel]
    ring
  · simp only [Nat.succ_eq_add_one]
    rw [wesPredictor_succ, quantile_wassersteinInterp_eq _ _ hθ ⟨hq0, hq1⟩]
    simp only [quantileResidual_apply, Nat.add_sub_cancel]
    ring

/-- **Pointwise Model-Quantile Residual Decomposition (`\label{prop:model_quantile_decomposition}`,
`appendix.tex:138-143`)**: for any $\theta_*, \theta \in [0, 1]$, $t \ge 0$, $\omega \in \Omega$,
and every $q \in (0, 1)$,
$U_t^\theta(q) - V_{t+1}(q) = (1 - \theta)^t (U_0^\theta(q) - U_0(q)) +
(\theta - \theta_*) \sum_{i=1}^t (1 - \theta)^{t-i} F_i(q) - F_{t+1}(q)$. -/
theorem quantile_model_decomposition_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star θ : ℝ}
    (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((wesFilter μ₀_theta θ (fun s ↦ wesObservable E θ_star μ₀ s ω) t :
        ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
      ((wesObservable E θ_star μ₀ (t + 1) ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
      (1 - θ) ^ t *
          (((μ₀_theta : ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
            ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) +
        (θ - θ_star) *
          (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) *
            quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω q) -
        quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) (t + 1) ω q := by
  let F : ℕ → ℝ := fun i ↦
    quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω q
  let Uf : ℕ → ℝ := fun s ↦
    ((wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) s :
      ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  let Up : ℕ → ℝ := fun s ↦
    ((wesPredictor E θ_star μ₀ s ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  let d₀ : ℝ :=
    ((μ₀_theta : ProbabilityMeasure ℝ) : Measure ℝ).quantile q -
      ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  have hdiff : ∀ s : ℕ,
      Uf s - Up s =
        (1 - θ) ^ s * d₀ + (θ - θ_star) * ∑ i ∈ Finset.Icc 1 s, (1 - θ) ^ (s - i) * F i := by
    intro s
    induction s with
    | zero => simp [Uf, Up, d₀]
    | succ s ih =>
        obtain ⟨hV, hU⟩ :=
          quantile_wesProcess_eq E hθ_star μ₀ (Nat.le_add_left 1 s) ω hq0 hq1
        simp only [Nat.add_sub_cancel] at hV hU
        have hUf_succ : Uf (s + 1) = (1 - θ) * Uf s + θ * (Up s + F (s + 1)) := by
          dsimp only [Uf, Up, F]
          rw [wesFilter_succ, quantile_wassersteinInterp_eq _ _ hθ ⟨hq0, hq1⟩, hV]
        have hstep : Uf (s + 1) - Up (s + 1) =
            (1 - θ) * (Uf s - Up s) + (θ - θ_star) * F (s + 1) := by
          rw [hUf_succ, show Up (s + 1) = Up s + θ_star * F (s + 1) from hU]; ring
        have hsum :
            (1 - θ) * (∑ i ∈ Finset.Icc 1 s, (1 - θ) ^ (s - i) * F i) + F (s + 1) =
              ∑ i ∈ Finset.Icc 1 (s + 1), (1 - θ) ^ (s + 1 - i) * F i := by
          rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 s), Nat.sub_self, pow_zero, one_mul,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [← mul_assoc, ← pow_succ' (1 - θ), Nat.succ_sub hi.2]
        rw [hstep, ih, ← hsum, pow_succ']
        ring
  obtain ⟨hV_t1, _⟩ := quantile_wesProcess_eq E hθ_star μ₀ (Nat.le_add_left 1 t) ω hq0 hq1
  simp only [Nat.add_sub_cancel] at hV_t1
  change Uf t - ((wesObservable E θ_star μ₀ (t + 1) ω : ProbabilityMeasure ℝ) :
    Measure ℝ).quantile q = _
  rw [hV_t1]
  change Uf t - (Up t + F (t + 1)) =
    (1 - θ) ^ t * d₀ + (θ - θ_star) * (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * F i) - F (t + 1)
  rw [← sub_sub, hdiff t]

/-- Preservation of atomlessness (`NullSingletonClass`) along `wesPredictor` when $\mu_0$ has no
atoms and $\theta_* \in [0, 1)$. -/
theorem nullSingletonClass_wesPredictor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ : θ_star ∈ Ico (0 : ℝ) 1)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (hμ₀ : NullSingletonClass ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ))
    (t : ℕ) (ω : Ω) :
    NullSingletonClass ((wesPredictor E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ) := by
  induction t with
  | zero => simpa using hμ₀
  | succ t ih =>
      rw [wesPredictor_succ]
      exact MeasureTheory.nullSingletonClass_wassersteinInterp _ _ ih hθ

/-- **Monge-pushforward recursion for the WES predictor (`\label{def:wesp}`, `main.tex:338`)**:
when $\mu_0$ is atomless and $\theta_* \in [0, 1)$, the predictor $\mu_{t+1}(\omega)$ equals the
displacement pushforward $((1 - \theta_*) \mathrm{Id} + \theta_* T_{\mu_t(\omega) \to
\nu_{t+1}(\omega)})_\# \mu_t(\omega)$ along the 1D Monge optimal transport map. -/
theorem coe_wesPredictor_eq_map_mongeTransport1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ}
    (hθ : θ_star ∈ Ico (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (hμ₀ : NullSingletonClass ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ))
    (t : ℕ) (ω : Ω) :
    ((wesPredictor E θ_star μ₀ (t + 1) ω : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((wesPredictor E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ).map
        (fun x ↦ (1 - θ_star) * x +
          θ_star * MeasureTheory.mongeTransport1D
            ((wesPredictor E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ)
            ((wesObservable E θ_star μ₀ (t + 1) ω : ProbabilityMeasure ℝ) : Measure ℝ) x) := by
  have : NullSingletonClass
      ((wesPredictor E θ_star μ₀ t ω : ProbabilityMeasure ℝ) : Measure ℝ) :=
    nullSingletonClass_wesPredictor E hθ μ₀ hμ₀ t ω
  rw [wesPredictor_succ]
  exact MeasureTheory.coe_wassersteinInterp_eq_map_mongeTransport1D _ _ (Ico_subset_Icc_self hθ)

/-- Preservation of atomlessness (`NullSingletonClass`) along `wesFilter` when $\mu_0^\theta$ has
no atoms and $\theta \in [0, 1)$. -/
theorem nullSingletonClass_wesFilter (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (hμ₀ : NullSingletonClass ((μ₀_theta : ProbabilityMeasure ℝ) : Measure ℝ))
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    NullSingletonClass ((wesFilter μ₀_theta θ ν t : ProbabilityMeasure ℝ) : Measure ℝ) := by
  induction t with
  | zero => simpa using hμ₀
  | succ t ih =>
      rw [wesFilter_succ]
      exact MeasureTheory.nullSingletonClass_wassersteinInterp _ _ ih hθ

/-- **Monge-pushforward recursion for the WES filter (`main.tex:436`)**:
when $\mu_0^\theta$ is atomless and $\theta \in [0, 1)$, the filter state $\mu_{t+1}^\theta$
equals $((1 - \theta) \mathrm{Id} + \theta T_{\mu_t^\theta \to \nu_{t+1}})_\# \mu_t^\theta$
along the 1D Monge optimal transport map. -/
theorem coe_wesFilter_eq_map_mongeTransport1D (μ₀_theta : TauCeti.WassersteinSpace 2 ℝ)
    (hμ₀ : NullSingletonClass ((μ₀_theta : ProbabilityMeasure ℝ) : Measure ℝ))
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (ν : ℕ → TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) :
    ((wesFilter μ₀_theta θ ν (t + 1) : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((wesFilter μ₀_theta θ ν t : ProbabilityMeasure ℝ) : Measure ℝ).map
        (fun x ↦ (1 - θ) * x +
          θ * MeasureTheory.mongeTransport1D
            ((wesFilter μ₀_theta θ ν t : ProbabilityMeasure ℝ) : Measure ℝ)
            ((ν (t + 1) : ProbabilityMeasure ℝ) : Measure ℝ) x) := by
  have : NullSingletonClass ((wesFilter μ₀_theta θ ν t : ProbabilityMeasure ℝ) : Measure ℝ) :=
    nullSingletonClass_wesFilter μ₀_theta hμ₀ hθ ν t
  rw [wesFilter_succ]
  exact MeasureTheory.coe_wassersteinInterp_eq_map_mongeTransport1D _ _ (Ico_subset_Icc_self hθ)

end Papers.arxiv_2606_05560
