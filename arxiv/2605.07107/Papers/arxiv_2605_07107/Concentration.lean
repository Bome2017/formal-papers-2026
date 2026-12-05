module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2605_07107.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance

/-!
# Exponential Consistency, Score Linearization, and Sub-Gaussian Moment Convergence of the MLE

Formalizes Theorem 1 and its three-stage proof in Section IV-A of Barnes and Dytso,
*Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator*:
(1) Subsection IV-A-1: KL maximization
of $L(\theta)$ at $\theta_0$, strict gap $\Delta > 0$ on $K \setminus B(\theta_0, \varepsilon)$,
compact $\delta$-net subcover, and exponential tail bound
$P(|\widehat{\theta}_n - \theta_0| \ge \varepsilon) \le C_\varepsilon e^{-c_\varepsilon n}$.
(2) Subsection IV-A-2: score MVT
linearization, empirical score derivative Lipschitz bound, Bartlett's identity
$I_X(\theta_0) = \mathrm{Var}(s_{\theta_0}(X))$, and Slutsky convergence of
$Z_n = \sqrt{I_X(\theta_0) n}(\widehat{\theta}_n - \theta_0)$ to $\mathcal{N}(0, 1)$.
(3) Subsection IV-A-3: good/bad event $L^p$ moment split, $O(1)$ sub-Gaussianity of $Z_n$, and
convergence of moments $\mathbb{E}[|Z_n|^m] \to \mathbb{E}[|Z|^m]$ and
$\mathbb{E}[Z_n^k] \to \mathbb{E}[Z^k]$.

## Main declarations

* Subsection IV-A-1: `Papers.arxiv_2605_07107.expectedLogLikelihood_le_self`,
  `Papers.arxiv_2605_07107.exists_pos_gap_expectedLogLikelihood_diff_ball`,
  `Papers.arxiv_2605_07107.measureReal_abs_sub_ge_le_of_isMLEOn`,
  `Papers.arxiv_2605_07107.HasSubGaussianMoments.measureReal_abs_empiricalAverage_sub_ge_le`,
  `HasSubGaussianLogLikLipschitz.exists_measureReal_abs_sub_ge_le_exp_of_isMLEOn`.
* Subsection IV-A-2: `Papers.arxiv_2605_07107.exists_empScore_eq_add_empScoreDeriv_mul`,
  `Papers.arxiv_2605_07107.modelFisherInfo_eq_variance_scoreFun`,
  `Papers.arxiv_2605_07107.tendstoInDistribution_normalizedMLEError`,
  `Papers.arxiv_2605_07107.tendstoInDistribution_normalizedMLEError_of_isMLEOn`.
* Subsection IV-A-3 & Theorem 1:
  `Papers.arxiv_2605_07107.pow_mul_sqrt_mul_exp_le`,
  `Papers.arxiv_2605_07107.integral_abs_sqrt_mul_sub_rpow_le`,
  `Papers.arxiv_2605_07107.isUniformSubGaussianSeq_normalizedMLEError_of_isMLEOn`,
  `Papers.arxiv_2605_07107.tendsto_moments_of_isUniformSubGaussianSeq`,
  `Papers.arxiv_2605_07107.subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Subsection IV-A-1: Consistency and Uniform Law of Large Numbers -/

/-- For a probability density $f(\theta_0)$ and positive density $f(\theta)$ on $\mathbb{R}$ with
$P_0 = \mathrm{volume.withDensity}(\mathrm{ofReal} \circ f(\theta_0))$,
$L(\theta_0) - L(\theta) = D(f(\cdot \mid \theta_0) \| f(\cdot \mid \theta))$. -/
theorem expectedLogLikelihood_sub_eq_densityKLDiv {f : ℝ → ℝ → ℝ} {θ₀ θ : ℝ}
    {P₀ : Measure ℝ} (hP₀ : P₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f θ₀ x)))
    (hf₀ : IsProbabilityDensity (f θ₀)) (hf_pos : ∀ x, 0 < f θ x)
    (h_int₀ : Integrable (fun x ↦ Real.log (f θ₀ x)) P₀)
    (h_int : Integrable (fun x ↦ Real.log (f θ x)) P₀) :
    expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ = densityKLDiv (f θ₀) (f θ) := by
  obtain ⟨hf₀_nn, hf₀_int, _⟩ := (isProbabilityDensity_iff (f θ₀)).mp hf₀
  rw [expectedLogLikelihood_def, expectedLogLikelihood_def, ← integral_sub h_int₀ h_int,
    densityKLDiv_def, hP₀, integral_withDensity_eq_integral_toReal_smul₀
      (f := fun x ↦ ENNReal.ofReal (f θ₀ x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hf₀_int.aemeasurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf₀_nn x)]
  by_cases hx : f θ₀ x = 0
  · simp [hx]
  · rw [Real.log_div (lt_of_le_of_ne (hf₀_nn x) (Ne.symm hx)).ne' (hf_pos x).ne']

/-- Population log-likelihood maximization at $\theta_0$ via KL divergence non-negativity:
if $f(\theta_0)$ and $f(\theta)$ are positive probability densities on $\mathbb{R}$ with
$P_0 = \mathrm{volume.withDensity}(\mathrm{ofReal} \circ f(\theta_0))$, then
$L(\theta) \le L(\theta_0)$. -/
theorem expectedLogLikelihood_le_self {f : ℝ → ℝ → ℝ} {θ₀ θ : ℝ}
    {P₀ : Measure ℝ} (hP₀ : P₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f θ₀ x)))
    (hf₀ : IsProbabilityDensity (f θ₀)) (hf₀_pos : ∀ x, 0 < f θ₀ x)
    (hf : IsProbabilityDensity (f θ)) (hf_pos : ∀ x, 0 < f θ x)
    (h_int₀ : Integrable (fun x ↦ Real.log (f θ₀ x)) P₀)
    (h_int : Integrable (fun x ↦ Real.log (f θ x)) P₀) :
    expectedLogLikelihood P₀ f θ ≤ expectedLogLikelihood P₀ f θ₀ := by
  obtain ⟨hf₀_nn, hf₀_int, hf₀_one⟩ := (isProbabilityDensity_iff (f θ₀)).mp hf₀
  obtain ⟨_, hf_int, hf_one⟩ := (isProbabilityDensity_iff (f θ)).mp hf
  suffices h_sub_le : expectedLogLikelihood P₀ f θ - expectedLogLikelihood P₀ f θ₀ ≤ 0 by linarith
  rw [expectedLogLikelihood_def, expectedLogLikelihood_def, ← integral_sub h_int h_int₀, hP₀,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (f θ₀ x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hf₀_int.aemeasurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (g := fun x ↦ f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x)))
      (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf₀_nn x)])]
  by_cases h_int_vol : Integrable (fun x ↦ f θ₀ x * (Real.log (f θ x) - Real.log (f θ₀ x))) volume
  · refine (integral_mono h_int_vol (g := fun x ↦ f θ x - f θ₀ x) (hf_int.sub hf₀_int)
      fun x ↦ ?_).trans_eq (by rw [integral_sub hf_int hf₀_int, hf_one, hf₀_one, sub_self])
    have h_log := Real.log_le_sub_one_of_pos (div_pos (hf_pos x) (hf₀_pos x))
    rw [Real.log_div (hf_pos x).ne' (hf₀_pos x).ne'] at h_log
    linarith [mul_le_mul_of_nonneg_left h_log (hf₀_nn x), mul_div_cancel₀ (f θ x) (hf₀_pos x).ne']
  · rw [integral_undef h_int_vol]

/-- On $K' = K \setminus \mathrm{Metric.ball}\,\theta_0\,\varepsilon$ ($\varepsilon > 0$) inside a
compact domain $K \subseteq \mathbb{R}$, if $K'$ is nonempty, $L$ is continuous on $K$, and
$L(\theta) < L(\theta_0)$ on $K \setminus \{\theta_0\}$, then $D = \max_{\theta \in K'} L(\theta)$
is achieved on $K'$ and $\Delta = L(\theta_0) - D > 0$ satisfies $L \le L(\theta_0) - \Delta$. -/
theorem exists_pos_gap_expectedLogLikelihood_diff_ball {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) {K : Set ℝ} {θ₀ ε : ℝ}
    (hK_compact : IsCompact K) (hε : 0 < ε) (hK'_nonempty : (K \ Metric.ball θ₀ ε).Nonempty)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀) :
    ∃ D Δ : ℝ,
      (∃ θ_max ∈ K \ Metric.ball θ₀ ε, expectedLogLikelihood P₀ f θ_max = D ∧
        ∀ θ ∈ K \ Metric.ball θ₀ ε, expectedLogLikelihood P₀ f θ ≤ D) ∧
      Δ = expectedLogLikelihood P₀ f θ₀ - D ∧ 0 < Δ ∧
      ∀ θ ∈ K \ Metric.ball θ₀ ε,
        expectedLogLikelihood P₀ f θ ≤ expectedLogLikelihood P₀ f θ₀ - Δ := by
  obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ :=
    (hK_compact.diff Metric.isOpen_ball).exists_isMaxOn hK'_nonempty (hL_cont.mono Set.sdiff_subset)
  have h_le_D : ∀ θ ∈ K \ Metric.ball θ₀ ε,
      expectedLogLikelihood P₀ f θ ≤ expectedLogLikelihood P₀ f θ_max := fun θ hθ ↦ hθ_max hθ
  exact ⟨expectedLogLikelihood P₀ f θ_max,
    expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ_max,
    ⟨θ_max, hθ_max_mem, rfl, h_le_D⟩, rfl,
    sub_pos.mpr (h_ident θ_max hθ_max_mem.1 (fun h ↦ hθ_max_mem.2 (h ▸ Metric.mem_ball_self hε))),
    fun θ hθ ↦ by linarith [h_le_D θ hθ]⟩

/-- Under $|\log f(x \mid \theta) - \log f(x \mid \theta')| \le H(x)|\theta - \theta'|$ on $K$, for
any $n \ge 1$ and $\theta, \theta' \in K$,
$|L_n(\theta) - L_n(\theta')| \le (\frac{1}{n} \sum_{i=1}^n H(X_i)) |\theta - \theta'|$. -/
theorem abs_normLogLikelihood_sub_le {X : Type*} {K : Set ℝ} {f : ℝ → X → ℝ} {H : X → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (samples : Fin n → X)
    (h_lip : ∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|)
    {θ θ' : ℝ} (hθ : θ ∈ K) (hθ' : θ' ∈ K) :
    |normLogLikelihood f n samples θ - normLogLikelihood f n samples θ'| ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, H (samples i)) * |θ - θ'| := by
  have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_pos.mpr hn).le
  rw [normLogLikelihood_def, normLogLikelihood_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hn_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ h_lip θ hθ θ' hθ' (samples i)).trans_eq
      (Finset.sum_mul _ _ _).symm)) hn_inv

/-- If $H(x) \ge 0$, $|\log f(x \mid \theta) - \log f(x \mid \theta')| \le H(x)|\theta - \theta'|$
on $K$, and $|\theta| \le B$ on $K$, then for $n \ge 1$ and $\theta, \theta_0 \in K$,
$L_n(\theta) - L_n(\theta_0) \le \frac{2B}{n} \sum_{i=1}^n H(X_i)$. -/
theorem normLogLikelihood_sub_le_two_mul_bound {X : Type*} {K : Set ℝ} {f : ℝ → X → ℝ}
    {H : X → ℝ} {B : ℝ} {n : ℕ} (hn : 1 ≤ n) (samples : Fin n → X) (hH_nonneg : ∀ x, 0 ≤ H x)
    (h_lip : ∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|)
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) {θ θ₀ : ℝ} (hθ : θ ∈ K) (hθ₀ : θ₀ ∈ K) :
    normLogLikelihood f n samples θ - normLogLikelihood f n samples θ₀ ≤
      2 * B * (n : ℝ)⁻¹ * ∑ i : Fin n, H (samples i) := by
  have h_sum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, H (samples i) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hH_nonneg _)
  have h_dist : |θ - θ₀| ≤ 2 * B :=
    (abs_sub θ θ₀).trans ((add_le_add (hK_bdd θ hθ) (hK_bdd θ₀ hθ₀)).trans_eq (by ring))
  exact ((le_abs_self _).trans (abs_normLogLikelihood_sub_le hn samples h_lip hθ hθ₀)).trans
    ((mul_le_mul_of_nonneg_left h_dist h_sum_nn).trans_eq (by ring))

/-- For any compact $K \subseteq \mathbb{R}$, $\varepsilon \in \mathbb{R}$, and $\delta > 0$,
$K' = K \setminus \mathrm{Metric.ball}\,\theta_0\,\varepsilon$ admits a finite $\delta$-net
$F \subseteq K'$ covering $K'$. -/
theorem exists_finite_subcover_diff_ball {K : Set ℝ} (hK_compact : IsCompact K)
    (θ₀ ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ K \ Metric.ball θ₀ ε ∧
      K \ Metric.ball θ₀ ε ⊆ ⋃ θ_i ∈ F, Metric.ball θ_i δ := by
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ :=
    (hK_compact.diff Metric.isOpen_ball).elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball) (fun _ hθ ↦ Set.mem_biUnion hθ (Metric.mem_ball_self hδ))
  exact ⟨hb_fin.toFinset, by simpa using hb_sub, by simpa using hb_cov⟩

/-- Deterministic net comparison on $K' = K \setminus \mathrm{Metric.ball}\,\theta_0\,\varepsilon$
(lines 549–560): if $K'$ is covered by $\delta$-balls around $F$,
$L(\theta_0) - L(\theta_i) \ge \Delta$ on $F$, the local empirical oscillation on $K'$ within
radius $\delta$ of $F$ is $< \Delta / 2$, and the empirical-population deviation on $F$ is
$\le \Delta / 2$, then $L_n(\theta) < L_n(\theta_0)$ for all $\theta \in K'$. -/
theorem normLogLikelihood_lt_of_net_approx {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} {K : Set ℝ} {f : ℝ → X → ℝ} {n : ℕ} (samples : Fin n → X)
    {θ₀ ε δ Δ : ℝ} {F : Finset ℝ}
    (h_cover : K \ Metric.ball θ₀ ε ⊆ ⋃ θ_i ∈ F, Metric.ball θ_i δ)
    (h_gap : ∀ θ_i ∈ F, Δ ≤ expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ_i)
    (h_osc : ∀ θ ∈ K \ Metric.ball θ₀ ε, ∀ θ_i ∈ F, |θ - θ_i| < δ →
      |normLogLikelihood f n samples θ - normLogLikelihood f n samples θ_i| < Δ / 2)
    (h_dev : ∀ θ_i ∈ F,
      |(normLogLikelihood f n samples θ_i - expectedLogLikelihood P₀ f θ_i) -
        (normLogLikelihood f n samples θ₀ - expectedLogLikelihood P₀ f θ₀)| ≤ Δ / 2)
    {θ : ℝ} (hθ : θ ∈ K \ Metric.ball θ₀ ε) :
    normLogLikelihood f n samples θ < normLogLikelihood f n samples θ₀ := by
  have h_mem := h_cover hθ
  simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at h_mem
  obtain ⟨θ_i, hθ_i_mem, hθ_dist⟩ := h_mem
  linarith [(le_abs_self _).trans_lt (h_osc θ hθ θ_i hθ_i_mem hθ_dist),
    (le_abs_self _).trans (h_dev θ_i hθ_i_mem), h_gap θ_i hθ_i_mem]

/-- If $\widehat{\theta}_n$ is an MLE on $K$ (`IsMLEOn K f n samples θ_hat`) with $\theta_0 \in K$,
and the net approximation hypotheses of `normLogLikelihood_lt_of_net_approx` hold at $\omega$, then
$|\widehat{\theta}_n(\omega) - \theta_0| < \varepsilon$ (`\label{eq:ulln}`, line 562). -/
theorem abs_sub_lt_of_isMLEOn_of_net_approx {Ω X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} {K : Set ℝ} {f : ℝ → X → ℝ} {n : ℕ} {samples : Ω → Fin n → X}
    {θ_hat : Ω → ℝ} {θ₀ ε δ Δ : ℝ} {F : Finset ℝ}
    (h_mle : IsMLEOn K f n samples θ_hat) (hθ₀ : θ₀ ∈ K)
    (h_cover : K \ Metric.ball θ₀ ε ⊆ ⋃ θ_i ∈ F, Metric.ball θ_i δ)
    (h_gap : ∀ θ_i ∈ F, Δ ≤ expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ_i)
    {ω : Ω}
    (h_osc : ∀ θ ∈ K \ Metric.ball θ₀ ε, ∀ θ_i ∈ F, |θ - θ_i| < δ →
      |normLogLikelihood f n (samples ω) θ - normLogLikelihood f n (samples ω) θ_i| < Δ / 2)
    (h_dev : ∀ θ_i ∈ F,
      |(normLogLikelihood f n (samples ω) θ_i - expectedLogLikelihood P₀ f θ_i) -
        (normLogLikelihood f n (samples ω) θ₀ - expectedLogLikelihood P₀ f θ₀)| ≤ Δ / 2) :
    |θ_hat ω - θ₀| < ε := by
  obtain ⟨h_in_K, h_max⟩ := (isMLEOn_iff K f n samples θ_hat).mp h_mle ω
  by_contra h_not_lt
  exact not_le_of_gt (normLogLikelihood_lt_of_net_approx (samples ω) h_cover h_gap h_osc h_dev
    ⟨h_in_K, by simpa only [Metric.mem_ball, Real.dist_eq] using h_not_lt⟩) (h_max θ₀ hθ₀)

/-- Union bound over the finite $\delta$-net $F$ for the empirical-population log-likelihood
deviation event (`\label{eq:event}`, lines 545–548). -/
theorem measureReal_biUnion_net_deviation_le {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω}
    (P₀ : Measure X) (f : ℝ → X → ℝ) (n : ℕ) (samples : Ω → Fin n → X) (θ₀ Δ c : ℝ) (F : Finset ℝ)
    (h_tail : ∀ θ_i ∈ F,
      P.real {ω | Δ / 2 <
        |(normLogLikelihood f n (samples ω) θ_i - expectedLogLikelihood P₀ f θ_i) -
          (normLogLikelihood f n (samples ω) θ₀ - expectedLogLikelihood P₀ f θ₀)|} ≤
        2 * Real.exp (-c * (n : ℝ) * Δ ^ 2)) :
    P.real (⋃ θ_i ∈ F, {ω | Δ / 2 <
      |(normLogLikelihood f n (samples ω) θ_i - expectedLogLikelihood P₀ f θ_i) -
        (normLogLikelihood f n (samples ω) θ₀ - expectedLogLikelihood P₀ f θ₀)|}) ≤
      2 * (F.card : ℝ) * Real.exp (-c * (n : ℝ) * Δ ^ 2) :=
  (measureReal_biUnion_finset_le F _).trans
    ((Finset.sum_le_sum h_tail).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring))

/-- Exponential consistency tail bound for the MLE (`\label{eq:ulln}`, lines 561–563): under the
$\delta$-net covering of $K' = K \setminus \mathrm{Metric.ball}\,\theta_0\,\varepsilon$, population
gap $\Delta$, local oscillation modulus on $K'$, and sub-Gaussian tail bound on $F$,
$\mathbb{P}(|\widehat{\theta}_n - \theta_0| \ge \varepsilon) \le
2 (\mathrm{card}\,F) \exp(-c n \Delta^2)$. -/
theorem measureReal_abs_sub_ge_le_of_isMLEOn {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {P₀ : Measure X} {K : Set ℝ} {f : ℝ → X → ℝ} {n : ℕ} {samples : Ω → Fin n → X}
    {θ_hat : Ω → ℝ} {θ₀ ε δ Δ c : ℝ} {F : Finset ℝ}
    (h_mle : IsMLEOn K f n samples θ_hat) (hθ₀ : θ₀ ∈ K)
    (h_cover : K \ Metric.ball θ₀ ε ⊆ ⋃ θ_i ∈ F, Metric.ball θ_i δ)
    (h_gap : ∀ θ_i ∈ F, Δ ≤ expectedLogLikelihood P₀ f θ₀ - expectedLogLikelihood P₀ f θ_i)
    (h_osc : ∀ ω, ∀ θ ∈ K \ Metric.ball θ₀ ε, ∀ θ_i ∈ F, |θ - θ_i| < δ →
      |normLogLikelihood f n (samples ω) θ - normLogLikelihood f n (samples ω) θ_i| < Δ / 2)
    (h_tail : ∀ θ_i ∈ F,
      P.real {ω | Δ / 2 <
        |(normLogLikelihood f n (samples ω) θ_i - expectedLogLikelihood P₀ f θ_i) -
          (normLogLikelihood f n (samples ω) θ₀ - expectedLogLikelihood P₀ f θ₀)|} ≤
        2 * Real.exp (-c * (n : ℝ) * Δ ^ 2)) :
    P.real {ω | ε ≤ |θ_hat ω - θ₀|} ≤
      2 * (F.card : ℝ) * Real.exp (-c * (n : ℝ) * Δ ^ 2) := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    (measureReal_biUnion_net_deviation_le P₀ f n samples θ₀ Δ c F h_tail)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  by_contra! h_dev
  exact not_lt_of_ge hω
    (abs_sub_lt_of_isMLEOn_of_net_approx h_mle hθ₀ h_cover h_gap (h_osc ω) h_dev)

/-- Sub-Gaussian empirical average tail bound for i.i.d. observations: if
`HasSubGaussianMoments g P₀ σ_g` with $\sigma_g > 0$, then for $n \ge 1$ i.i.d. samples from
$P_0$ and $t \ge 0$, $\mathbb{P}(|\frac{1}{n} \sum_{i=1}^n g(X_i) - \int g\,dP_0| \ge t) \le
2 \exp(-t^2 n / (256 \sigma_g^2))$. -/
theorem HasSubGaussianMoments.measureReal_abs_empiricalAverage_sub_ge_le
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} {σ_g : ℝ} (hσ_g : 0 < σ_g) (hg : HasSubGaussianMoments g P₀ σ_g)
    {n : ℕ} (hn : 1 ≤ n) {samples : Ω → Fin n → X}
    (h_indep : iIndepFun (fun (i : Fin n) ω ↦ samples ω i) P)
    (h_law : ∀ i : Fin n, HasLaw (fun ω ↦ samples ω i) P₀ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀|} ≤
      2 * Real.exp (-t ^ 2 * (n : ℝ) / (256 * σ_g ^ 2)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure P := ⟨by
    have h1 : (P.map (fun ω ↦ samples ω ⟨0, hn⟩)) Set.univ = 1 := by
      rw [(h_law ⟨0, hn⟩).map_eq, measure_univ]
    rwa [Measure.map_apply_of_aemeasurable (h_law ⟨0, hn⟩).aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at h1⟩
  have h_mean_le : |∫ y, g y ∂P₀| ≤ σ_g := (by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g :
      |∫ y, g y ∂P₀| ≤ ∫ y, |g y| ∂P₀).trans (by
    simpa only [Real.rpow_one, div_one, Real.sqrt_one, mul_one] using
      hg.rpow_integral_abs_rpow_le (p := 1) le_rfl)
  let g_c : X → ℝ := fun x ↦ g x - ∫ y, g y ∂P₀
  have hg_c : HasSubGaussianMoments g_c P₀ (2 * σ_g) := by
    simpa only [g_c, sub_eq_add_neg, two_mul] using hg.add
      (isSubgaussianMomentBounded_of_abs_le aemeasurable_const hσ_g.le
        (ae_of_all P₀ fun _ ↦ by simpa only [abs_neg] using h_mean_le))
  let c₀ : ℝ≥0 := ⟨32 * (2 * σ_g) ^ 2, by positivity⟩
  have hg_c_mgf : HasSubgaussianMGF g_c c₀ P₀ :=
    hg_c.hasSubgaussianMGF_of_integral_eq_zero (by
      dsimp only [g_c]; rw [integral_sub hg.integrable (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self])
  have h_sum := HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp₀ (fun _ ↦ g_c) (fun i ↦ (h_law i).aemeasurable)
      (fun i ↦ (h_law i).map_eq.symm ▸ hg_c_mgf.aemeasurable))
    (s := Finset.univ) fun i _ ↦ HasSubgaussianMGF.of_map (X := g_c) (h_law i).aemeasurable
      ((h_law i).map_eq.symm ▸ hg_c_mgf)
  rw [show {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀|} =
      {ω | (n : ℝ) * t ≤ |∑ i : Fin n, g_c (samples ω i)|} by
    ext ω; simp only [Set.mem_ofPred_eq, g_c, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀ =
        (n : ℝ)⁻¹ * (∑ i : Fin n, g (samples ω i) - (n : ℝ) * ∫ x, g x ∂P₀) by
      rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀' hn_pos]]
  refine (measureReal_abs_ge_le_two_mul_exp_of_hasSubgaussianMGF h_sum
    (mul_nonneg hn_pos.le ht)).trans_eq ?_
  have hc₀ : (c₀ : ℝ) = 32 * (2 * σ_g) ^ 2 := rfl
  congr 2; rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hc₀]
  have : σ_g ≠ 0 := hσ_g.ne'; have : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring

/-- Exponential consistency of the maximum likelihood estimator directly from Assumption 1
(`HasSubGaussianLogLikLipschitz`) and `IsMLEOn` (Subsection IV-A-1,
lines 508–564): for every $\varepsilon > 0$ there exist $C_\varepsilon, c_\varepsilon > 0$ such that
$\mathbb{P}(|\widehat{\theta}_n - \theta_0| \ge \varepsilon) \le
C_\varepsilon \exp(-c_\varepsilon n)$ for all $n \ge 1$. -/
theorem HasSubGaussianLogLikLipschitz.exists_measureReal_abs_sub_ge_le_exp_of_isMLEOn
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K : Set ℝ} {f : ℝ → X → ℝ} {H : X → ℝ} {σ_H θ₀ : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ}
    (hK_compact : IsCompact K) (hθ₀ : θ₀ ∈ K)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > 0, ∃ c_ε > 0, ∀ n ≥ 1,
      (P n).real {ω | ε ≤ |θ_hat n ω - θ₀|} ≤ C_ε * Real.exp (-c_ε * (n : ℝ)) := by
  by_cases hK'_ne : (K \ Metric.ball θ₀ ε).Nonempty
  · obtain ⟨D, Δ, _, _, hΔ_pos, h_gap⟩ :=
      exists_pos_gap_expectedLogLikelihood_diff_ball P₀ f hK_compact hε hK'_ne hL_cont h_ident
    obtain ⟨hH_nonneg, h_lip, hσ_H, hH_subg⟩ := h_subg
    let M_H : ℝ := (∫ x, H x ∂P₀) + 1
    have hM_H_pos : 0 < M_H := by linarith [integral_nonneg (μ := P₀) (f := H) hH_nonneg]
    let δ : ℝ := Δ / (2 * M_H)
    obtain ⟨F, hF_sub, h_cover⟩ := exists_finite_subcover_diff_ball hK_compact θ₀ ε
      (δ := δ) (div_pos hΔ_pos (mul_pos two_pos hM_H_pos))
    obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_ball θ₀
    let R₀ : ℝ := max R 1; have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let g_θ : ℝ → X → ℝ := fun θ x ↦ Real.log (f θ x) - Real.log (f θ₀ x)
    have hg_subg : ∀ θ ∈ K, HasSubGaussianMoments (g_θ θ) P₀ (R₀ * σ_H) := fun θ hθ ↦
      HasSubGaussianMoments.of_abs_le_mul hH_subg ((h_log_meas θ hθ).sub (h_log_meas θ₀ hθ₀))
        hR₀_pos.le (ae_of_all P₀ fun x ↦ (h_lip θ hθ θ₀ hθ₀ x).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((Real.dist_eq θ θ₀ ▸ Metric.mem_ball.mp (hR hθ)).le.trans (le_max_left R 1))
            (hH_nonneg x)))
    have h_int₀ : Integrable (fun x ↦ Real.log (f θ₀ x)) P₀ := by
      by_contra h_not; obtain ⟨θ₁, hθ₁_K, hθ₁_ball⟩ := hK'_ne
      have h_not₁ : ¬ Integrable (fun x ↦ Real.log (f θ₁ x)) P₀ := fun h₁ ↦
        h_not ((h₁.sub (hg_subg θ₁ hθ₁_K).integrable).congr
          (ae_of_all P₀ fun _ ↦ by dsimp [g_θ]; ring))
      have h_lt := h_ident θ₁ hθ₁_K (fun h_eq ↦ hθ₁_ball (h_eq ▸ Metric.mem_ball_self hε))
      rw [expectedLogLikelihood_def, expectedLogLikelihood_def, integral_undef h_not₁,
        integral_undef h_not] at h_lt; exact lt_irrefl 0 h_lt
    have h_int : ∀ θ ∈ K, Integrable (fun x ↦ Real.log (f θ x)) P₀ := fun θ hθ ↦
      ((hg_subg θ hθ).integrable.add h_int₀).congr (ae_of_all P₀ fun _ ↦ by dsimp [g_θ]; ring)
    let c_H : ℝ := 1 ^ 2 / (256 * σ_H ^ 2); let c_F : ℝ := (Δ / 2) ^ 2 / (256 * (R₀ * σ_H) ^ 2)
    let c_ε : ℝ := min c_H c_F; let C_ε : ℝ := 2 * ((F.card : ℝ) + 1)
    refine ⟨C_ε, by positivity, c_ε, lt_min (by positivity) (by positivity), fun n hn ↦ ?_⟩
    let E_H : Set (Ω n) := {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H (samples n ω i) - ∫ x, H x ∂P₀|}
    let E_F : ℝ → Set (Ω n) := fun θ_i ↦ {ω | Δ / 2 ≤
      |(normLogLikelihood f n (samples n ω) θ_i - expectedLogLikelihood P₀ f θ_i) -
        (normLogLikelihood f n (samples n ω) θ₀ - expectedLogLikelihood P₀ f θ₀)|}
    have h_sub : {ω | ε ≤ |θ_hat n ω - θ₀|} ⊆ E_H ∪ ⋃ θ_i ∈ F, E_F θ_i := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, E_H, E_F] at hω ⊢
      by_contra! h_good
      have h_H_le : (n : ℝ)⁻¹ * ∑ i : Fin n, H (samples n ω i) ≤ M_H := by
        dsimp [M_H]; linarith [(abs_lt.mp h_good.1).2]
      exact not_lt_of_ge hω (abs_sub_lt_of_isMLEOn_of_net_approx (h_mle n hn) hθ₀ h_cover
        (fun θ_i hθ_i ↦ by linarith [h_gap θ_i (hF_sub hθ_i)])
        (fun θ hθ θ_i hθ_i h_dist ↦
          (abs_normLogLikelihood_sub_le hn (samples n ω) h_lip hθ.1 (hF_sub hθ_i).1).trans_lt
            (((mul_le_mul_of_nonneg_right h_H_le (abs_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left h_dist hM_H_pos)).trans_eq
                (by dsimp [δ]; field_simp [hM_H_pos.ne'])))
        (fun θ_i hθ_i ↦ (h_good.2 θ_i hθ_i).le))
    have h_prob_H : (P n).real E_H ≤ 2 * Real.exp (-c_ε * (n : ℝ)) :=
      (HasSubGaussianMoments.measureReal_abs_empiricalAverage_sub_ge_le hσ_H hH_subg hn
        (h_indep n hn) (h_law n hn) zero_le_one).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [show -1 ^ 2 * (n : ℝ) / (256 * σ_H ^ 2) = -c_H * (n : ℝ) by dsimp [c_H]; ring]
          nlinarith [min_le_left c_H c_F, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) zero_le_two)
    have h_prob_F : ∀ θ_i ∈ F, (P n).real (E_F θ_i) ≤ 2 * Real.exp (-c_ε * (n : ℝ)) := by
      intro θ_i hθ_i; have hθ_i_K : θ_i ∈ K := (hF_sub hθ_i).1
      rw [show E_F θ_i = {ω | Δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, g_θ θ_i (samples n ω j) -
          ∫ x, g_θ θ_i x ∂P₀|} by
        ext ω; simp only [E_F, Set.mem_ofPred_eq, normLogLikelihood_def, expectedLogLikelihood_def,
          g_θ, Finset.sum_sub_distrib, mul_sub]
        rw [integral_sub (h_int θ_i hθ_i_K) h_int₀]; ring_nf]
      exact (HasSubGaussianMoments.measureReal_abs_empiricalAverage_sub_ge_le
        (mul_pos hR₀_pos hσ_H) (hg_subg θ_i hθ_i_K) hn (h_indep n hn) (h_law n hn)
        (half_pos hΔ_pos).le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [show -(Δ / 2) ^ 2 * (n : ℝ) / (256 * (R₀ * σ_H) ^ 2) = -c_F * (n : ℝ) by
            dsimp [c_F]; ring]
          nlinarith [min_le_right c_H c_F, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) zero_le_two)
    exact (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add le_rfl (measureReal_biUnion_finset_le F E_F)).trans
        ((add_le_add h_prob_H (Finset.sum_le_sum h_prob_F)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [C_ε]; ring))))
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn ↦ ?_⟩
    rw [show {ω | ε ≤ |θ_hat n ω - θ₀|} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      by_contra! h_ge; exact hK'_ne ⟨θ_hat n ω, (h_mle n hn ω).1, by
        simp only [Metric.mem_ball, Real.dist_eq, not_lt]; exact h_ge⟩,
      measureReal_empty]; positivity

/-! ### 2. Subsection IV-A-2: Score Linearization, Bartlett Identity, and Normal Convergence -/

/-- Mean-value theorem linearization of the empirical score (line 569): if each sample score
$u \mapsto s_u(X_i)$ is differentiable on $\mathrm{uIcc}\,\theta_0\,\theta_1$, then there exists
$\theta^c \in \mathrm{uIcc}\,\theta_0\,\theta_1$ with
$|\theta^c - \theta_0| \le |\theta_1 - \theta_0|$ and
$L'_n(\theta_1) = L'_n(\theta_0) + L''_n(\theta^c)(\theta_1 - \theta_0)$. -/
theorem exists_empScore_eq_add_empScoreDeriv_mul {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ₀ θ₁ : ℝ)
    (h_diff : ∀ i : Fin n, ∀ u ∈ Set.uIcc θ₀ θ₁,
      DifferentiableAt ℝ (fun v ↦ scoreFun f v (samples i)) u) :
    ∃ θ_c ∈ Set.uIcc θ₀ θ₁, |θ_c - θ₀| ≤ |θ₁ - θ₀| ∧
      empScore f n samples θ₁ =
        empScore f n samples θ₀ + empScoreDeriv f n samples θ_c * (θ₁ - θ₀) := by
  have h_deriv (u : ℝ) (hu : u ∈ Set.uIcc θ₀ θ₁) :
      HasDerivAt (empScore f n samples) (empScoreDeriv f n samples u) u :=
    hasDerivAt_empScore f n samples u (fun i ↦ h_diff i u hu)
  have h_dist (θ_c : ℝ) (hθ_c : θ_c ∈ Set.uIcc θ₀ θ₁) : |θ_c - θ₀| ≤ |θ₁ - θ₀| := by
    rcases Set.mem_uIcc.mp hθ_c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
  have h_mvt {a b : ℝ} (hab : a < b) (h_eq : Set.uIcc θ₀ θ₁ = Set.Icc a b) :
      ∃ θ_c ∈ Set.uIcc θ₀ θ₁,
        empScore f n samples b - empScore f n samples a =
          empScoreDeriv f n samples θ_c * (b - a) := by
    obtain ⟨θ_c, hIoo, h_slope⟩ := exists_hasDerivAt_eq_slope (empScore f n samples)
      (empScoreDeriv f n samples) hab
      (fun u hu ↦ (h_deriv u (h_eq.symm ▸ hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ h_deriv u (h_eq.symm ▸ Set.Ioo_subset_Icc_self hu))
    exact ⟨θ_c, h_eq.symm ▸ Set.Ioo_subset_Icc_self hIoo,
      (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp h_slope.symm⟩
  rcases lt_trichotomy θ₀ θ₁ with h_lt | rfl | h_gt
  · obtain ⟨θ_c, hm, he⟩ := h_mvt h_lt (Set.uIcc_of_le h_lt.le)
    exact ⟨θ_c, hm, h_dist θ_c hm, by linarith⟩
  · exact ⟨θ₀, Set.left_mem_uIcc, by simp, by ring⟩
  · obtain ⟨θ_c, hm, he⟩ := h_mvt h_gt (Set.uIcc_of_ge h_gt.le)
    exact ⟨θ_c, hm, h_dist θ_c hm, by linarith⟩

/-- Linearized score-ratio identity for the scaled MLE error (`\label{eq:mleform}`, line 574):
$\sqrt{n}(\widehat{\theta}_n(\omega) - \theta_0) =
-\sqrt{n}\,L'_n(\theta_0) / L''_n(\theta^c_n(\omega))$. -/
theorem sqrt_mul_sub_eq_neg_div_empScoreDeriv {Ω X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Ω → Fin n → X) (θ₀ : ℝ) (θ_hat θ_c : Ω → ℝ) {ω : Ω}
    (h_mvt : empScore f n (samples ω) (θ_hat ω) =
      empScore f n (samples ω) θ₀ + empScoreDeriv f n (samples ω) (θ_c ω) * (θ_hat ω - θ₀))
    (h_zero : empScore f n (samples ω) (θ_hat ω) = 0)
    (h_ne : empScoreDeriv f n (samples ω) (θ_c ω) ≠ 0) :
    Real.sqrt (n : ℝ) * (θ_hat ω - θ₀) =
      -(Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀ /
        empScoreDeriv f n (samples ω) (θ_c ω)) := by
  rw [eq_div_of_mul_eq h_ne (by linarith :
    (θ_hat ω - θ₀) * empScoreDeriv f n (samples ω) (θ_c ω) = -empScore f n (samples ω) θ₀)]; ring

/-- Studentized ratio decomposition of `normalizedMLEError` (`\label{eq:mleform}`, lines 574–591):
$Z_n(\omega) = (\sqrt{n}\,L'_n(\theta_0) / \sqrt{I_0}) / (-L''_n(\theta^c_n(\omega)) / I_0)$. -/
theorem normalizedMLEError_eq_div_neg_empScoreDeriv {Ω X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Ω → Fin n → X) {I₀ : ℝ} (hI₀ : 0 < I₀) (θ₀ : ℝ) (θ_hat θ_c : Ω → ℝ) {ω : Ω}
    (h_mvt : empScore f n (samples ω) (θ_hat ω) =
      empScore f n (samples ω) θ₀ + empScoreDeriv f n (samples ω) (θ_c ω) * (θ_hat ω - θ₀))
    (h_zero : empScore f n (samples ω) (θ_hat ω) = 0)
    (h_ne : empScoreDeriv f n (samples ω) (θ_c ω) ≠ 0) :
    normalizedMLEError I₀ θ₀ n θ_hat ω =
      (Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀ / Real.sqrt I₀) /
        (-empScoreDeriv f n (samples ω) (θ_c ω) / I₀) := by
  have hsqrt : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hI₀
  rw [normalizedMLEError_def, Real.sqrt_mul hI₀.le, mul_assoc,
    sqrt_mul_sub_eq_neg_div_empScoreDeriv f n samples θ₀ θ_hat θ_c h_mvt h_zero h_ne]
  have h_alg : Real.sqrt I₀ * -(Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀ /
      empScoreDeriv f n (samples ω) (θ_c ω)) =
    (Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀ / Real.sqrt I₀) /
      (-empScoreDeriv f n (samples ω) (θ_c ω) / (Real.sqrt I₀ * Real.sqrt I₀)) := by
    field_simp [hsqrt.ne', h_ne]
  rwa [Real.mul_self_sqrt hI₀.le] at h_alg

/-- Normalized sum representation of the scaled empirical score (line 578): for $n \ge 1$,
$\sqrt{n}\,L'_n(\theta_0) = \frac{1}{\sqrt{n}} \sum_{i=1}^n s_{\theta_0}(X_i)$. -/
theorem sqrt_mul_empScore_eq {X : Type*} (f : ℝ → X → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (samples : Fin n → X) (θ₀ : ℝ) :
    Real.sqrt (n : ℝ) * empScore f n samples θ₀ =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, scoreFun f θ₀ (samples i) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empScore_def, ← mul_assoc]; congr 1
  nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
  rw [mul_inv, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hn_pos).ne']

/-- Under Assumption 1 (`HasSubGaussianLogLikLipschitz P₀ K f H σ_H`), when
$K \in \mathcal{N}(\theta_0)$ and the score $s_{\theta_0}$ has zero mean under $P_0$, the scaled
empirical score $\sqrt{n}\,L'_n(\theta_0)$ for $n \ge 1$ i.i.d. samples from $P_0$ satisfies
`HasSubGaussianMoments` with sample-size-independent parameter $8\sqrt{2}\,\sigma_H$. -/
theorem HasSubGaussianLogLikLipschitz.isSubgaussianMomentBounded_sqrt_mul_empScore
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {K : Set ℝ} {f : ℝ → X → ℝ} {H : X → ℝ} {σ_H θ₀ : ℝ}
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H) (hK : K ∈ 𝓝 θ₀)
    (h_diff : ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ₀)
    (h_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    {n : ℕ} (hn : 1 ≤ n) {samples : Ω → Fin n → X}
    (h_indep : iIndepFun (fun (i : Fin n) ω ↦ samples ω i) P)
    (h_law : ∀ i : Fin n, HasLaw (fun ω ↦ samples ω i) P₀ P) :
    HasSubGaussianMoments
      (fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀) P (8 * Real.sqrt 2 * σ_H) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; have hσ_H : 0 < σ_H := h_subg.2.2.1
  let c₀ : ℝ≥0 := ⟨32 * σ_H ^ 2, by positivity⟩
  have h_mgf₀ : HasSubgaussianMGF (scoreFun f θ₀) c₀ P₀ :=
    (h_subg.isSubgaussianMomentBounded_scoreFun hK h_diff
      h_meas).hasSubgaussianMGF_of_integral_eq_zero h_mean
  have h_sum := (HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp₀ (fun _ ↦ scoreFun f θ₀) (fun i ↦ (h_law i).aemeasurable)
      (fun i ↦ (h_law i).map_eq.symm ▸ h_meas)) (s := Finset.univ) fun i _ ↦
    HasSubgaussianMGF.of_map (X := scoreFun f θ₀) (h_law i).aemeasurable
      ((h_law i).map_eq.symm ▸ h_mgf₀)).const_mul (Real.sqrt (n : ℝ))⁻¹
  let a_n : ℝ≥0 := ⟨(Real.sqrt (n : ℝ))⁻¹ ^ 2, sq_nonneg _⟩
  change HasSubgaussianMGF _ (a_n * ∑ _i : Fin n, c₀) P at h_sum
  rw [NNReal.eq (by
    rw [NNReal.coe_mul, NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (a_n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ ^ 2 from rfl, inv_pow,
      Real.sq_sqrt hn_pos.le, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] :
    ((a_n * ∑ _i : Fin n, c₀ : ℝ≥0) : ℝ) = (c₀ : ℝ))] at h_sum
  have h_bdd := hasSubGaussianMoments_of_hasSubgaussianMGF h_sum
  rw [show 2 * Real.sqrt (c₀ : ℝ) = 8 * Real.sqrt 2 * σ_H by
    rw [show (c₀ : ℝ) = (4 * σ_H) ^ 2 * 2 by change 32 * σ_H ^ 2 = _; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring] at h_bdd
  exact h_bdd.congr (ae_of_all P fun ω ↦ (sqrt_mul_empScore_eq f hn (samples ω) θ₀).symm)

/-- Empirical score derivative Lipschitz bound (`\label{eq:Lipshitz_sec_der_log_like}`,
lines 583–585): if $|s'_{\theta_0}(x) - s'_\theta(x)| \le \bar{H}(x)|\theta - \theta_0|$ on $K$,
then for $n \ge 1$ and $\theta^c \in K$,
$|L''_n(\theta^c) - L''_n(\theta_0)| \le
|\theta^c - \theta_0|\,\frac{1}{n} \sum_{i=1}^n \bar{H}(X_i)$. -/
theorem abs_empScoreDeriv_sub_le {X : Type*} {K : Set ℝ} {f : ℝ → X → ℝ} {H_bar : X → ℝ}
    {θ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (samples : Fin n → X)
    (h_lip : ∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|)
    {θ_c : ℝ} (hθ_c : θ_c ∈ K) :
    |empScoreDeriv f n samples θ_c - empScoreDeriv f n samples θ₀| ≤
      |θ_c - θ₀| * ((n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples i)) := by
  have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_pos.mpr hn).le
  rw [empScoreDeriv_def, empScoreDeriv_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg hn_inv, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)).trans
    ((Finset.sum_le_sum fun i _ ↦ h_lip θ_c hθ_c (samples i)).trans_eq
      (by rw [← Finset.sum_mul, mul_comm]))) hn_inv

/-- Bartlett's second identity (line 589): when $\int s_{\theta_0}\,dP_0 = 0$ and
$\int (s'_{\theta_0} + (s_{\theta_0})^2)\,dP_0 = 0$, the Fisher information
$I_X(\theta_0) = -\mathbb{E}_{P_0}[s'_{\theta_0}(X)]$ equals
$\mathrm{Var}_{P_0}(s_{\theta_0}(X))$. -/
theorem modelFisherInfo_eq_variance_scoreFun {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} {f : ℝ → X → ℝ} {θ₀ : ℝ} (h_meas : AEMeasurable (scoreFun f θ₀) P₀)
    (h_int_deriv : Integrable (scoreDerivFun f θ₀) P₀)
    (h_int_sq : Integrable (fun x ↦ (scoreFun f θ₀ x) ^ 2) P₀)
    (h_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_bartlett : ∫ x, (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) ∂P₀ = 0) :
    modelFisherInfo P₀ f θ₀ = Var[scoreFun f θ₀; P₀] := by
  rw [modelFisherInfo_def, variance_of_integral_eq_zero h_meas h_mean]
  rw [integral_add h_int_deriv h_int_sq] at h_bartlett; linarith

/-- Bartlett's second identity in density form (line 589): when
$P_0 = \mu.\mathrm{withDensity}(\mathrm{ofReal} \circ f(\theta_0))$ with $f(\theta_0, x) > 0$,
$\int s_{\theta_0}\,dP_0 = 0$,
$f(\theta_0, x)(s'_{\theta_0}(x) + (s_{\theta_0}(x))^2) = \partial^2_\theta f(\theta_0, x)$, and
$\int \partial^2_\theta f(\theta_0, x)\,d\mu(x) = 0$,
`modelFisherInfo P₀ f θ₀ = Var[scoreFun f θ₀; P₀]`. -/
theorem modelFisherInfo_withDensity_eq_variance_scoreFun {X : Type*} [MeasurableSpace X]
    {μ P₀ : Measure X} {f : ℝ → X → ℝ} {θ₀ : ℝ}
    (hP₀ : P₀ = μ.withDensity (fun x ↦ ENNReal.ofReal (f θ₀ x)))
    (hf₀_meas : AEMeasurable (f θ₀) μ) (hf₀_pos : ∀ x, 0 < f θ₀ x)
    (h_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_int_deriv : Integrable (scoreDerivFun f θ₀) P₀)
    (h_int_sq : Integrable (fun x ↦ (scoreFun f θ₀ x) ^ 2) P₀)
    (h_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_pt : ∀ x, f θ₀ x * (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) =
      deriv (fun u ↦ deriv (fun v ↦ f v x) u) θ₀)
    (h_int_second_deriv : ∫ x, deriv (fun u ↦ deriv (fun v ↦ f v x) u) θ₀ ∂μ = 0) :
    modelFisherInfo P₀ f θ₀ = Var[scoreFun f θ₀; P₀] := by
  refine modelFisherInfo_eq_variance_scoreFun h_meas h_int_deriv h_int_sq h_mean ?_
  rw [hP₀, integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (f θ₀ x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hf₀_meas)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← h_int_second_deriv]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf₀_pos x).le, h_pt x])

private lemma tendstoInDistribution_of_tendsto_measureReal_dist_ge
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ∀ n, Ω n → ℝ} {W : Ω' → ℝ} (hX : TendstoInDistribution X atTop W P P')
    (hY_meas : ∀ n, AEMeasurable (Y n) (P n))
    (hdiff : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (Y n ω) (X n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop W P P' := by
  refine TendstoInDistribution.of_tendsto_charFun hY_meas hX.aemeasurable_limit fun t ↦ ?_
  let e : ℝ → ℂ := fun x ↦ Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  have he_n (x : ℝ) : ‖e x‖ = 1 := by
    dsimp [e]; rw [mul_comm]; exact Complex.norm_exp_I_mul_ofReal _
  have he_lip (x y : ℝ) : ‖e x - e y‖ ≤ |t| * |x - y| := by
    have hd (u : ℝ) : HasDerivAt e ((t : ℂ) * Complex.I * e u) u := by
      simpa [e, mul_comm] using
        (((((hasDerivAt_id u).const_mul t).ofReal_comp).mul_const Complex.I).cexp)
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hd u).differentiableAt) (fun u _ ↦ by
        rw [(hd u).deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, he_n, mul_one, mul_one]) (mem_univ y) (mem_univ x)
  have hcf (n : ℕ) (f : Ω n → ℝ) (hf : AEMeasurable f (P n)) :
      charFun ((P n).map f) t = ∫ ω, e (f ω) ∂(P n) ∧ Integrable (fun ω ↦ e (f ω)) (P n) :=
    ⟨by rw [charFun_apply_real, integral_map hf (by fun_prop)]; congr 1; ext ω; simp [e, mul_comm],
      Integrable.of_bound ((show Continuous e by fun_prop).measurable.comp_aemeasurable
        hf).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ (he_n _).le)⟩
  have h0 : Tendsto (fun n ↦ charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := ε / (2 * (|t| + 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hdiff δ (by positivity))) (ε / 4) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    obtain ⟨hcfY, hintY⟩ := hcf n _ (hY_meas n)
    obtain ⟨hcfX, hintX⟩ := hcf n _ (hX.forall_aemeasurable n)
    let y := (hY_meas n).mk (Y n); let x := (hX.forall_aemeasurable n).mk (X n)
    let A : Set (Ω n) := {ω | δ ≤ |y ω - x ω|}
    have hA_m : MeasurableSet A := measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hY_meas n).measurable_mk.sub
        (hX.forall_aemeasurable n).measurable_mk))
    have hA_p : (P n).real A = (P n).real {ω | δ ≤ dist (Y n ω) (X n ω)} :=
      congrArg ENNReal.toReal (measure_congr (by
        filter_upwards [(hY_meas n).ae_eq_mk, (hX.forall_aemeasurable n).ae_eq_mk] with ω h1 h2
        simp [A, y, x, h1, h2, Real.dist_eq]))
    have hbd : ∀ᵐ ω ∂(P n),
        ‖e (Y n ω) - e (X n ω)‖ ≤ |t| * δ + A.indicator (fun _ ↦ (2 : ℝ)) ω := by
      filter_upwards [(hY_meas n).ae_eq_mk, (hX.forall_aemeasurable n).ae_eq_mk] with ω h1 h2
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω]
        have := (norm_sub_le (e (Y n ω)) (e (X n ω))).trans_eq (by rw [he_n, he_n])
        linarith [show 0 ≤ |t| * δ by positivity]
      · simp only [Set.indicator_of_notMem hω, add_zero]
        exact (he_lip _ _).trans (mul_le_mul_of_nonneg_left
          (by simpa [A, y, x, h1, h2, not_le] using hω : |Y n ω - X n ω| < δ).le (abs_nonneg t))
    have hle : ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t‖ ≤
        |t| * δ + 2 * (P n).real A := by
      rw [hcfY, hcfX, ← integral_sub hintY hintX]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hintY.sub hintX).norm
        ((integrable_const _).add ((integrable_const (2 : ℝ)).indicator hA_m)) hbd).trans_eq (by
          simp only [Pi.add_apply]
          rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hA_m),
            integral_const, integral_indicator_const _ hA_m]; simp [smul_eq_mul, mul_comm]))
    have htd : |t| * δ < ε / 2 :=
      (mul_lt_mul_of_pos_right (lt_add_one |t|) (by positivity)).trans_eq
      (by simp only [δ]; field_simp [(by positivity : (0 : ℝ) < |t| + 1).ne'])
    have hAn : (P n).real A < ε / 4 := by
      rw [hA_p]; simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
    linarith
  simpa [add_zero] using (hX.tendsto_charFun t).add h0

/-- Slutsky distributional convergence of the normalized MLE error
$Z_n = \sqrt{I_0 n}(\widehat{\theta}_n - \theta_0)$ to $\mathcal{N}(0, 1)$ (Subsection IV-A-2,
lines 573–591). -/
theorem tendstoInDistribution_normalizedMLEError
    {X Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {f : ℝ → X → ℝ} {samples : ∀ n, Ω n → Fin n → X}
    {θ_hat θ_c : ∀ n, Ω n → ℝ} {Z₀ : Ω' → ℝ} {W : Ω'' → ℝ} {I₀ θ₀ : ℝ} (hI₀ : 0 < I₀)
    (h_score_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀) atTop Z₀ P P')
    (hZ₀_law : HasLaw Z₀ (gaussianReal 0 ⟨(Real.sqrt I₀) ^ 2, sq_nonneg (Real.sqrt I₀)⟩) P')
    (hW_law : HasLaw W (gaussianReal 0 1) P'')
    (h_denom_meas : ∀ n, AEMeasurable (fun ω ↦ -empScoreDeriv f n (samples n ω) (θ_c n ω)) (P n))
    (h_denom_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |-empScoreDeriv f n (samples n ω) (θ_c n ω) - I₀|}) atTop (𝓝 0))
    (h_hat_meas : ∀ n, AEMeasurable (normalizedMLEError I₀ θ₀ n (θ_hat n)) (P n))
    (h_lin_prob : Tendsto (fun n ↦ (P n).real
      {ω | ¬ (empScore f n (samples n ω) (θ_hat n ω) =
          empScore f n (samples n ω) θ₀ +
            empScoreDeriv f n (samples n ω) (θ_c n ω) * (θ_hat n ω - θ₀) ∧
        empScore f n (samples n ω) (θ_hat n ω) = 0 ∧
        empScoreDeriv f n (samples n ω) (θ_c n ω) ≠ 0)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) atTop W P P'' := by
  have hsqrtI₀ : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hI₀
  let s : ∀ n, Ω n → ℝ := fun n ω ↦ -empScoreDeriv f n (samples n ω) (θ_c n ω) / Real.sqrt I₀
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |s n ω - Real.sqrt I₀|}) atTop (𝓝 0) := fun ε hε ↦ by
    have h_eq : ∀ n, {ω | ε ≤ |s n ω - Real.sqrt I₀|} =
        {ω | ε * Real.sqrt I₀ ≤ |-empScoreDeriv f n (samples n ω) (θ_c n ω) - I₀|} := fun n ↦ by
      ext ω; simp only [s, Set.mem_ofPred_eq]
      rw [show -empScoreDeriv f n (samples n ω) (θ_c n ω) / Real.sqrt I₀ - Real.sqrt I₀ =
          (-empScoreDeriv f n (samples n ω) (θ_c n ω) - I₀) / Real.sqrt I₀ by
        rw [sub_div, (div_eq_iff hsqrtI₀.ne').mpr (Real.mul_self_sqrt hI₀.le).symm],
        abs_div, abs_of_pos hsqrtI₀, le_div_iff₀ hsqrtI₀]
    simp_rw [h_eq]; exact h_denom_prob (ε * Real.sqrt I₀) (mul_pos hε hsqrtI₀)
  refine tendstoInDistribution_of_tendsto_measureReal_dist_ge
    (tendstoInDistribution_div_gaussianReal_std hsqrtI₀ h_score_clt hZ₀_law
      hW_law (fun n ↦ (h_denom_meas n).div_const (Real.sqrt I₀)) hs_prob)
    h_hat_meas fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P n) _)) h_lin_prob
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rintro ⟨h_mvt, h_zero, h_ne⟩
  rw [show normalizedMLEError I₀ θ₀ n (θ_hat n) ω =
      (Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀) / s n ω by
    dsimp only [s]; rw [normalizedMLEError_def, Real.sqrt_mul hI₀.le, mul_assoc,
      sqrt_mul_sub_eq_neg_div_empScoreDeriv f n (samples n) θ₀ (θ_hat n) (θ_c n) h_mvt h_zero h_ne,
      div_div_eq_mul_div, div_neg]; ring, dist_self] at hω
  exact not_le_of_gt hε hω

private lemma hasSubexponentialMGF_comp_center_of_hasLaw
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} {K_g : ℝ} (hg : TauCeti.Probability.HasSubexponentialMGF g K_g P₀)
    {Y : Ω → X} (hY : HasLaw Y P₀ P) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ g (Y ω) - ∫ x, g x ∂P₀) K_g P ∧
      ∫ ω, (g (Y ω) - ∫ x, g x ∂P₀) ∂P = 0 := by
  let g_c : X → ℝ := fun x ↦ g x - ∫ y, g y ∂P₀
  have hg_c : TauCeti.Probability.HasSubexponentialMGF g_c K_g P₀ := hg.center
  have hg_c_mean : ∫ x, g_c x ∂P₀ = 0 := by
    dsimp only [g_c]; rw [integral_sub hg.integrable (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have h_int : Integrable (fun ω ↦ g_c (Y ω)) P := by
    have h1 : Integrable g_c (P.map Y) := hY.map_eq.symm ▸ hg_c.integrable
    exact (integrable_map_measure h1.aestronglyMeasurable hY.aemeasurable).mp h1
  have h_mean : ∫ ω, (g (Y ω) - ∫ x, g x ∂P₀) ∂P = 0 := by
    change ∫ ω, g_c (Y ω) ∂P = 0
    rw [← integral_map hY.aemeasurable (hY.map_eq.symm ▸ hg_c.integrable.aestronglyMeasurable),
      hY.map_eq, hg_c_mean]
  refine ⟨⟨hg.parameter_pos, h_int, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, h_mean⟩
  · have h1 := hg_c.integrable_exp_mul_centered t ht; simp only [hg_c_mean, sub_zero] at h1
    have h2 : Integrable (fun x ↦ Real.exp (t * g_c x)) (P.map Y) := hY.map_eq.symm ▸ h1
    simpa only [h_mean, sub_zero, Function.comp_def, g_c] using
      (integrable_map_measure h2.aestronglyMeasurable hY.aemeasurable).mp h2
  · have h1 := hg_c.centered_mgf_le t ht; simp only [hg_c_mean, sub_zero] at h1
    have h_exp : Integrable (fun x ↦ Real.exp (t * g_c x)) P₀ := by
      simpa only [hg_c_mean, sub_zero] using hg_c.integrable_exp_mul_centered t ht
    simp only [h_mean, sub_zero]
    exact (by rw [← mgf_map hY.aemeasurable (hY.map_eq.symm ▸ h_exp.aestronglyMeasurable),
      hY.map_eq] : mgf (g_c ∘ Y) P t = mgf g_c P₀ t).trans_le h1

/-- Sub-exponential Bernstein tail bound for empirical averages of i.i.d. observations: if
`TauCeti.Probability.HasSubexponentialMGF g K_g P₀`, then for $n \ge 1$ i.i.d. samples from $P_0$
and $u > 0$, $\mathbb{P}(|\frac{1}{n} \sum_{i=1}^n g(X_i) - \int g\,dP_0| \ge u) \le
2 \exp(-u^2 n / (4(K_g^2 + K_g u)))$. -/
theorem measureReal_abs_empiricalAverage_sub_ge_le_of_hasSubexponentialMGF
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} {K_g : ℝ} (hg : TauCeti.Probability.HasSubexponentialMGF g K_g P₀)
    {n : ℕ} (hn : 1 ≤ n) {samples : Ω → Fin n → X}
    (h_indep : iIndepFun (fun (i : Fin n) ω ↦ samples ω i) P)
    (h_law : ∀ i : Fin n, HasLaw (fun ω ↦ samples ω i) P₀ P) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀|} ≤
      2 * Real.exp (-(u ^ 2 / (4 * (K_g ^ 2 + K_g * u))) * (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let g_c : X → ℝ := fun x ↦ g x - ∫ y, g y ∂P₀
  rw [show {ω | u ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀|} =
      {ω | (n : ℝ) * u ≤ |∑ i : Fin n, g_c (samples ω i)|} by
    ext ω; simp only [Set.mem_ofPred_eq, g_c, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ)⁻¹ * ∑ i : Fin n, g (samples ω i) - ∫ x, g x ∂P₀ =
        (n : ℝ)⁻¹ * (∑ i : Fin n, g (samples ω i) - (n : ℝ) * ∫ x, g x ∂P₀) by
      rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀' hn_pos]]
  refine ((h_indep.comp₀ (fun _ ↦ g_c) (fun i ↦ (h_law i).aemeasurable) (fun i ↦
    (h_law i).map_eq.symm ▸ hg.center.integrable.aestronglyMeasurable.aemeasurable
    )).measureReal_abs_sum_ge_le_of_hasSubexponentialMGF hg.parameter_pos
    (fun i _ ↦ (hasSubexponentialMGF_comp_center_of_hasLaw hg (h_law i)).1)
    (fun i _ ↦ (hasSubexponentialMGF_comp_center_of_hasLaw hg (h_law i)).2)
    (mul_pos hn_pos hu)).trans_eq ?_
  congr 2; rw [Finset.card_univ, Fintype.card_fin]
  have := hg.parameter_pos; field_simp [hn_pos.ne', (by positivity : K_g ^ 2 + K_g * u ≠ 0)]

/-- Under Assumption 2 (`HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂`) with
$I_0 = I_X(\theta_0)$, for $n \ge 1$ i.i.d. samples from $P_0$ and $u > 0$, both
$|-L''_n(\theta_0) - I_0|$ and $|\frac{1}{n}\sum_{i=1}^n \bar{H}(X_i) - \int \bar{H}\,dP_0|$
satisfy exponential Bernstein tail bounds. -/
theorem HasSubExponentialScoreDerivLipschitz.measureReal_abs_neg_empScoreDeriv_sub_ge_le
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {K : Set ℝ} {f : ℝ → X → ℝ} {θ₀ I₀ : ℝ} {H_bar : X → ℝ} {K₁ K₂ : ℝ}
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) {n : ℕ} (hn : 1 ≤ n) {samples : Ω → Fin n → X}
    (h_indep : iIndepFun (fun (i : Fin n) ω ↦ samples ω i) P)
    (h_law : ∀ i : Fin n, HasLaw (fun ω ↦ samples ω i) P₀ P) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |-empScoreDeriv f n (samples ω) θ₀ - I₀|} ≤
        2 * Real.exp (-(u ^ 2 / (4 * (K₁ ^ 2 + K₁ * u))) * (n : ℝ)) ∧
      P.real {ω | u ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples ω i) - ∫ x, H_bar x ∂P₀|} ≤
        2 * Real.exp (-(u ^ 2 / (4 * (K₂ ^ 2 + K₂ * u))) * (n : ℝ)) := by
  refine ⟨?_, measureReal_abs_empiricalAverage_sub_ge_le_of_hasSubexponentialMGF
    h_sube.2.2.2 hn h_indep h_law hu⟩
  rw [show {ω | u ≤ |-empScoreDeriv f n (samples ω) θ₀ - I₀|} =
      {ω | u ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (-scoreDerivFun f θ₀) (samples ω i) -
        ∫ x, (-scoreDerivFun f θ₀) x ∂P₀|} by
    ext ω; simp only [Set.mem_ofPred_eq, empScoreDeriv_def, Pi.neg_apply, Finset.sum_neg_distrib,
      mul_neg, integral_neg, hI₀_eq, modelFisherInfo_def]]
  exact measureReal_abs_empiricalAverage_sub_ge_le_of_hasSubexponentialMGF
    h_sube.2.2.1.neg hn h_indep h_law hu

/-- Central Limit Theorem for the standardized empirical score (Subsection IV-A-2, line 590):
for i.i.d. samples from $P_0$, if $\int s_{\theta_0}\,dP_0 = 0$ and
$\int (s_{\theta_0})^2\,dP_0 = I_0 > 0$, then $\sqrt{n}\,L'_n(\theta_0) / \sqrt{I_0}$ converges in
distribution to $Z \sim \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_sqrt_mul_empScore_div_sqrt
    {X Ω' : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {f : ℝ → X → ℝ} {samples : ∀ n, Ω n → Fin n → X} {Z : Ω' → ℝ}
    {I₀ θ₀ : ℝ} (hI₀ : 0 < I₀) (h_meas : AEMeasurable (scoreFun f θ₀) P₀)
    (h_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0) (h_sq : ∫ x, (scoreFun f θ₀ x) ^ 2 ∂P₀ = I₀)
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀)
      atTop Z P P' := by
  let g : X → ℝ := fun x ↦ scoreFun f θ₀ x / Real.sqrt I₀
  have hg_meas : AEMeasurable g P₀ := h_meas.div_const (Real.sqrt I₀)
  have hg_0 : P₀[g] = 0 := by dsimp only [g]; rw [integral_div, h_mean, zero_div]
  have hg_1 : P₀[g ^ 2] = 1 := by
    rw [show (g ^ 2 : X → ℝ) = fun x ↦ (scoreFun f θ₀ x) ^ 2 / I₀ by
      ext x; simp only [Pi.pow_apply, g, div_pow, Real.sq_sqrt hI₀.le],
      integral_div, h_sq, div_self hI₀.ne']
  have hU_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀) (P n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_div]; exact aemeasurable_const
    · exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        ((h_law n hn i).map_eq.symm ▸ h_meas).comp_aemeasurable
          (h_law n hn i).aemeasurable).const_mul (n : ℝ)⁻¹).const_mul
        (Real.sqrt (n : ℝ)) |>.div_const (Real.sqrt I₀)
  refine ⟨hU_meas, hZ.aemeasurable, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_⟩
  simp only [ProbabilityMeasure.coe_mk, hZ.map_eq, charFun_gaussianReal, NNReal.coe_one,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_one, one_mul, neg_div']
  refine (ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hg_meas hg_0 hg_1 t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let ξ : Fin n → Ω n → ℝ := fun i ω ↦ g (samples n ω i)
  have hξ_meas (i : Fin n) : AEMeasurable (ξ i) (P n) :=
    ((h_law n hn i).map_eq.symm ▸ hg_meas).comp_aemeasurable (h_law n hn i).aemeasurable
  have hξ_map (i : Fin n) : (P n).map (ξ i) = P₀.map g := by
    change (P n).map (g ∘ fun ω ↦ samples n ω i) = P₀.map g
    rw [← AEMeasurable.map_map_of_aemeasurable ((h_law n hn i).map_eq.symm ▸ hg_meas)
      (h_law n hn i).aemeasurable, (h_law n hn i).map_eq]
  rw [show (fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀) =
      fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, ξ i ω by
    ext ω; rw [sqrt_mul_empScore_eq f hn (samples n ω) θ₀, mul_div_assoc, ← Finset.sum_div],
    charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ ↦ hξ_meas i),
    ((h_indep n hn).comp₀ (fun _ ↦ g) (fun i ↦ (h_law n hn i).aemeasurable)
      (fun i ↦ (h_law n hn i).map_eq.symm ▸ hg_meas)).charFun_map_fun_sum_eq_prod hξ_meas]
  simp [hξ_map]

/-! ### 3. Subsection IV-A-3 and Theorem 1: Moment Convergence and $O(1)$ Sub-Gaussianity -/

/-- Triangle-inequality and Lipschitz control of the empirical score derivative on the good event
$|\widehat{\theta}_n(\omega) - \theta_0| \le \varepsilon$ (`\label{eq:triang_bound}`,
lines 601–605): $|-L''_n(\theta^c_n(\omega)) - I_0| \le
\frac{\varepsilon}{n} \sum_{i=1}^n \bar{H}(X_i(\omega)) + |-L''_n(\theta_0) - I_0|$. -/
theorem abs_neg_empScoreDeriv_sub_le {X : Type*} {K : Set ℝ} {f : ℝ → X → ℝ}
    {H_bar : X → ℝ} {θ₀ I₀ ε : ℝ} {n : ℕ} (hn : 1 ≤ n) (samples : Fin n → X)
    (hH_nonneg : ∀ x, 0 ≤ H_bar x)
    (h_lip : ∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|)
    {θ_hat_ω θ_c_ω : ℝ} (hθ_c_K : θ_c_ω ∈ K)
    (h_c_le : |θ_c_ω - θ₀| ≤ |θ_hat_ω - θ₀|) (h_hat_le : |θ_hat_ω - θ₀| ≤ ε) :
    |-empScoreDeriv f n samples θ_c_ω - I₀| ≤
        |empScoreDeriv f n samples θ_c_ω - empScoreDeriv f n samples θ₀| +
          |-empScoreDeriv f n samples θ₀ - I₀| ∧
      |-empScoreDeriv f n samples θ_c_ω - I₀| ≤
        ε * (n : ℝ)⁻¹ * (∑ i : Fin n, H_bar (samples i)) +
          |-empScoreDeriv f n samples θ₀ - I₀| := by
  have h_tri : |-empScoreDeriv f n samples θ_c_ω - I₀| ≤
      |empScoreDeriv f n samples θ_c_ω - empScoreDeriv f n samples θ₀| +
        |-empScoreDeriv f n samples θ₀ - I₀| := by
    rw [show -empScoreDeriv f n samples θ_c_ω - I₀ =
        -(empScoreDeriv f n samples θ_c_ω - empScoreDeriv f n samples θ₀) +
          (-empScoreDeriv f n samples θ₀ - I₀) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h_first : |empScoreDeriv f n samples θ_c_ω - empScoreDeriv f n samples θ₀| ≤
      ε * (n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples i) :=
    (abs_empScoreDeriv_sub_le hn samples h_lip hθ_c_K).trans ((mul_le_mul_of_nonneg_right
      (h_c_le.trans h_hat_le) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ ↦ hH_nonneg _))).trans_eq (by ring))
  exact ⟨h_tri, by linarith⟩
/-- Bad-event exponential decay and good-event score linearization directly from Assumptions 1–2
(`HasSubGaussianLogLikLipschitz`, `HasSubExponentialScoreDerivLipschitz`) and `IsMLEOn`
(Subsections IV-A-2 and IV-A-3, lines 569–618). -/
theorem exists_badEvent_and_goodEvent_bounds_of_isMLEOn
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {K Θ : Set ℝ} {f : ℝ → X → ℝ} {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ}
    (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ) (hθ₀_Θ : θ₀ ∈ Θ)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ I₀ / 2) :
    ∃ (E₁ : ∀ n, Set (Ω n)) (C₁ c : ℝ), 0 < C₁ ∧ 0 < c ∧ (∀ n, MeasurableSet (E₁ n)) ∧
      (∀ n ≥ 1, (P n).real (E₁ n) ≤ C₁ * Real.exp (-c * (n : ℝ))) ∧
      (∀ n ≥ 1, ∀ ω ∈ (E₁ n)ᶜ,
        (∃ θ_c ∈ Set.uIcc θ₀ (θ_hat n ω), θ_c ∈ Θ ∧
          empScore f n (samples n ω) θ₀ +
            empScoreDeriv f n (samples n ω) θ_c * (θ_hat n ω - θ₀) = 0 ∧
          |-empScoreDeriv f n (samples n ω) θ_c - I₀| ≤ η) ∧
        |Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)| ≤
          |Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀| / (I₀ / 2) ∧
        |normalizedMLEError I₀ θ₀ n (θ_hat n) ω -
            (Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀)| ≤
          (2 * η / I₀) * |Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀|) := by
  have hθ₀ : θ₀ ∈ K := hΘ_sub hθ₀_Θ
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΘ_open θ₀ hθ₀_Θ
  let M_Hbar : ℝ := (∫ x, H_bar x ∂P₀) + 1
  have hM_pos : 0 < M_Hbar := by
    dsimp [M_Hbar]; linarith [integral_nonneg (μ := P₀) (f := H_bar) h_sube.1]
  let ε : ℝ := min (r₀ / 2) (η / (2 * M_Hbar))
  have hε_pos : 0 < ε := lt_min (half_pos hr₀_pos) (div_pos hη_pos (mul_pos two_pos hM_pos))
  have hε_lt_r₀ : ε < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hε_mul : ε * M_Hbar ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  obtain ⟨C_ε, hC_ε_pos, c_ε, hc_ε_pos, h_consist⟩ :=
    h_subg.exists_measureReal_abs_sub_ge_le_exp_of_isMLEOn hK_compact hθ₀ hL_cont h_ident
      h_log_meas h_mle h_indep h_law hε_pos
  have hK₁ : 0 < K₁ := h_sube.2.2.1.parameter_pos; have hK₂ : 0 < K₂ := h_sube.2.2.2.parameter_pos
  let c₁ : ℝ := (η / 2) ^ 2 / (4 * (K₁ ^ 2 + K₁ * (η / 2)))
  let c₂ : ℝ := 1 ^ 2 / (4 * (K₂ ^ 2 + K₂ * 1))
  let c : ℝ := min c_ε (min c₁ c₂); let C₁ : ℝ := C_ε + 4
  have hc_pos : 0 < c := lt_min hc_ε_pos (lt_min (by positivity) (by positivity))
  let S : ∀ n, Set (Ω n) := fun n ↦ {ω | ε ≤ |θ_hat n ω - θ₀|} ∪
    {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples n ω i) - ∫ x, H_bar x ∂P₀|} ∪
    {ω | η / 2 ≤ |-empScoreDeriv f n (samples n ω) θ₀ - I₀|}
  let E₁ : ∀ n, Set (Ω n) := fun n ↦ toMeasurable (P n) (S n)
  refine ⟨E₁, C₁, c, by positivity, hc_pos, fun n ↦ measurableSet_toMeasurable (P n) (S n),
    fun n hn ↦ ?_, fun n hn ω hω ↦ ?_⟩
  · have h_p0 : (P n).real {ω | ε ≤ |θ_hat n ω - θ₀|} ≤ C_ε * Real.exp (-c * (n : ℝ)) :=
      (h_consist n hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [min_le_left c_ε (min c₁ c₂), Nat.cast_nonneg (α := ℝ) n])) hC_ε_pos.le)
    have h_p2 : (P n).real
        {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples n ω i) - ∫ x, H_bar x ∂P₀|} ≤
          2 * Real.exp (-c * (n : ℝ)) :=
      ((h_sube.measureReal_abs_neg_empScoreDeriv_sub_ge_le hI₀_eq hn
        (h_indep n hn) (h_law n hn) zero_lt_one).2).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          change -c₂ * (n : ℝ) ≤ -c * (n : ℝ)
          nlinarith [(min_le_right c_ε (min c₁ c₂)).trans (min_le_right c₁ c₂),
            Nat.cast_nonneg (α := ℝ) n])) zero_le_two)
    have h_p1 : (P n).real {ω | η / 2 ≤ |-empScoreDeriv f n (samples n ω) θ₀ - I₀|} ≤
        2 * Real.exp (-c * (n : ℝ)) :=
      ((h_sube.measureReal_abs_neg_empScoreDeriv_sub_ge_le hI₀_eq hn
        (h_indep n hn) (h_law n hn) (half_pos hη_pos)).1).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          change -c₁ * (n : ℝ) ≤ -c * (n : ℝ)
          nlinarith [(min_le_right c_ε (min c₁ c₂)).trans (min_le_left c₁ c₂),
            Nat.cast_nonneg (α := ℝ) n])) zero_le_two)
    rw [show (P n).real (E₁ n) = (P n).real (S n) by simp [E₁, Measure.real, measure_toMeasurable]]
    exact (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans
      ((add_le_add (add_le_add h_p0 h_p2) h_p1).trans_eq (by dsimp [C₁]; ring)))
  · have hωS : ω ∉ S n := fun h ↦ hω (subset_toMeasurable (P n) (S n) h)
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hωS
    obtain ⟨⟨h_hat_lt, h_Hbar_lt⟩, h_deriv₀_lt⟩ := hωS
    have h_Hbar_le : (n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples n ω i) ≤ M_Hbar := by
      dsimp [M_Hbar]; linarith [(abs_lt.mp h_Hbar_lt).2]
    have h_uIcc_sub : Set.uIcc θ₀ (θ_hat n ω) ⊆ Θ := fun u hu ↦ by
      apply hr₀_sub; rw [Metric.mem_ball, Real.dist_eq]
      rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith [le_abs_self (θ_hat n ω - θ₀)]
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith [neg_le_abs (θ_hat n ω - θ₀)]
    have h_hat_Θ : θ_hat n ω ∈ Θ := h_uIcc_sub Set.right_mem_uIcc
    have h_zero := empScore_eq_zero_of_isMLEOn (h_mle n hn) hΘ_sub hΘ_open h_hat_Θ
      (fun i ↦ h_log_diff (θ_hat n ω) h_hat_Θ (samples n ω i))
    obtain ⟨θ_c, hθ_c_uIcc, hθ_c_le, h_mvt⟩ :=
      exists_empScore_eq_add_empScoreDeriv_mul f n (samples n ω) θ₀ (θ_hat n ω)
        (fun i u hu ↦ h_score_diff u (h_uIcc_sub hu) (samples n ω i))
    have hθ_c_Θ : θ_c ∈ Θ := h_uIcc_sub hθ_c_uIcc
    have h_tri := (abs_neg_empScoreDeriv_sub_le (I₀ := I₀) hn (samples n ω) h_sube.1 h_sube.2.1
      (hΘ_sub hθ_c_Θ) hθ_c_le h_hat_lt.le).2
    have h_denom_err : |-empScoreDeriv f n (samples n ω) θ_c - I₀| ≤ η := by
      have : ε * (n : ℝ)⁻¹ * ∑ i : Fin n, H_bar (samples n ω i) ≤ ε * M_Hbar := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_Hbar_le hε_pos.le
      linarith
    let D_c : ℝ := -empScoreDeriv f n (samples n ω) θ_c
    have hD_c_ge : I₀ / 2 ≤ D_c := by dsimp only [D_c]; linarith [(abs_le.mp h_denom_err).1]
    have hD_c_pos : 0 < D_c := (half_pos hI₀).trans_le hD_c_ge
    have h_sub_eq : θ_hat n ω - θ₀ = empScore f n (samples n ω) θ₀ / D_c :=
      eq_div_of_mul_eq hD_c_pos.ne' (by dsimp only [D_c]; linarith)
    refine ⟨⟨θ_c, hθ_c_uIcc, hθ_c_Θ, by linarith, h_denom_err⟩, ?_, ?_⟩
    · rw [h_sub_eq, ← mul_div_assoc, abs_div, abs_of_pos hD_c_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hI₀) hD_c_ge
    · let U : ℝ := Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀
      have hsqrtI₀ : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hI₀
      have h_Z_sub : normalizedMLEError I₀ θ₀ n (θ_hat n) ω - U = U * (I₀ - D_c) / D_c := by
        dsimp only [U]; rw [normalizedMLEError_def, Real.sqrt_mul hI₀.le, h_sub_eq]
        have h_alg : Real.sqrt I₀ * Real.sqrt (n : ℝ) * (empScore f n (samples n ω) θ₀ / D_c) -
            Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀ =
          Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀ *
            (Real.sqrt I₀ * Real.sqrt I₀ - D_c) / D_c := by field_simp [hsqrtI₀.ne', hD_c_pos.ne']
        rwa [Real.mul_self_sqrt hI₀.le] at h_alg
      rw [h_Z_sub, abs_div, abs_mul, abs_of_pos hD_c_pos, abs_sub_comm]
      exact ((div_le_div_of_nonneg_left (by positivity) (half_pos hI₀) hD_c_ge).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_denom_err (abs_nonneg U)) (half_pos hI₀).le)).trans_eq
        (by ring)

/-- End-to-end asymptotic normality of the MLE directly from Assumptions 1–2, Bartlett's identity,
and `IsMLEOn` (Subsection IV-A-2, Equation 7, lines 566–592). -/
theorem tendstoInDistribution_normalizedMLEError_of_isMLEOn
    {X Ω' : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K Θ : Set ℝ} {f : ℝ → X → ℝ} {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ) (hθ₀_Θ : θ₀ ∈ Θ)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (h_score_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_score_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_bartlett : ∫ x, (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) ∂P₀ = 0)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) atTop Z P P' := by
  have hK_nhds : K ∈ 𝓝 θ₀ := Filter.mem_of_superset (hΘ_open.mem_nhds hθ₀_Θ) hΘ_sub
  have h_sq : ∫ x, (scoreFun f θ₀ x) ^ 2 ∂P₀ = I₀ := by
    have h_var := modelFisherInfo_eq_variance_scoreFun h_score_meas h_sube.2.2.1.integrable
      (h_subg.isSubgaussianMomentBounded_scoreFun hK_nhds (h_log_diff θ₀ hθ₀_Θ)
        h_score_meas).memLp_two.integrable_sq h_score_mean h_bartlett
    rw [variance_of_integral_eq_zero h_score_meas h_score_mean] at h_var; linarith
  have hZ_meas (n : ℕ) : AEMeasurable (normalizedMLEError I₀ θ₀ n (θ_hat n)) (P n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show normalizedMLEError I₀ θ₀ 0 (θ_hat 0) = fun _ ↦ 0 by ext ω; simp]
      exact aemeasurable_const
    · exact ((hθ_hat_meas n hn).sub_const θ₀).const_mul (Real.sqrt (I₀ * (n : ℝ)))
  refine tendstoInDistribution_of_tendsto_measureReal_dist_ge
    (tendstoInDistribution_sqrt_mul_empScore_div_sqrt hI₀ h_score_meas h_score_mean h_sq h_indep
      h_law hZ) hZ_meas fun δ hδ ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε_p hε_p
  have hsqrtI₀ : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hI₀; have hσ_H : 0 < σ_H := h_subg.2.2.1
  let M_U : ℝ := 8 * Real.sqrt 2 * σ_H / Real.sqrt I₀; have hM_U_pos : 0 < M_U := by positivity
  let η : ℝ := min (I₀ / 2) (δ * I₀ * ε_p / (8 * M_U))
  obtain ⟨E₁, C₁, c, _, hc_pos, _, hE₁_prob, h_good⟩ :=
    exists_badEvent_and_goodEvent_bounds_of_isMLEOn hK_compact hΘ_sub hΘ_open hθ₀_Θ hL_cont
      h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff hI₀_eq hI₀ h_mle h_indep h_law
      (η := η) (lt_min (half_pos hI₀) (by positivity)) (min_le_left _ _)
  have h_exp_lim : Tendsto (fun n : ℕ ↦ C₁ * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, neg_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop))).const_mul C₁
  filter_upwards [eventually_ge_atTop 1,
    h_exp_lim.eventually (gt_mem_nhds (half_pos hε_p))] with n hn h_exp_lt
  let U : Ω n → ℝ := fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀ / Real.sqrt I₀
  let R : ℝ := δ * I₀ / (2 * η); have hR_pos : 0 < R := by positivity
  have h_sub : {ω | δ ≤ dist (normalizedMLEError I₀ θ₀ n (θ_hat n) ω) (U ω)} ⊆
      E₁ n ∪ {ω | R ≤ |U ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_cases hωE : ω ∈ E₁ n
    · exact Or.inl hωE
    · refine Or.inr ?_; dsimp [R]; rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right (hω.trans (h_good n hn ω hωE).2.2) hI₀.le
      rwa [show (2 * η / I₀) * |U ω| * I₀ = |U ω| * (2 * η) by field_simp [hI₀.ne']] at h2
  have h_U_subg : HasSubGaussianMoments U (P n) M_U := by
    have h1 := (h_subg.isSubgaussianMomentBounded_sqrt_mul_empScore hK_nhds
      (h_log_diff θ₀ hθ₀_Θ) h_score_meas h_score_mean hn (h_indep n hn) (h_law n hn)).const_mul
      (Real.sqrt I₀)⁻¹
    rw [abs_of_pos (inv_pos.mpr hsqrtI₀)] at h1; simpa only [U, M_U, div_eq_inv_mul] using h1
  have h_markov : (P n).real {ω | R ≤ |U ω|} ≤ ε_p / 4 := by
    refine ((le_div_iff₀' hR_pos).mpr ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) h_U_subg.integrable.norm R).trans
      (by simpa using h_U_subg.integral_abs_rpow_le (p := 1) le_rfl))).trans ?_
    dsimp [R]; rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hδ hI₀)]
    have h4 := mul_le_mul_of_nonneg_left (min_le_right (I₀ / 2) (δ * I₀ * ε_p / (8 * M_U)))
      (by positivity : 0 ≤ 2 * M_U)
    have h5 : 2 * M_U * (δ * I₀ * ε_p / (8 * M_U)) = ε_p / 4 * (δ * I₀) := by
      field_simp [hM_U_pos.ne']; norm_num
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hE₁_prob n hn) h_markov))).trans_lt (by linarith)

/-- Bad-event truncated moment bound (line 610): if $|\theta| \le B$ on $K$, $\theta_0 \in K$, and
$\widehat{\theta}_n(\omega) \in K$, then $\int_{E_1} |\sqrt{n}(\widehat{\theta}_n - \theta_0)|^p \le
(2B\sqrt{n})^p\,P_n.\mathrm{real}(E_1)$. -/
theorem setIntegral_badEvent_abs_sqrt_mul_sub_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P_n : Measure Ω} [IsFiniteMeasure P_n] {K : Set ℝ} {B θ₀ : ℝ} (n : ℕ) (θ_hat : Ω → ℝ)
    (E₁ : Set Ω) {p : ℝ} (hp : 1 ≤ p) (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K)
    (hθ_hat : ∀ ω, θ_hat ω ∈ K) :
    (∫ ω in E₁, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p ∂P_n) ≤
      (2 * B * Real.sqrt (n : ℝ)) ^ p * P_n.real E₁ := by
  have hp_nn : 0 ≤ p := zero_le_one.trans hp
  have hB_nn : 0 ≤ B := (abs_nonneg θ₀).trans (hK_bdd θ₀ hθ₀)
  by_cases h_int : IntegrableOn (fun ω ↦ |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p) E₁ P_n
  · refine (setIntegral_mono h_int
      (integrableOn_const (C := (2 * B * Real.sqrt (n : ℝ)) ^ p)) fun ω ↦ ?_).trans_eq
      (by simp [mul_comm])
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_nn
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans ((add_le_add (hK_bdd _ (hθ_hat ω)) (hK_bdd θ₀ hθ₀)).trans_eq (by ring)))
      (Real.sqrt_nonneg _)
  · rw [integral_undef h_int]; positivity

/-- Uniform polynomial-exponential envelope bound (line 626, real exponent $p \ge 1$):
$(2B\sqrt{n})^p \exp(-c n) \le (\frac{2B}{\sqrt{c}} \sqrt{p})^p$. -/
theorem rpow_mul_sqrt_mul_exp_le {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (2 * B * Real.sqrt (n : ℝ)) ^ p * Real.exp (-c * (n : ℝ)) ≤
      (2 * B / Real.sqrt c * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsqrt_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  let x : ℝ := c * (n : ℝ) / p
  have h_sqrt_x_le : Real.sqrt x ≤ Real.exp (x / 2) := by
    rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, add_halves]; linarith [Real.add_one_le_exp x]
  have h_rpow_x_le : (Real.sqrt x) ^ p ≤ Real.exp (c * (n : ℝ)) :=
    (Real.rpow_le_rpow (Real.sqrt_nonneg x) h_sqrt_x_le hp_pos.le).trans
      ((by rw [← Real.exp_mul]; congr 1; dsimp only [x]; field_simp [hp_pos.ne'] :
          (Real.exp (x / 2)) ^ p = Real.exp (c * (n : ℝ) / 2)).trans_le
        (Real.exp_le_exp.mpr (by linarith [show 0 ≤ c * (n : ℝ) by positivity])))
  have h_rpow_mul_exp : (Real.sqrt x) ^ p * Real.exp (-c * (n : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_rpow_x_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero])
  rw [show 2 * B * Real.sqrt (n : ℝ) = (2 * B / Real.sqrt c * Real.sqrt p) * Real.sqrt x by
    dsimp only [x]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hc.le]
    field_simp [hsqrt_c.ne', hsqrt_p.ne'],
    Real.mul_rpow (by positivity) (Real.sqrt_nonneg x), mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h_rpow_mul_exp

/-- Uniform polynomial-exponential envelope bound for integer moments $m \ge 1$ (line 626):
$(2B\sqrt{n})^m \exp(-c n) \le (\frac{2B}{\sqrt{c}} \sqrt{m})^m$. -/
theorem pow_mul_sqrt_mul_exp_le {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (2 * B * Real.sqrt (n : ℝ)) ^ m * Real.exp (-c * (n : ℝ)) ≤
      (2 * B / Real.sqrt c * Real.sqrt (m : ℝ)) ^ m := by
  simpa only [Real.rpow_natCast] using rpow_mul_sqrt_mul_exp_le hB hc n (Nat.one_le_cast.mpr hm)

/-- Asymptotic vanishing of the bad-event truncated $m$-th moment (line 610): if $|\theta| \le B$
on $K$ and $(P_n).\mathrm{real}(E_{1,n}) \le C_1 \exp(-c n)$ with $c > 0$, then
$\int_{E_{1,n}} |\sqrt{n}(\widehat{\theta}_n - \theta_0)|^m\,dP_n \to 0$. -/
theorem tendsto_setIntegral_badEvent_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {K : Set ℝ} {B θ₀ C₁ c : ℝ} (hc : 0 < c) (θ_hat : ∀ n, Ω n → ℝ) (E₁ : ∀ n, Set (Ω n))
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K) (hθ_hat : ∀ n ω, θ_hat n ω ∈ K)
    (hE₁_prob : ∀ n, (P n).real (E₁ n) ≤ C₁ * Real.exp (-c * (n : ℝ))) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n ↦ ∫ ω in E₁ n, |Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)| ^ m ∂(P n))
      atTop (𝓝 0) := by
  have hB_nn : 0 ≤ B := (abs_nonneg θ₀).trans (hK_bdd θ₀ hθ₀)
  have hC₁_nn : 0 ≤ C₁ := by simpa using measureReal_nonneg.trans (hE₁_prob 0)
  have hc2 : 0 < c / 2 := half_pos hc
  let M : ℝ := C₁ * (2 * B / Real.sqrt (c / 2) * Real.sqrt (m : ℝ)) ^ m
  have h_upper (n : ℕ) :
      (∫ ω in E₁ n, |Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)| ^ m ∂(P n)) ≤
        M * Real.exp (-(c / 2) * (n : ℝ)) := by
    have h_bad := setIntegral_badEvent_abs_sqrt_mul_sub_rpow_le (P_n := P n) n (θ_hat n) (E₁ n)
      (Nat.one_le_cast.mpr hm) hK_bdd hθ₀ (hθ_hat n)
    simp only [Real.rpow_natCast] at h_bad
    refine (h_bad.trans (mul_le_mul_of_nonneg_left (hE₁_prob n) (by positivity))).trans ?_
    rw [show Real.exp (-c * (n : ℝ)) =
        Real.exp (-(c / 2) * (n : ℝ)) * Real.exp (-(c / 2) * (n : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring,
      show (2 * B * Real.sqrt (n : ℝ)) ^ m *
          (C₁ * (Real.exp (-(c / 2) * (n : ℝ)) * Real.exp (-(c / 2) * (n : ℝ)))) =
        C₁ * ((2 * B * Real.sqrt (n : ℝ)) ^ m * Real.exp (-(c / 2) * (n : ℝ))) *
          Real.exp (-(c / 2) * (n : ℝ)) by ring]
    dsimp only [M]; gcongr; exact pow_mul_sqrt_mul_exp_le hB_nn hc2 n hm
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) h_upper (by
    simpa only [mul_zero, Function.comp_def, neg_mul] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hc2 tendsto_natCast_atTop_atTop))).const_mul M)

/-- Good-event truncated moment bound (lines 616–620): if $I_0 > 0$, $\sigma \ge 0$,
$\int |\sqrt{n}\,L'_n(\theta_0)|^p\,dP_n \le (\sigma \sqrt{p})^p$, and on $E_2$,
$|\sqrt{n}(\widehat{\theta}_n - \theta_0)| \le |\sqrt{n}\,L'_n(\theta_0)| / (I_0 / 2)$, then
$\int_{E_2} |\sqrt{n}(\widehat{\theta}_n - \theta_0)|^p \le (\frac{2}{I_0}\sigma\sqrt{p})^p$. -/
theorem setIntegral_goodEvent_abs_sqrt_mul_sub_rpow_le {Ω X : Type*} [MeasurableSpace Ω]
    {P_n : Measure Ω} {f : ℝ → X → ℝ} {n : ℕ} {samples : Ω → Fin n → X} {θ_hat : Ω → ℝ}
    {I₀ θ₀ σ p : ℝ} {E₂ : Set Ω} (hI₀ : 0 < I₀) (hσ : 0 ≤ σ) (hp : 1 ≤ p) (hE₂ : MeasurableSet E₂)
    (h_score_int : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| ^ p) P_n)
    (h_score_bound :
      (∫ ω, |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| ^ p ∂P_n) ≤ (σ * Real.sqrt p) ^ p)
    (h_good : ∀ ω ∈ E₂, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ≤
      |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| / (I₀ / 2)) :
    (∫ ω in E₂, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p ∂P_n) ≤
      (2 / I₀ * σ * Real.sqrt p) ^ p := by
  have hp_nn : 0 ≤ p := zero_le_one.trans hp
  by_cases h_int : IntegrableOn (fun ω ↦ |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p) E₂ P_n
  · have h_dom := h_score_int.const_mul ((2 / I₀) ^ p)
    refine ((setIntegral_mono_on h_int h_dom.integrableOn hE₂ fun ω hω ↦
      (Real.rpow_le_rpow (abs_nonneg _) ((h_good ω hω).trans_eq (by ring)) hp_nn).trans_eq
        (Real.mul_rpow (by positivity) (abs_nonneg _))).trans
      (setIntegral_le_integral h_dom (ae_of_all _ fun _ ↦ by positivity))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h_score_bound (by positivity)).trans_eq
      (by rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc])
  · rw [integral_undef h_int]; positivity

private lemma memLp_sqrt_mul_sub {Ω : Type*} [MeasurableSpace Ω]
    {P_n : Measure Ω} [IsProbabilityMeasure P_n] {K : Set ℝ} {B θ₀ : ℝ} (n : ℕ)
    (θ_hat : Ω → ℝ) (p : ℝ) (hθ_hat_meas : AEMeasurable θ_hat P_n)
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K) (hθ_hat : ∀ ω, θ_hat ω ∈ K) :
    MemLp (fun ω ↦ Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)) (ENNReal.ofReal p) P_n := by
  refine MemLp.of_bound
    ((hθ_hat_meas.sub_const θ₀).const_mul (Real.sqrt (n : ℝ))).aestronglyMeasurable
    (2 * B * Real.sqrt (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans ((add_le_add (hK_bdd _ (hθ_hat ω)) (hK_bdd θ₀ hθ₀)).trans_eq (by ring)))
    (Real.sqrt_nonneg _)

private lemma integrable_abs_rpow_of_memLp_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P_n : Measure Ω} {W : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hW : MemLp W (ENNReal.ofReal p) P_n) :
    Integrable (fun ω ↦ |W ω| ^ p) P_n := by
  have h1 := hW.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1; simpa only [Real.norm_eq_abs] using h1

/-- Global $L^p$ moment bound for $\sqrt{n}(\widehat{\theta}_n - \theta_0)$ from the bad-event
($E_1$) and good-event ($E_2 = E_1^c$) bounds (`\label{eq:moment_bound}`, lines 596–631). -/
theorem integral_abs_sqrt_mul_sub_rpow_le {Ω X : Type*} [MeasurableSpace Ω]
    {P_n : Measure Ω} [IsProbabilityMeasure P_n] {K : Set ℝ} {f : ℝ → X → ℝ} {n : ℕ}
    {samples : Ω → Fin n → X} {θ_hat : Ω → ℝ} {B θ₀ I₀ σ C₁ c p : ℝ} {E₁ : Set Ω}
    (hI₀ : 0 < I₀) (hσ : 0 ≤ σ) (hc : 0 < c) (hp : 1 ≤ p)
    (hE₁ : MeasurableSet E₁) (hθ_hat_meas : AEMeasurable θ_hat P_n)
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K) (hθ_hat : ∀ ω, θ_hat ω ∈ K)
    (hE₁_prob : P_n.real E₁ ≤ C₁ * Real.exp (-c * (n : ℝ)))
    (h_score_int : Integrable (fun ω ↦ |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| ^ p) P_n)
    (h_score_bound :
      (∫ ω, |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| ^ p ∂P_n) ≤ (σ * Real.sqrt p) ^ p)
    (h_good : ∀ ω ∈ E₁ᶜ, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ≤
      |Real.sqrt (n : ℝ) * empScore f n (samples ω) θ₀| / (I₀ / 2)) :
    (∫ ω, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p ∂P_n) ≤
      (2 * (max C₁ 1 * (2 * B / Real.sqrt c) + 2 / I₀ * σ) * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hB_nn : 0 ≤ B := (abs_nonneg θ₀).trans (hK_bdd θ₀ hθ₀)
  rw [← integral_add_compl hE₁ (integrable_abs_rpow_of_memLp_ofReal hp_pos
    (memLp_sqrt_mul_sub n θ_hat p hθ_hat_meas hK_bdd hθ₀ hθ_hat))]
  have h_bad := setIntegral_badEvent_abs_sqrt_mul_sub_rpow_le (P_n := P_n) n θ_hat E₁ hp
    hK_bdd hθ₀ hθ_hat
  have h_good_int := setIntegral_goodEvent_abs_sqrt_mul_sub_rpow_le hI₀ hσ hp hE₁.compl
    h_score_int h_score_bound h_good
  let A₁ : ℝ := max C₁ 1 * (2 * B / Real.sqrt c) * Real.sqrt p
  let A₂ : ℝ := 2 / I₀ * σ * Real.sqrt p
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by positivity
  have h_bad_le_A₁ : (∫ ω in E₁, |Real.sqrt (n : ℝ) * (θ_hat ω - θ₀)| ^ p ∂P_n) ≤ A₁ ^ p := by
    have h_max : max C₁ 1 ≤ (max C₁ 1) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_max_right C₁ 1) hp
    calc _ ≤ (2 * B * Real.sqrt (n : ℝ)) ^ p * (C₁ * Real.exp (-c * (n : ℝ))) :=
              h_bad.trans (mul_le_mul_of_nonneg_left hE₁_prob (by positivity))
      _ = C₁ * ((2 * B * Real.sqrt (n : ℝ)) ^ p * Real.exp (-c * (n : ℝ))) := by ring
      _ ≤ max C₁ 1 * ((2 * B * Real.sqrt (n : ℝ)) ^ p * Real.exp (-c * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity)
      _ ≤ (max C₁ 1) ^ p * (2 * B / Real.sqrt c * Real.sqrt p) ^ p :=
            mul_le_mul h_max (rpow_mul_sqrt_mul_exp_le hB_nn hc n hp) (by positivity)
              (by positivity)
      _ = A₁ ^ p := by
            dsimp only [A₁]; rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hp
  refine ((add_le_add h_bad_le_A₁ h_good_int).trans (add_le_add
    (Real.rpow_le_rpow hA₁_nn (le_add_of_nonneg_right hA₂_nn) hp_pos.le)
    (Real.rpow_le_rpow hA₂_nn (le_add_of_nonneg_left hA₁_nn) hp_pos.le))).trans ?_
  refine (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right h2_le (by positivity) :
    (A₁ + A₂) ^ p + (A₁ + A₂) ^ p ≤ (2 : ℝ) ^ p * (A₁ + A₂) ^ p).trans_eq ?_
  rw [← Real.mul_rpow zero_le_two (add_nonneg hA₁_nn hA₂_nn)]; congr 1; dsimp only [A₁, A₂]; ring

/-- Theorem 1, Part 1 (`\label{thm:sub_gauss}`, lines 450, 629–632): under the event-split
hypotheses of Section IV-A-3, $Z_n = \sqrt{I_0 n}(\widehat{\theta}_n - \theta_0)$ is an $O(1)$
sub-Gaussian sequence (`IsUniformSubGaussianSeq`). -/
theorem isUniformSubGaussianSeq_normalizedMLEError
    {X : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {K : Set ℝ} {f : ℝ → X → ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ} {B θ₀ I₀ σ C₁ c : ℝ}
    {E₁ : ∀ n, Set (Ω n)} (hI₀ : 0 < I₀) (hσ : 0 < σ) (hc : 0 < c)
    (hE₁ : ∀ n : ℕ, 1 ≤ n → MeasurableSet (E₁ n))
    (hθ_hat_meas : ∀ n : ℕ, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K) (hθ_hat : ∀ n : ℕ, 1 ≤ n → ∀ ω, θ_hat n ω ∈ K)
    (hE₁_prob : ∀ n : ℕ, 1 ≤ n → (P n).real (E₁ n) ≤ C₁ * Real.exp (-c * (n : ℝ)))
    (h_score_subg : ∀ n : ℕ, 1 ≤ n → HasSubGaussianMoments
      (fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀) (P n) σ)
    (h_good : ∀ n : ℕ, 1 ≤ n → ∀ ω ∈ (E₁ n)ᶜ, |Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)| ≤
      |Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀| / (I₀ / 2)) :
    IsUniformSubGaussianSeq P (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) := by
  have hB_nn : 0 ≤ B := (abs_nonneg θ₀).trans (hK_bdd θ₀ hθ₀)
  have hsqrtI₀ : 0 < Real.sqrt I₀ := Real.sqrt_pos.mpr hI₀
  let C₀ : ℝ := 2 * (max C₁ 1 * (2 * B / Real.sqrt c) + 2 / I₀ * σ)
  have hC₀_pos : 0 < C₀ := mul_pos two_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (zero_le_one.trans (le_max_right C₁ 1)) (by positivity)) (by positivity))
  refine (isUniformSubGaussianSeq_iff _ _).mpr
    ⟨Real.sqrt I₀ * C₀, mul_pos hsqrtI₀ hC₀_pos, fun n hn ↦ ?_⟩
  have h_unscaled : HasSubGaussianMoments
      (fun ω ↦ Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)) (P n) C₀ :=
    (hasSubGaussianMoments_iff).mpr ⟨hC₀_pos.le, fun p hp ↦
      ⟨memLp_sqrt_mul_sub n (θ_hat n) p (hθ_hat_meas n hn) hK_bdd hθ₀ (hθ_hat n hn),
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (integral_abs_sqrt_mul_sub_rpow_le hI₀ hσ.le hc hp (hE₁ n hn) (hθ_hat_meas n hn)
            hK_bdd hθ₀ (hθ_hat n hn) (hE₁_prob n hn)
            (integrable_abs_rpow_of_memLp_ofReal (zero_lt_one.trans_le hp)
              ((h_score_subg n hn).memLp_ofReal hp))
            ((h_score_subg n hn).integral_abs_rpow_le hp) (h_good n hn))
          (by positivity)).trans_eq (by
            rw [← Real.rpow_mul (by positivity),
              mul_one_div_cancel (zero_lt_one.trans_le hp).ne', Real.rpow_one])⟩⟩
  have h_scaled := h_unscaled.const_mul (Real.sqrt I₀); rw [abs_of_pos hsqrtI₀] at h_scaled
  exact h_scaled.congr (ae_of_all _ fun _ ↦ by
    rw [normalizedMLEError_def, Real.sqrt_mul hI₀.le, mul_assoc])

/-- End-to-end $O(1)$ sub-Gaussianity of the normalized MLE error directly from Assumptions 1–2
and `IsMLEOn` (Theorem 1, Part 1, lines 450, 595–632). -/
theorem isUniformSubGaussianSeq_normalizedMLEError_of_isMLEOn
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {K Θ : Set ℝ} {f : ℝ → X → ℝ}
    {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ : ℝ} {samples : ∀ n, Ω n → Fin n → X}
    {θ_hat : ∀ n, Ω n → ℝ} (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ)
    (hθ₀_Θ : θ₀ ∈ Θ) (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (h_score_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_score_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n)) :
    IsUniformSubGaussianSeq P (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) := by
  obtain ⟨B, hB⟩ := hK_compact.isBounded.subset_closedBall 0
  obtain ⟨E₁, _, c, _, hc_pos, hE₁_meas, hE₁_prob, h_good⟩ :=
    exists_badEvent_and_goodEvent_bounds_of_isMLEOn hK_compact hΘ_sub hΘ_open hθ₀_Θ hL_cont
      h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff hI₀_eq hI₀ h_mle h_indep h_law
      (half_pos hI₀) le_rfl
  have hσ_H : 0 < σ_H := h_subg.2.2.1
  exact isUniformSubGaussianSeq_normalizedMLEError hI₀ (by positivity : 0 < 8 * Real.sqrt 2 * σ_H)
    hc_pos (fun n _ ↦ hE₁_meas n) hθ_hat_meas
    (fun θ hθ ↦ by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hB hθ)
    (hΘ_sub hθ₀_Θ) (fun n hn ω ↦ (h_mle n hn ω).1) hE₁_prob
    (fun n hn ↦ h_subg.isSubgaussianMomentBounded_sqrt_mul_empScore
      (Filter.mem_of_superset (hΘ_open.mem_nhds hθ₀_Θ) hΘ_sub)
      (h_log_diff θ₀ hθ₀_Θ) h_score_meas h_score_mean hn (h_indep n hn) (h_law n hn))
    (fun n hn ω hω ↦ (h_good n hn ω hω).2.1)

/-- Moment convergence for an $O(1)$ sub-Gaussian sequence converging in distribution to
$\mathcal{N}(0, 1)$ (Theorem 1, Part 2, lines 451, 634–635). -/
theorem tendsto_moments_of_isUniformSubGaussianSeq
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z_n : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} (h_subg : IsUniformSubGaussianSeq P Z_n)
    (h_dist : TendstoInDistribution Z_n atTop Z P P') (hZ : HasLaw Z (gaussianReal 0 1) P') :
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n ↦ ∫ ω, |Z_n n ω| ^ m ∂(P n)) atTop (𝓝 (∫ ω', |Z ω'| ^ m ∂P')) ∧
        ∫ ω', |Z ω'| ^ m ∂P' = ∫ z, |z| ^ m ∂gaussianReal 0 1) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun n ↦ ∫ ω, |Z_n n ω| ^ p ∂(P n)) atTop (𝓝 (∫ ω', |Z ω'| ^ p ∂P')) ∧
        ∫ ω', |Z ω'| ^ p ∂P' = ∫ z, |z| ^ p ∂gaussianReal 0 1) ∧
    (∀ k : ℕ, Tendsto (fun n ↦ ∫ ω, (Z_n n ω) ^ k ∂(P n)) atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) ∧
        ∫ ω', (Z ω') ^ k ∂P' = ∫ z, z ^ k ∂gaussianReal 0 1) := by
  obtain ⟨C, _, hC⟩ := (isUniformSubGaussianSeq_iff P Z_n).mp h_subg
  have h_Lq : ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |Z_n n ω| ^ q) (P n) ∧ ∫ ω, |Z_n n ω| ^ q ∂(P n) ≤ M :=
    fun q hq ↦ ⟨(C * Real.sqrt q) ^ q, (eventually_ge_atTop 1).mono fun n hn ↦
      ⟨integrable_abs_rpow_of_memLp_ofReal (zero_lt_one.trans_le hq) ((hC n hn).memLp_ofReal hq),
        (hC n hn).integral_abs_rpow_le hq⟩⟩
  have h_rpow : ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun n ↦ ∫ ω, |Z_n n ω| ^ p ∂(P n)) atTop (𝓝 (∫ ω', |Z ω'| ^ p ∂P')) ∧
        ∫ ω', |Z ω'| ^ p ∂P' = ∫ z, |z| ^ p ∂gaussianReal 0 1 := fun p hp ↦
    ⟨(tendsto_integral_abs_rpow_of_tendstoInDistribution
        (q := p + 1) (zero_lt_one.trans_le hp) (lt_add_one p) h_dist
        (h_Lq (p + 1) (by linarith))).2,
      by rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]⟩
  refine ⟨fun m hm ↦ by
      simpa only [Real.rpow_natCast] using h_rpow (m : ℝ) (Nat.one_le_cast.mpr hm),
    h_rpow, fun k ↦ ⟨(tendsto_integral_pow_of_tendstoInDistribution
      (q := (k : ℝ) + 1) (lt_add_one (k : ℝ)) h_dist
      (h_Lq ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]))).2,
      by rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]⟩⟩

/-- **Theorem 1 (`\label{thm:sub_gauss}`, lines 445–453)**: under the event-split sub-Gaussian score
bound and exponential bad-event decay on $K \subseteq [-B, B]$, $Z_n$ is $O(1)$ sub-Gaussian and all
absolute and integer moments converge to those of $Z \sim \mathcal{N}(0, 1)$. -/
theorem subGaussian_and_tendsto_moments_normalizedMLEError
    {X Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : Set ℝ} {f : ℝ → X → ℝ} {samples : ∀ n, Ω n → Fin n → X}
    {θ_hat : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {B θ₀ I₀ σ C₁ c : ℝ} {E₁ : ∀ n, Set (Ω n)}
    (hI₀ : 0 < I₀) (hσ : 0 < σ) (hc : 0 < c) (hE₁ : ∀ n : ℕ, 1 ≤ n → MeasurableSet (E₁ n))
    (hθ_hat_meas : ∀ n : ℕ, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (hK_bdd : ∀ θ ∈ K, |θ| ≤ B) (hθ₀ : θ₀ ∈ K) (hθ_hat : ∀ n : ℕ, 1 ≤ n → ∀ ω, θ_hat n ω ∈ K)
    (hE₁_prob : ∀ n : ℕ, 1 ≤ n → (P n).real (E₁ n) ≤ C₁ * Real.exp (-c * (n : ℝ)))
    (h_score_subg : ∀ n : ℕ, 1 ≤ n → HasSubGaussianMoments
      (fun ω ↦ Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀) (P n) σ)
    (h_good : ∀ n : ℕ, 1 ≤ n → ∀ ω ∈ (E₁ n)ᶜ, |Real.sqrt (n : ℝ) * (θ_hat n ω - θ₀)| ≤
      |Real.sqrt (n : ℝ) * empScore f n (samples n ω) θ₀| / (I₀ / 2))
    (h_dist : TendstoInDistribution (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    IsUniformSubGaussianSeq P (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) ∧
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ θ₀ n (θ_hat n) ω| ^ m ∂(P n))
      atTop (𝓝 (∫ ω', |Z ω'| ^ m ∂P')) ∧ ∫ ω', |Z ω'| ^ m ∂P' = ∫ z, |z| ^ m ∂gaussianReal 0 1) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ θ₀ n (θ_hat n) ω| ^ p ∂(P n))
      atTop (𝓝 (∫ ω', |Z ω'| ^ p ∂P')) ∧ ∫ ω', |Z ω'| ^ p ∂P' = ∫ z, |z| ^ p ∂gaussianReal 0 1) ∧
    (∀ k : ℕ, Tendsto (fun n ↦ ∫ ω, (normalizedMLEError I₀ θ₀ n (θ_hat n) ω) ^ k ∂(P n))
      atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) ∧ ∫ ω', (Z ω') ^ k ∂P' = ∫ z, z ^ k ∂gaussianReal 0 1) := by
  have h_subg := isUniformSubGaussianSeq_normalizedMLEError hI₀ hσ hc hE₁ hθ_hat_meas
    hK_bdd hθ₀ hθ_hat hE₁_prob h_score_subg h_good
  exact ⟨h_subg, tendsto_moments_of_isUniformSubGaussianSeq h_subg h_dist hZ⟩

/-- **Theorem 1 (`\label{thm:sub_gauss}`, lines 445–453, end-to-end from Assumptions 1–2 and
`IsMLEOn`)**: under Assumptions 1–2, Bartlett's identity, and `IsMLEOn`, $Z_n$ is $O(1)$
sub-Gaussian, converges in distribution to $Z \sim \mathcal{N}(0, 1)$, and has all moments
converging to $\mathcal{N}(0, 1)$. -/
theorem subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn
    {X Ω' : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K Θ : Set ℝ} {f : ℝ → X → ℝ} {H H_bar : X → ℝ} {σ_H K₁ K₂ θ₀ I₀ : ℝ}
    {samples : ∀ n, Ω n → Fin n → X} {θ_hat : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hK_compact : IsCompact K) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ) (hθ₀_Θ : θ₀ ∈ Θ)
    (hL_cont : ContinuousOn (expectedLogLikelihood P₀ f) K)
    (h_ident : ∀ θ ∈ K, θ ≠ θ₀ → expectedLogLikelihood P₀ f θ < expectedLogLikelihood P₀ f θ₀)
    (h_subg : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (h_sube : HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂)
    (h_log_meas : ∀ θ ∈ K, AEMeasurable (fun x ↦ Real.log (f θ x)) P₀)
    (h_log_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_score_diff : ∀ θ ∈ Θ, ∀ x, DifferentiableAt ℝ (fun u ↦ scoreFun f u x) θ)
    (h_score_meas : AEMeasurable (scoreFun f θ₀) P₀) (h_score_mean : ∫ x, scoreFun f θ₀ x ∂P₀ = 0)
    (h_bartlett : ∫ x, (scoreDerivFun f θ₀ x + (scoreFun f θ₀ x) ^ 2) ∂P₀ = 0)
    (hI₀_eq : I₀ = modelFisherInfo P₀ f θ₀) (hI₀ : 0 < I₀)
    (h_mle : ∀ n, 1 ≤ n → IsMLEOn K f n (samples n) (θ_hat n))
    (hθ_hat_meas : ∀ n, 1 ≤ n → AEMeasurable (θ_hat n) (P n))
    (h_indep : ∀ n, 1 ≤ n → iIndepFun (fun (i : Fin n) ω ↦ samples n ω i) (P n))
    (h_law : ∀ n, 1 ≤ n → ∀ i : Fin n, HasLaw (fun ω ↦ samples n ω i) P₀ (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    IsUniformSubGaussianSeq P (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) ∧
    TendstoInDistribution (fun n ↦ normalizedMLEError I₀ θ₀ n (θ_hat n)) atTop Z P P' ∧
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ θ₀ n (θ_hat n) ω| ^ m ∂(P n))
      atTop (𝓝 (∫ ω', |Z ω'| ^ m ∂P')) ∧ ∫ ω', |Z ω'| ^ m ∂P' = ∫ z, |z| ^ m ∂gaussianReal 0 1) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ θ₀ n (θ_hat n) ω| ^ p ∂(P n))
      atTop (𝓝 (∫ ω', |Z ω'| ^ p ∂P')) ∧ ∫ ω', |Z ω'| ^ p ∂P' = ∫ z, |z| ^ p ∂gaussianReal 0 1) ∧
    (∀ k : ℕ, Tendsto (fun n ↦ ∫ ω, (normalizedMLEError I₀ θ₀ n (θ_hat n) ω) ^ k ∂(P n))
      atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) ∧ ∫ ω', (Z ω') ^ k ∂P' = ∫ z, z ^ k ∂gaussianReal 0 1) := by
  have h_unif := isUniformSubGaussianSeq_normalizedMLEError_of_isMLEOn hK_compact hΘ_sub hΘ_open
    hθ₀_Θ hL_cont h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff h_score_meas
    h_score_mean hI₀_eq hI₀ h_mle hθ_hat_meas h_indep h_law
  have h_dist := tendstoInDistribution_normalizedMLEError_of_isMLEOn hK_compact hΘ_sub hΘ_open
    hθ₀_Θ hL_cont h_ident h_subg h_sube h_log_meas h_log_diff h_score_diff h_score_meas
    h_score_mean h_bartlett hI₀_eq hI₀ h_mle hθ_hat_meas h_indep h_law hZ
  exact ⟨h_unif, h_dist, tendsto_moments_of_isUniformSubGaussianSeq h_unif h_dist hZ⟩

end Papers.arxiv_2605_07107
