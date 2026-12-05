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

public import Papers.arxiv_2606_05560.Residuals
import PaperLib.Probability.Kernel.LawSlice
import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Cumulative Quantile Residuals, Model-Quantile Decomposition, and Moment Bounds

This module formalizes Section A.2 (`\label{apx:error_decomposition}`, `appendix.tex:113-182`,
proofs in `appendix.tex:231-376`) of Matsubara, Jiang, Tran, and Chen (`arXiv:2606.05560v2`):

1. **Quantile Residual Cumulative (`\label{def:residual_cumulative}`)**:
   $G_0^\theta := 0$ and $G_t^\theta := \sum_{i=1}^t (1 - \theta)^{t-i} F_i$ for $t \ge 1$.
2. **Model-Quantile Residual Decomposition (`\label{prop:model_quantile_decomposition}`)**:
   $U_t^\theta - V_{t+1} = (1 - \theta)^t (U_0^\theta - U_0) + (\theta - \theta_*) G_t^\theta -
   F_{t+1}$ in $L^2((0, 1))$.
3. **Geometric Weight Sums (`\label{lem:w_sum}`)**: exact closed-form partial sums, upper
   bounds $1/\theta$ and $1/(\theta(2 - \theta))$, monotonicity, and limits as $t \to \infty$.
4. **Moments and Autocovariance Bounds for $G_t^\theta$ (`\label{lem:g_moment}`)**:
   pointwise mean zero, orthogonality $\mathbb{E}[\langle F_t, G_s^\theta \rangle_2] = 0$ for
   $s < t$, second moment $\mathbb{E}[\|G_t^\theta\|_2^2] = m_t^\theta \le \bar{\sigma}^2 /
   (\theta(2 - \theta))$, uniform fourth-moment variance bound
   $\mathbb{E}[(\|G_t^\theta\|_2^2 - m_t^\theta)^2] \le c^\theta$, and exponential
   autocovariance bound
   $\mathbb{E}[(\|G_t^\theta\|_2^2 - m_t^\theta)(\|G_s^\theta\|_2^2 - m_s^\theta)] \le
   (1 - \theta)^{2(t-s)} c^\theta$ for $0 \le s < t$.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_05560

/-! ### 1. Quantile Residual Cumulative `G_t^θ` (`\label{def:residual_cumulative}`)
& Decomposition -/

/-- **Quantile Residual Cumulative (`\label{def:residual_cumulative}`, `appendix.tex:127-134`)**:
$G_0^\theta := 0$ and $G_t^\theta := \sum_{i=1}^t (1 - \theta)^{t-i} F_i$ for $t \ge 1$, defined
recursively via $G_{t+1}^\theta = (1 - \theta) G_t^\theta + F_{t+1}$ in $L^2((0, 1))$. -/
@[expose] def quantileResidualCumulative {Ω : Type*}
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) : ℕ → Ω → QuantileL2
  | 0, _ => 0
  | t + 1, ω => (1 - θ) • quantileResidualCumulative μ ν θ t ω + quantileResidualLp μ ν (t + 1) ω

@[simp]
theorem quantileResidualCumulative_zero {Ω : Type*}
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (ω : Ω) :
    quantileResidualCumulative μ ν θ 0 ω = 0 := rfl

@[simp]
theorem quantileResidualCumulative_succ {Ω : Type*}
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (t : ℕ) (ω : Ω) :
    quantileResidualCumulative μ ν θ (t + 1) ω =
      (1 - θ) • quantileResidualCumulative μ ν θ t ω + quantileResidualLp μ ν (t + 1) ω := rfl

/-- Closed-form sum representation $G_t^\theta = \sum_{i=1}^t (1 - \theta)^{t-i} F_i$
(`\label{def:residual_cumulative}`). -/
theorem quantileResidualCumulative_eq_sum {Ω : Type*}
    (μ ν : ℕ → Ω → TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (t : ℕ) (ω : Ω) :
    quantileResidualCumulative μ ν θ t ω =
      ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) • quantileResidualLp μ ν i ω := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [quantileResidualCumulative_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
        Nat.sub_self, pow_zero, one_smul, Finset.smul_sum, add_comm]
      have hsum_eq :
          (∑ i ∈ Finset.Icc 1 t, (1 - θ) • (1 - θ) ^ (t - i) • quantileResidualLp μ ν i ω) =
          ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t + 1 - i) • quantileResidualLp μ ν i ω := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [smul_smul, ← pow_succ' (1 - θ), Nat.succ_sub hi.2]
      rw [hsum_eq]
      exact add_comm _ _

/-- Strong measurability of `quantileResidualLp` for the WES process with respect to
`wesHistorySigma E t` (`t ≥ 1`). -/
theorem stronglyMeasurable_quantileResidualLp_wesProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ}
    (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[wesHistorySigma E t]
      (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t) := by
  have heq : quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t =
      fun ω ↦ safeResidualLp (wesPredictor E θ_star μ₀ (t - 1) ω) (E t ω) :=
    funext (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ ht)
  rw [heq]
  have hU : Measurable[wesHistorySigma E t] (wesPredictor E θ_star μ₀ (t - 1)) :=
    (measurable_wesPredictor_history E hθ_star μ₀ (t - 1)).mono
      (wesHistorySigma_mono E (by omega)) le_rfl
  exact stronglyMeasurable_safeResidualLp_history E ht le_rfl hU

/-- Strong measurability of `quantileResidualCumulative` with respect to `wesHistorySigma E t`
for the WES process. -/
theorem stronglyMeasurable_quantileResidualCumulative_wesProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ}
    (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) (t : ℕ) :
    StronglyMeasurable[wesHistorySigma E t]
      (quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
      have hG : StronglyMeasurable[wesHistorySigma E (t + 1)]
          (quantileResidualCumulative (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) θ t) :=
        ih.mono (wesHistorySigma_mono E (Nat.le_succ t))
      have hF := stronglyMeasurable_quantileResidualLp_wesProcess E hθ_star μ₀
        (Nat.le_add_left 1 t)
      exact (hG.const_smul (1 - θ)).add hF

/-- Under `WesStandingAssumption`, `quantileResidualCumulative` lies in `L^4(P; L^2(0, 1))` for all
`t ≥ 0` and `θ ∈ ℝ`. -/
theorem WesStandingAssumption.memLp_four_quantileResidualCumulative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (t : ℕ) :
    MemLp (quantileResidualCumulative (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) θ t) 4 P := by
  induction t with
  | zero => exact MemLp.zero
  | succ t ih =>
      exact (ih.const_smul (1 - θ)).add
        (hE.memLp_four_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t))

/-- Under `WesStandingAssumption`, `G_t^θ`, `‖G_t^θ‖^2`, and `‖G_t^θ‖^4` are Bochner integrable
for all `t ≥ 0` and `θ ∈ ℝ`. -/
theorem WesStandingAssumption.integrable_quantileResidualCumulative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) (t : ℕ) :
    Integrable (quantileResidualCumulative (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ t) P ∧
      Integrable (fun ω ↦ ‖quantileResidualCumulative (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ t ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖quantileResidualCumulative (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ t ω‖ ^ 4) P := by
  have := hE.isProbabilityMeasure
  have h4 := hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ t
  exact ⟨h4.integrable (by norm_num), integrable_sq_of_memLp_four h4.norm,
    integrable_pow_four_of_memLp_four h4.norm⟩

/-- **Model-Quantile Residual Decomposition (`\label{prop:model_quantile_decomposition}`,
`appendix.tex:138-143`)**: for every $t \ge 0$ and $\theta, \theta_* \in [0, 1]$,
$$U_t^\theta - V_{t+1} = (1 - \theta)^t (U_0^\theta - U_0) + (\theta - \theta_*) G_t^\theta -
F_{t+1}$$ in $L^2((0, 1))$. -/
theorem model_quantile_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star θ : ℝ}
    (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (t : ℕ) (ω : Ω) :
    TauCeti.WassersteinSpace.quantileLp
        (wesFilter μ₀_theta θ (fun s ↦ wesObservable E θ_star μ₀ s ω) t) -
      TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ (t + 1) ω) =
      (1 - θ) ^ t • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
          TauCeti.WassersteinSpace.quantileLp μ₀) +
        (θ - θ_star) • quantileResidualCumulative (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) θ t ω -
        quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) (t + 1) ω := by
  have hproc := (quantileLp_wesProcess_eq E hθ_star μ₀ ω).2
  have hdiff : ∀ s : ℕ,
      TauCeti.WassersteinSpace.quantileLp
          (wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) s) -
        TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ s ω) =
        (1 - θ) ^ s • (TauCeti.WassersteinSpace.quantileLp μ₀_theta -
            TauCeti.WassersteinSpace.quantileLp μ₀) +
          (θ - θ_star) • quantileResidualCumulative (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) θ s ω := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
        obtain ⟨hV, hU⟩ := hproc (s + 1) (Nat.le_add_left 1 s)
        simp only [Nat.add_sub_cancel] at hV hU
        rw [wesFilter_succ, MeasureTheory.quantileLp_wassersteinInterp _ _ hθ, hV, hU]
        set U_s_th := TauCeti.WassersteinSpace.quantileLp
          (wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) s)
        set U_s := TauCeti.WassersteinSpace.quantileLp (wesPredictor E θ_star μ₀ s ω)
        set F_s1 := quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) (s + 1) ω
        have hstep : (1 - θ) • U_s_th + θ • (U_s + F_s1) - (U_s + θ_star • F_s1) =
            (1 - θ) • (U_s_th - U_s) + (θ - θ_star) • F_s1 := by
          rw [smul_sub, smul_add, sub_smul]
          module
        rw [hstep, ih, quantileResidualCumulative_succ, smul_add, smul_add, smul_smul, ← pow_succ',
          smul_comm (1 - θ) (θ - θ_star)]
        module
  obtain ⟨hV_t1, _⟩ := hproc (t + 1) (Nat.le_add_left 1 t)
  simp only [Nat.add_sub_cancel] at hV_t1
  rw [hV_t1, ← sub_sub, hdiff t]

/-! ### 2. Geometric Weight Sums (`\label{lem:w_sum}`) & Moments of `G_t^θ`
(`\label{lem:g_moment}`) -/

/-- **Geometric Weight Sums (`\label{lem:w_sum}`, `appendix.tex:151-157`)**:
for any $t \ge 1$ and $\theta \in (0, 1)$,
1. $\sum_{i=1}^t (1 - \theta)^{t-i} = \sum_{i=0}^{t-1} (1 - \theta)^i =
   \frac{1 - (1 - \theta)^t}{\theta} \le \frac{1}{\theta}$
   and converges monotonically from below to $\frac{1}{\theta}$ as $t \to \infty$;
2. $\sum_{i=1}^t (1 - \theta)^{2(t-i)} = \sum_{i=0}^{t-1} (1 - \theta)^{2i} =
   \frac{1 - (1 - 2\theta + \theta^2)^t}{\theta(2 - \theta)} \le \frac{1}{\theta(2 - \theta)}$
   and converges monotonically from below to $\frac{1}{\theta(2 - \theta)}$ as $t \to \infty$. -/
theorem geometric_weight_sums {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ t : ℕ, 1 ≤ t →
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i)) = ∑ i ∈ Finset.range t, (1 - θ) ^ i ∧
      (∑ i ∈ Finset.range t, (1 - θ) ^ i) = (1 - (1 - θ) ^ t) / θ ∧
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i)) ≤ 1 / θ) ∧
    Monotone (fun t : ℕ ↦ ∑ i ∈ Finset.range t, (1 - θ) ^ i) ∧
    Tendsto (fun t : ℕ ↦ ∑ i ∈ Finset.range t, (1 - θ) ^ i) atTop (nhds (1 / θ)) ∧
    (∀ t : ℕ, 1 ≤ t →
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i))) = ∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i) ∧
      (∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i)) =
        (1 - (1 - 2 * θ + θ ^ 2) ^ t) / (θ * (2 - θ)) ∧
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i))) ≤ 1 / (θ * (2 - θ))) ∧
    Monotone (fun t : ℕ ↦ ∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i)) ∧
    Tendsto (fun t : ℕ ↦ ∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i)) atTop
      (nhds (1 / (θ * (2 - θ)))) := by
  have hr1_nonneg : 0 ≤ 1 - θ := by linarith
  have hr1_lt : 1 - θ < 1 := by linarith
  have hr2_nonneg : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have hr2_lt : (1 - θ) ^ 2 < 1 := by nlinarith
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hreindex1 : ∀ t : ℕ,
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i)) = ∑ i ∈ Finset.range t, (1 - θ) ^ i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), Finset.sum_range_succ',
          Nat.sub_self, pow_zero]
        have hstep : (∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (t + 1 - k)) =
            ∑ k ∈ Finset.range t, (1 - θ) ^ (k + 1) := by
          have hl : (∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (t + 1 - k)) =
              (1 - θ) * ∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (t - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun (k : ℕ) hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [Nat.succ_sub hk.2, pow_succ']
          have hr : (∑ k ∈ Finset.range t, (1 - θ) ^ (k + 1)) =
              (1 - θ) * ∑ k ∈ Finset.range t, (1 - θ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun (k : ℕ) _ ↦ pow_succ' (1 - θ) k
          rw [hl, hr, ih]
        rw [hstep]
  have hreindex2 : ∀ t : ℕ,
      (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i))) =
        ∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 t), Finset.sum_range_succ',
          Nat.sub_self, Nat.mul_zero, pow_zero]
        have hstep : (∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t + 1 - k))) =
            ∑ k ∈ Finset.range t, (1 - θ) ^ (2 * (k + 1)) := by
          have hl : (∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t + 1 - k))) =
              (1 - θ) ^ 2 * ∑ k ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun (k : ℕ) hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [Nat.succ_sub hk.2, Nat.mul_succ, pow_add, pow_two]
            ring
          have hr : (∑ k ∈ Finset.range t, (1 - θ) ^ (2 * (k + 1))) =
              (1 - θ) ^ 2 * ∑ k ∈ Finset.range t, (1 - θ) ^ (2 * k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun (k : ℕ) _ ↦ by
              rw [Nat.mul_succ, pow_add, pow_two]
              ring
          rw [hl, hr, ih]
        rw [hstep]
  have hformula1 : ∀ t : ℕ,
      (∑ i ∈ Finset.range t, (1 - θ) ^ i) = (1 - (1 - θ) ^ t) / θ := by
    intro t
    rw [geom_sum_eq (ne_of_lt hr1_lt)]
    have h1 : 1 - θ - 1 = -θ := by ring
    have h2 : (1 - θ) ^ t - 1 = -(1 - (1 - θ) ^ t) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have hformula2 : ∀ t : ℕ,
      (∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i)) =
        (1 - (1 - 2 * θ + θ ^ 2) ^ t) / (θ * (2 - θ)) := by
    intro t
    have hpow : (∑ i ∈ Finset.range t, (1 - θ) ^ (2 * i)) =
        ∑ i ∈ Finset.range t, ((1 - θ) ^ 2) ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul]
    rw [hpow, geom_sum_eq (ne_of_lt hr2_lt)]
    have h1 : (1 - θ) ^ 2 - 1 = -(θ * (2 - θ)) := by ring
    have h2 : ((1 - θ) ^ 2) ^ t - 1 = -(1 - (1 - 2 * θ + θ ^ 2) ^ t) := by
      have : (1 - θ) ^ 2 = 1 - 2 * θ + θ ^ 2 := by ring
      rw [this]
      ring
    rw [h1, h2, neg_div_neg_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨hreindex1 t, hformula1 t, ?_⟩
    rw [hreindex1 t, hformula1 t]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg hr1_nonneg t)) hθ0.le
  · intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun i _ _ ↦ pow_nonneg hr1_nonneg i
  · have hlim : Tendsto (fun t : ℕ ↦ (1 - (1 - θ) ^ t) / θ) atTop (nhds ((1 - 0) / θ)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr1_nonneg hr1_lt)).div_const θ
    simpa [hformula1] using hlim
  · intro t _
    refine ⟨hreindex2 t, hformula2 t, ?_⟩
    rw [hreindex2 t, hformula2 t]
    have hsq : 1 - 2 * θ + θ ^ 2 = (1 - θ) ^ 2 := by ring
    rw [hsq]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg hr2_nonneg t)) hden2.le
  · intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun i _ _ ↦ pow_nonneg hr1_nonneg (2 * i)
  · have hlim : Tendsto (fun t : ℕ ↦ (1 - (1 - 2 * θ + θ ^ 2) ^ t) / (θ * (2 - θ)))
        atTop (nhds ((1 - 0) / (θ * (2 - θ)))) := by
      have hsq : 1 - 2 * θ + θ ^ 2 = (1 - θ) ^ 2 := by ring
      simp_rw [hsq]
      exact ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nonneg hr2_lt)).div_const _
    simpa [hformula2] using hlim

/-- Second-moment scale $m_t^\theta := \sum_{i=1}^t (1 - \theta)^{2(t-i)} \sigma_i^2$ with
$m_0^\theta := 0$ (`\label{lem:g_moment}`, `appendix.tex:169`). -/
@[expose] def residualCumulativeSecondMoment (σ : ℕ → ℝ) (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - θ) ^ 2 * residualCumulativeSecondMoment σ θ t + σ (t + 1) ^ 2

@[simp]
theorem residualCumulativeSecondMoment_zero (σ : ℕ → ℝ) (θ : ℝ) :
    residualCumulativeSecondMoment σ θ 0 = 0 := rfl

@[simp]
theorem residualCumulativeSecondMoment_succ (σ : ℕ → ℝ) (θ : ℝ) (t : ℕ) :
    residualCumulativeSecondMoment σ θ (t + 1) =
      (1 - θ) ^ 2 * residualCumulativeSecondMoment σ θ t + σ (t + 1) ^ 2 := rfl

/-- Closed-form sum representation $m_t^\theta = \sum_{i=1}^t (1 - \theta)^{2(t-i)} \sigma_i^2$. -/
theorem residualCumulativeSecondMoment_eq_sum (σ : ℕ → ℝ) (θ : ℝ) (t : ℕ) :
    residualCumulativeSecondMoment σ θ t =
      ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i)) * σ i ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [residualCumulativeSecondMoment_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
        Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + σ (t + 1) ^ 2) ?_
      refine Finset.sum_congr rfl fun (i : ℕ) hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [Nat.succ_sub hi.2, Nat.mul_succ, pow_add, pow_two]
      ring

/-- Time-independent fourth-moment constant
$c^\theta := \theta^{-4} \bar{\kappa} + (\theta(2 - \theta))^{-2} \bar{\sigma}^4$
appearing in `\label{lem:g_moment}` (`appendix.tex:335`). -/
def residualCumulativeFourthBound (κBound σBound θ : ℝ) : ℝ :=
  (1 / θ) ^ 4 * κBound + (1 / (θ * (2 - θ))) ^ 2 * σBound ^ 4

private lemma stronglyMeasurable_inner_quantileL2 {α : Type*} {m : MeasurableSpace α}
    {f g : α → QuantileL2}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun a ↦ @inner ℝ QuantileL2 _ (f a) (g a)) := by
  have hpol : (fun a ↦ @inner ℝ QuantileL2 _ (f a) (g a)) =
      fun a ↦ (‖f a + g a‖ ^ 2 - ‖f a - g a‖ ^ 2) * 4⁻¹ := by
    ext a
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hpol]
  exact (((continuous_norm.pow 2).comp_stronglyMeasurable (hf.add hg)).sub
    ((continuous_norm.pow 2).comp_stronglyMeasurable (hf.sub hg))).mul_const 4⁻¹

private lemma aestronglyMeasurable_inner_quantileL2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → QuantileL2}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ @inner ℝ QuantileL2 _ (f a) (g a)) μ := by
  have hpol : (fun a ↦ @inner ℝ QuantileL2 _ (f a) (g a)) =
      fun a ↦ (‖f a + g a‖ ^ 2 - ‖f a - g a‖ ^ 2) * 4⁻¹ := by
    ext a
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [hpol]
  exact (((continuous_norm.pow 2).comp_aestronglyMeasurable (hf.add hg)).sub
    ((continuous_norm.pow 2).comp_aestronglyMeasurable (hf.sub hg))).mul_const 4⁻¹

private lemma orthogonal_of_adapted_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    (θ : ℝ) {i : ℕ} (hi : 1 ≤ i) {B : Ω → ℝ}
    (hB_meas : Measurable[wesHistorySigma E (i - 1)] B)
    (hB2 : Integrable (fun ω ↦ B ω ^ 2) P) :
    (∫ ω, (‖quantileResidualLp (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) i ω‖ ^ 2 - hE.σ i ^ 2) * B ω ∂P = 0) ∧
      (∫ ω, @inner ℝ QuantileL2 _
        (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω)
        (quantileResidualCumulative (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) θ (i - 1) ω) * B ω ∂P = 0) := by
  have := hE.isProbabilityMeasure
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
  let X₀ : Ω → TauCeti.WassersteinSpace 2 ℝ := wesPredictor E θ_star μ₀ (i - 1)
  have hX₀ : Measurable[wesHistorySigma E (i - 1)] X₀ :=
    measurable_wesPredictor_history E hθ μ₀ (i - 1)
  have hB : Measurable B := hB_meas.mono (wesHistorySigma_le E (i - 1)) le_rfl
  have hint_F4 := (hE.integrable_quantileResidualLp hθ μ₀ hi).2.2
  have hint_G4 := (hE.integrable_quantileResidualCumulative hθ μ₀ θ (i - 1)).2.2
  have hpart1 : ∫ ω, (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * B ω ∂P = 0 := by
    let ψ₁ : ℝ × QuantileL2 → ℝ := fun p ↦ (‖p.2‖ ^ 2 - hE.σ i ^ 2) * p.1
    have hψ₁ : Continuous ψ₁ :=
      (((continuous_norm.pow 2).comp continuous_snd).sub continuous_const).mul continuous_fst
    have hdiff_aesm : AEStronglyMeasurable (fun ω ↦ ‖F i ω‖ ^ 2 - hE.σ i ^ 2) P :=
      ((hE.memLp_four_quantileResidualLp hθ μ₀ hi).aestronglyMeasurable.norm.pow 2).sub
        aestronglyMeasurable_const
    have hint_diff2 : Integrable (fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) ^ 2) P := by
      refine Integrable.mono' ((hint_F4.const_mul 2).add (integrable_const (2 * hE.σ i ^ 4)))
        (hdiff_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖F i ω‖ ^ 2 + hE.σ i ^ 2)]
    have heq : (fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * B ω) =
        fun ω ↦ ψ₁ (B ω, safeResidualLp (X₀ ω) (E i ω)) := by
      ext ω
      exact congrArg (fun u : QuantileL2 ↦ (‖u‖ ^ 2 - hE.σ i ^ 2) * B ω)
        (quantileResidualLp_wesProcess_eq_safeResidualLp E θ_star μ₀ hi ω)
    have hint₁ : Integrable (fun ω ↦ ψ₁ (B ω, safeResidualLp (X₀ ω) (E i ω))) P := by
      rw [← heq]
      refine Integrable.mono' ((hint_diff2.add hB2).div_const 2)
        (hdiff_aesm.mul hB.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply, Pi.div_apply]
      nlinarith [sq_nonneg (|‖F i ω‖ ^ 2 - hE.σ i ^ 2| - |B ω|),
        sq_abs (‖F i ω‖ ^ 2 - hE.σ i ^ 2), sq_abs (B ω)]
    have hslice₁ : ∀ (ρ : TauCeti.WassersteinSpace 2 ℝ) (b : ℝ),
        ∫ ω', ψ₁ (b, safeResidualLp ρ (E i ω')) ∂P = 0 := by
      intro ρ b
      have hae : (fun ω' ↦ ψ₁ (b, safeResidualLp ρ (E i ω'))) =ᵐ[P]
          fun ω' ↦ ((∫ x, (E i ω' x - x) ^ 2 ∂((ρ : ProbabilityMeasure ℝ) : Measure ℝ)) -
            hE.σ i ^ 2) * b := by
        filter_upwards [(E i).ae_monotone, hE.ae_memLp_sub hi ρ] with ω' hmono hlp
        dsimp only [ψ₁]
        rw [norm_sq_safeResidualLp_eq_integral ρ hmono hlp]
      rw [integral_congr_ae hae, integral_mul_const,
        integral_sub (integrable_kernel_sq_slice hE hi ρ).integral_prod_left (integrable_const _),
        integral_integral_swap (integrable_kernel_sq_slice hE hi ρ)]
      simp [hE.sq_sub_eq i hi]
    have hcond : P[fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * B ω |
        wesHistorySigma E (i - 1)] =ᵐ[P] 0 := by
      rw [heq]
      filter_upwards [hE.condExp_history_safeResidual_slice hi hX₀ hB_meas hψ₁ hint₁] with ω hω
      rw [hω]
      exact hslice₁ (X₀ ω) (B ω)
    rw [← integral_condExp (wesHistorySigma_le E (i - 1)), integral_congr_ae hcond]
    simp
  have hpart2 : ∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B ω ∂P = 0 := by
    classical
    let B_trunc : ℕ → Ω → ℝ := fun R ω ↦ if |B ω| ≤ (R : ℝ) then B ω else 0
    have hIn_aesm : AEStronglyMeasurable
        (fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) P :=
      aestronglyMeasurable_inner_quantileL2
        (hE.memLp_four_quantileResidualLp hθ μ₀ hi).aestronglyMeasurable
        (hE.memLp_four_quantileResidualCumulative hθ μ₀ θ (i - 1)).aestronglyMeasurable
    have hIn_sq : Integrable (fun ω ↦ (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2) P := by
      refine Integrable.mono' ((hint_F4.add hint_G4).div_const 2) (hIn_aesm.pow 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply, Pi.div_apply]
      have hcs := abs_real_inner_le_norm (F i ω) (G (i - 1) ω)
      have hsq : (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2 ≤
          ‖F i ω‖ ^ 2 * ‖G (i - 1) ω‖ ^ 2 := by
        calc (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2
            = |@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| ^ 2 := (sq_abs _).symm
          _ ≤ (‖F i ω‖ * ‖G (i - 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = ‖F i ω‖ ^ 2 * ‖G (i - 1) ω‖ ^ 2 := by ring
      nlinarith [sq_nonneg (‖F i ω‖ ^ 2 - ‖G (i - 1) ω‖ ^ 2)]
    have hB_trunc_zero : ∀ R : ℕ,
        ∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B_trunc R ω ∂P = 0 := by
      intro R
      let ZR : Ω → QuantileL2 := fun ω ↦ B_trunc R ω • G (i - 1) ω
      have hsetR : MeasurableSet[wesHistorySigma E (i - 1)]
          {ω | |B ω| ≤ (R : ℝ)} :=
        measurableSet_le (continuous_abs.measurable.comp hB_meas) measurable_const
      have hBR_meas : Measurable[wesHistorySigma E (i - 1)]
          (B_trunc R) :=
        hB_meas.ite hsetR measurable_const
      have hZR_sm : StronglyMeasurable[wesHistorySigma E (i - 1)] ZR :=
        hBR_meas.stronglyMeasurable.smul
          (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ μ₀ θ (i - 1))
      have hZR_lp : MemLp ZR 2 P := by
        have hG_lp2 : MemLp (G (i - 1)) 2 P :=
          (hE.memLp_four_quantileResidualCumulative hθ μ₀ θ (i - 1)).mono_exponent (by norm_num)
        refine (hG_lp2.const_smul (R : ℝ)).mono
          (hZR_sm.mono (wesHistorySigma_le E (i - 1))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [ZR, Pi.smul_apply]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
        have hBR_le : |B_trunc R ω| ≤ (R : ℝ) := by
          dsimp only [B_trunc]
          split_ifs with hle
          · exact hle
          · simp
        exact mul_le_mul_of_nonneg_right hBR_le (norm_nonneg (G (i - 1) ω))
      have heq : (fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B_trunc R ω) =
          fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (ZR ω) := by
        ext ω
        dsimp only [ZR]
        rw [real_inner_smul_right, mul_comm]
      rw [heq]
      exact (hE.condExp_inner_quantileResidualLp_eq_zero hθ μ₀ hi hZR_sm hZR_lp).2
    have htend : Tendsto
        (fun R : ℕ ↦ ∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B_trunc R ω ∂P)
        atTop (nhds (∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ ((@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2 + B ω ^ 2) / 2)
        ?_ ((hIn_sq.add hB2).div_const 2) ?_ ?_
      · intro R
        have hBR_amb : AEStronglyMeasurable (B_trunc R) P :=
          ((hB_meas.mono (wesHistorySigma_le E (i - 1)) le_rfl).ite
            (measurableSet_le (continuous_abs.measurable.comp
              (hB_meas.mono (wesHistorySigma_le E (i - 1)) le_rfl)) measurable_const)
            measurable_const).aestronglyMeasurable
        exact hIn_aesm.mul hBR_amb
      · intro R
        refine Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hBR_le : |B_trunc R ω| ≤ |B ω| := by
          dsimp only [B_trunc]
          split_ifs
          · exact le_rfl
          · simp
        have hmul : |@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| * |B_trunc R ω| ≤
            |@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| * |B ω| := by gcongr
        nlinarith [sq_nonneg (|@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| - |B ω|),
          sq_abs (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)), sq_abs (B ω)]
      · refine Eventually.of_forall fun ω ↦ ?_
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge |B ω|
        filter_upwards [eventually_ge_atTop R₀] with R hR
        dsimp only [B_trunc]
        rw [ite_eq_left (hR₀.trans (Nat.cast_le.2 hR))]
    have hconst : (fun R : ℕ ↦ ∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * B_trunc R ω ∂P) =
        fun _ ↦ 0 := funext hB_trunc_zero
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  exact ⟨hpart1, hpart2⟩

/-- **Moment Properties of the Quantile Residual Cumulative `G_t^θ` (`\label{lem:g_moment}`,
`appendix.tex:167-178`)**:
for any $\theta \in (0, 1)$, $0 \le s < t$, and $q \in (0, 1)$, with
$m_t^\theta = \sum_{i=1}^t (1 - \theta)^{2(t-i)} \sigma_i^2$ and
$c^\theta = \theta^{-4} \bar{\kappa} + (\theta(2 - \theta))^{-2} \bar{\sigma}^4$:
1. $\mathbb{E}[G_t^\theta(q)] = 0$;
2. $\mathbb{E}[\langle F_t, G_s^\theta \rangle_2] = 0$;
3. $\mathbb{E}[\|G_t^\theta\|_2^2] = m_t^\theta \le \frac{\bar{\sigma}^2}{\theta(2 - \theta)}$;
4. $\mathbb{E}[(\|G_t^\theta\|_2^2 - m_t^\theta)^2] \le c^\theta$;
5. $\mathbb{E}[(\|G_t^\theta\|_2^2 - m_t^\theta)(\|G_s^\theta\|_2^2 - m_s^\theta)] \le
   (1 - \theta)^{2(t-s)} c^\theta$. -/
theorem WesStandingAssumption.quantileResidualCumulative_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1) (μ₀ : TauCeti.WassersteinSpace 2 ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let G := quantileResidualCumulative (wesPredictor E θ_star μ₀)
      (wesObservable E θ_star μ₀) θ
    let m := residualCumulativeSecondMoment hE.σ θ
    let c := residualCumulativeFourthBound hE.κBound hE.σBound θ
    (∀ (t : ℕ) {q : ℝ}, 0 < q → q < 1 →
      ∫ ω, ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) *
        quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω q ∂P = 0) ∧
    (∀ {s t : ℕ}, s < t →
      ∫ ω, @inner ℝ QuantileL2 _
        (quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) t ω)
        (G s ω) ∂P = 0) ∧
    (∀ t : ℕ,
      ∫ ω, ‖G t ω‖ ^ 2 ∂P = m t ∧ m t ≤ hE.σBound ^ 2 / (θ * (2 - θ))) ∧
    (∀ t : ℕ,
      ∫ ω, (‖G t ω‖ ^ 2 - m t) ^ 2 ∂P ≤ c) ∧
    (∀ {s t : ℕ}, s < t →
      ∫ ω, (‖G t ω‖ ^ 2 - m t) * (‖G s ω‖ ^ 2 - m s) ∂P ≤ (1 - θ) ^ (2 * (t - s)) * c) := by
  have := hE.isProbabilityMeasure
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let G := quantileResidualCumulative (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) θ
  let m := residualCumulativeSecondMoment hE.σ θ
  let c := residualCumulativeFourthBound hE.κBound hE.σBound θ
  have hden2 : 0 < θ * (2 - θ) := by nlinarith
  have hw := geometric_weight_sums hθ0 hθ1
  -- Item 1
  have hitem1 : ∀ (t : ℕ) {q : ℝ}, 0 < q → q < 1 →
      ∫ ω, ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) *
        quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω q ∂P = 0 := by
    intro t q hq0 hq1
    have hint_term : ∀ i ∈ Finset.Icc 1 t, Integrable (fun ω ↦ (1 - θ) ^ (t - i) *
        quantileResidual (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω q) P := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidual_pointwise hθ_star μ₀ hi.1 hq0 hq1).const_mul _
    rw [MeasureTheory.integral_finsetSum _ hint_term]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [integral_const_mul,
      (hE.condExp_quantileResidual_pointwise hθ_star μ₀ hi.1 hq0 hq1).2, mul_zero]
  -- Item 2
  have hitem2 : ∀ {s t : ℕ}, s < t →
      ∫ ω, @inner ℝ QuantileL2 _ (F t ω) (G s ω) ∂P = 0 := by
    intro s t hst
    have hGs_sm : StronglyMeasurable[wesHistorySigma E (t - 1)] (G s) :=
      (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ_star μ₀ θ s).mono
        (wesHistorySigma_mono E (by omega))
    have hGs_lp : MemLp (G s) 2 P :=
      (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ s).mono_exponent (by norm_num)
    exact (hE.condExp_inner_quantileResidualLp_eq_zero hθ_star μ₀ (by omega : 1 ≤ t)
      hGs_sm hGs_lp).2
  -- Item 3
  have hitem3 : ∀ t : ℕ,
      ∫ ω, ‖G t ω‖ ^ 2 ∂P = m t ∧ m t ≤ hE.σBound ^ 2 / (θ * (2 - θ)) := by
    intro t
    have heq_m : ∫ ω, ‖G t ω‖ ^ 2 ∂P = m t := by
      induction t with
      | zero => simp [G, m]
      | succ t ih =>
          have hG2 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.1
          have hF2 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1
          have hGF_int : Integrable (fun ω ↦ @inner ℝ QuantileL2 _ (F (t + 1) ω) (G t ω)) P := by
            refine Integrable.mono' ((hF2.add hG2).div_const 2)
              (aestronglyMeasurable_inner_quantileL2
                (hE.memLp_four_quantileResidualLp hθ_star μ₀
                  (Nat.le_add_left 1 t)).aestronglyMeasurable
                (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ t).aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs]
            dsimp only [Pi.add_apply, Pi.div_apply]
            have hcs := abs_real_inner_le_norm (F (t + 1) ω) (G t ω)
            nlinarith [sq_nonneg (‖F (t + 1) ω‖ - ‖G t ω‖)]
          have h_exp : (fun ω ↦ ‖G (t + 1) ω‖ ^ 2) =
              fun ω ↦ ((1 - θ) ^ 2 * ‖G t ω‖ ^ 2 +
                2 * (1 - θ) * @inner ℝ QuantileL2 _ (F (t + 1) ω) (G t ω)) +
                ‖F (t + 1) ω‖ ^ 2 := by
            ext ω
            dsimp only [G]
            rw [quantileResidualCumulative_succ, norm_add_sq_real, norm_smul,
              Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ),
              real_inner_smul_left, real_inner_comm]
            ring
          have h_int12 : Integrable (fun ω ↦ (1 - θ) ^ 2 * ‖G t ω‖ ^ 2 +
              2 * (1 - θ) * @inner ℝ QuantileL2 _ (F (t + 1) ω) (G t ω)) P :=
            (hG2.const_mul _).add (hGF_int.const_mul _)
          rw [h_exp, integral_add h_int12 hF2,
            integral_add (hG2.const_mul _) (hGF_int.const_mul _),
            integral_const_mul, integral_const_mul, ih,
            hitem2 (Nat.lt_succ_self t),
            (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 t)).2.1]
          simp only [m, residualCumulativeSecondMoment_succ, mul_zero, add_zero]
    refine ⟨heq_m, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [m, residualCumulativeSecondMoment_zero]
      positivity
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
      rw [show m t = residualCumulativeSecondMoment hE.σ θ t from rfl,
        residualCumulativeSecondMoment_eq_sum]
      calc ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i)) * hE.σ i ^ 2
          ≤ ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i)) * hE.σBound ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              gcongr
              · exact hE.σ_nonneg i
              · exact hE.σ_le_σBound i
        _ = (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (2 * (t - i))) * hE.σBound ^ 2 :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (θ * (2 - θ))) * hE.σBound ^ 2 := by
              gcongr
              exact (hw.2.2.2.1 t ht1).2.2
        _ = hE.σBound ^ 2 / (θ * (2 - θ)) := by ring
  -- Item 4
  have hitem4 : ∀ t : ℕ, ∫ ω, (‖G t ω‖ ^ 2 - m t) ^ 2 ∂P ≤ c := by
    intro t
    have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ t).2.2
    have hm_nonneg : 0 ≤ m t := by
      rw [← (hitem3 t).1]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have h_dom : (fun ω ↦ (‖G t ω‖ ^ 2 - m t) ^ 2) ≤ fun ω ↦ ‖G t ω‖ ^ 4 + m t ^ 2 := by
      intro ω
      have h1 : (‖G t ω‖ ^ 2 - m t) ^ 2 ≤ (‖G t ω‖ ^ 2) ^ 2 + m t ^ 2 := by
        nlinarith [sq_nonneg (‖G t ω‖ ^ 2), hm_nonneg]
      calc (‖G t ω‖ ^ 2 - m t) ^ 2 ≤ (‖G t ω‖ ^ 2) ^ 2 + m t ^ 2 := h1
        _ = ‖G t ω‖ ^ 4 + m t ^ 2 := by ring
    have hint_lhs : Integrable (fun ω ↦ (‖G t ω‖ ^ 2 - m t) ^ 2) P := by
      refine Integrable.mono' (hG4.add (integrable_const (m t ^ 2)))
        ((((hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ t).aestronglyMeasurable.norm.pow
          2).sub aestronglyMeasurable_const).pow 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact h_dom ω
    have h_fourth : ∫ ω, ‖G t ω‖ ^ 4 ∂P ≤ (1 / θ) ^ 4 * hE.κBound := by
      by_cases ht0 : t = 0
      · subst ht0
        simp only [G, quantileResidualCumulative_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero]
        have := hE.κBound_nonneg
        positivity
      · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
        let W : ℝ := ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i)
        have hW_pos : 0 < W := by
          refine Finset.sum_pos (fun i _ ↦ pow_pos (by linarith : 0 < 1 - θ) _) ?_
          exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht1⟩⟩
        have hW_le : W ≤ 1 / θ := (hw.1 t ht1).2.2
        have h_pt : ∀ ω, ‖G t ω‖ ^ 4 ≤
            W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ ^ 4 := by
          intro ω
          have h_tri : ‖G t ω‖ ≤ ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ := by
            dsimp only [G, F]
            rw [quantileResidualCumulative_eq_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ) _)]
          have h_conv := (Even.convexOn_pow (by decide : Even 4)).map_sum_le
            (t := Finset.Icc 1 t)
            (w := fun i ↦ (1 - θ) ^ (t - i) / W) (p := fun i ↦ ‖F i ω‖)
            (fun i _ ↦ div_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ) _) hW_pos.le)
            (by rw [← Finset.sum_div, div_self hW_pos.ne'])
            (fun _ _ ↦ Set.mem_univ _)
          simp only [smul_eq_mul] at h_conv
          have h_sum_eq : (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖) =
              W * ∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (t - i) / W) * ‖F i ω‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hW_pos.ne']
          have h_pow4 : (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖) ^ 4 ≤
              W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ ^ 4 := by
            calc (∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖) ^ 4
                = W ^ 4 * (∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (t - i) / W) * ‖F i ω‖) ^ 4 := by
                    rw [h_sum_eq, mul_pow]
              _ ≤ W ^ 4 * ∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (t - i) / W) * ‖F i ω‖ ^ 4 := by
                    gcongr
              _ = W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ ^ 4 := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    field_simp [hW_pos.ne']
          exact (pow_le_pow_left₀ (norm_nonneg _) h_tri 4).trans h_pow4
        have hint_sum : Integrable (fun ω ↦
            W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ ^ 4) P :=
          (MeasureTheory.integrable_finsetSum _ fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            exact ((hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.2.const_mul _)).const_mul _
        calc ∫ ω, ‖G t ω‖ ^ 4 ∂P
            ≤ ∫ ω, W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ‖F i ω‖ ^ 4 ∂P :=
                integral_mono hG4 hint_sum h_pt
          _ = W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * ∫ ω, ‖F i ω‖ ^ 4 ∂P := by
                rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i hi ↦ by
                  rw [Finset.mem_Icc] at hi
                  exact (hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.2.const_mul _]
                congr 1
                refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
          _ ≤ W ^ 3 * ∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) * hE.κBound := by
                gcongr with i hi
                rw [Finset.mem_Icc] at hi
                exact ((hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀
                  hi.1).2.2.2).trans (hE.κ_le_κBound i)
          _ = W ^ 4 * hE.κBound := by
                rw [← Finset.sum_mul]
                dsimp only [W]
                ring
          _ ≤ (1 / θ) ^ 4 * hE.κBound := by
                have := hE.κBound_nonneg
                gcongr
    have h_m_sq : m t ^ 2 ≤ (1 / (θ * (2 - θ))) ^ 2 * hE.σBound ^ 4 := by
      have hm_le := (hitem3 t).2
      calc m t ^ 2 ≤ (hE.σBound ^ 2 / (θ * (2 - θ))) ^ 2 :=
              pow_le_pow_left₀ hm_nonneg hm_le 2
        _ = (1 / (θ * (2 - θ))) ^ 2 * hE.σBound ^ 4 := by ring
    calc ∫ ω, (‖G t ω‖ ^ 2 - m t) ^ 2 ∂P
        ≤ ∫ ω, (‖G t ω‖ ^ 4 + m t ^ 2) ∂P :=
            integral_mono hint_lhs (hG4.add (integrable_const _)) h_dom
      _ = (∫ ω, ‖G t ω‖ ^ 4 ∂P) + m t ^ 2 := by
            rw [integral_add hG4 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ (1 / θ) ^ 4 * hE.κBound + (1 / (θ * (2 - θ))) ^ 2 * hE.σBound ^ 4 :=
            add_le_add h_fourth h_m_sq
      _ = c := rfl
  -- Item 5
  let H : ℕ → Ω → ℝ := fun k ω ↦ ‖G k ω‖ ^ 2 - m k
  have hH_meas_lp : ∀ k : ℕ, AEStronglyMeasurable (H k) P := fun k ↦
    ((hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ k).aestronglyMeasurable.norm.pow 2).sub
      aestronglyMeasurable_const
  have hH_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ H k ω ^ 2) P := by
    intro k
    have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ k).2.2
    refine Integrable.mono' (hG4.add (integrable_const (m k ^ 2)))
      ((hH_meas_lp k).pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [H, Pi.add_apply]
    have hm_nonneg : 0 ≤ m k := by
      rw [← (hitem3 k).1]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (‖G k ω‖ ^ 2), hm_nonneg]
  have hH_prod_int : ∀ k l : ℕ, Integrable (fun ω ↦ H k ω * H l ω) P := by
    intro k l
    refine Integrable.mono' (((hH_sq_int k).add (hH_sq_int l)).div_const 2)
      ((hH_meas_lp k).mul (hH_meas_lp l)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply, Pi.div_apply]
    nlinarith [sq_nonneg (|H k ω| - |H l ω|), sq_abs (H k ω), sq_abs (H l ω)]
  have horth_H : ∀ s : ℕ,
      (∀ {i : ℕ}, s < i → ∫ ω, (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * H s ω ∂P = 0) ∧
      (∀ {i : ℕ}, s < i → ∫ ω, @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω ∂P = 0) := by
    intro s
    induction s with
    | zero =>
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [H, G, m]
    | succ s ih =>
        have h_rec : ∀ ω, H (s + 1) ω =
            (1 - θ) ^ 2 * H s ω + (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2) +
              2 * (1 - θ) * @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω) := by
          intro ω
          dsimp only [H, G, m]
          rw [quantileResidualCumulative_succ, residualCumulativeSecondMoment_succ,
            norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ),
            real_inner_smul_left, real_inner_comm]
          ring
        have hF_s1_sm : StronglyMeasurable[wesHistorySigma E (s + 1)]
            (F (s + 1)) :=
          stronglyMeasurable_quantileResidualLp_wesProcess E hθ_star μ₀ (Nat.le_add_left 1 s)
        have hB1_meas : Measurable[wesHistorySigma E (s + 1)]
            (fun ω ↦ ‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2) :=
          ((continuous_norm.pow 2).comp_stronglyMeasurable hF_s1_sm).sub
            stronglyMeasurable_const |>.measurable
        have hB1_aesm : AEStronglyMeasurable
            (fun ω ↦ ‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2) P :=
          ((hE.memLp_four_quantileResidualLp hθ_star μ₀
            (Nat.le_add_left 1 s)).aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const
        have hB1_sq : Integrable (fun ω ↦ (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2) ^ 2) P := by
          have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 s)).2.2
          refine Integrable.mono' ((hF4.const_mul 2).add (integrable_const (2 * hE.σ (s + 1) ^ 4)))
            (hB1_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖F (s + 1) ω‖ ^ 2 + hE.σ (s + 1) ^ 2)]
        have hB2_meas : Measurable[wesHistorySigma E (s + 1)]
            (fun ω ↦ @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) := by
          have hGs : StronglyMeasurable[wesHistorySigma E (s + 1)] (G s) :=
            (stronglyMeasurable_quantileResidualCumulative_wesProcess E hθ_star μ₀ θ s).mono
              (wesHistorySigma_mono E (Nat.le_succ s))
          exact (stronglyMeasurable_inner_quantileL2 hF_s1_sm hGs).measurable
        have hB2_aesm : AEStronglyMeasurable
            (fun ω ↦ @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) P :=
          aestronglyMeasurable_inner_quantileL2
            (hE.memLp_four_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 s)).aestronglyMeasurable
            (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ s).aestronglyMeasurable
        have hB2_sq : Integrable (fun ω ↦ (@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) ^ 2) P := by
          have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 s)).2.2
          have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ s).2.2
          refine Integrable.mono' ((hF4.add hG4).div_const 2)
            (hB2_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply, Pi.div_apply]
          have hcs := abs_real_inner_le_norm (F (s + 1) ω) (G s ω)
          have hsq : (@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) ^ 2 ≤
              ‖F (s + 1) ω‖ ^ 2 * ‖G s ω‖ ^ 2 := by
            calc (@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) ^ 2
                = |@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)| ^ 2 := (sq_abs _).symm
              _ ≤ (‖F (s + 1) ω‖ * ‖G s ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
              _ = ‖F (s + 1) ω‖ ^ 2 * ‖G s ω‖ ^ 2 := by ring
          nlinarith [sq_nonneg (‖F (s + 1) ω‖ ^ 2 - ‖G s ω‖ ^ 2)]
        refine ⟨fun {i} hi ↦ ?_, fun {i} hi ↦ ?_⟩
        · have hi1 : 1 ≤ i := by omega
          have hle : s + 1 ≤ i - 1 := by omega
          have horth1 := (orthogonal_of_adapted_sq_integrable hE hθ_star μ₀ θ hi1
            (hB1_meas.mono (wesHistorySigma_mono E hle) le_rfl) hB1_sq).1
          have horth2 := (orthogonal_of_adapted_sq_integrable hE hθ_star μ₀ θ hi1
            (hB2_meas.mono (wesHistorySigma_mono E hle) le_rfl) hB2_sq).1
          have hFi_aesm : AEStronglyMeasurable (fun ω ↦ ‖F i ω‖ ^ 2 - hE.σ i ^ 2) P :=
            ((hE.memLp_four_quantileResidualLp hθ_star μ₀ hi1).aestronglyMeasurable.norm.pow 2).sub
              aestronglyMeasurable_const
          have hFi_sq : Integrable (fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) ^ 2) P := by
            have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ hi1).2.2
            refine Integrable.mono' ((hF4.const_mul 2).add (integrable_const (2 * hE.σ i ^ 4)))
              (hFi_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (‖F i ω‖ ^ 2 + hE.σ i ^ 2)]
          have hp_a : Integrable (fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * H s ω) P := by
            refine Integrable.mono' ((hFi_sq.add (hH_sq_int s)).div_const 2)
              (hFi_aesm.mul (hH_meas_lp s)) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|‖F i ω‖ ^ 2 - hE.σ i ^ 2| - |H s ω|),
              sq_abs (‖F i ω‖ ^ 2 - hE.σ i ^ 2), sq_abs (H s ω)]
          have hp_b : Integrable (fun ω ↦
              (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) P := by
            refine Integrable.mono' ((hFi_sq.add hB1_sq).div_const 2)
              (hFi_aesm.mul hB1_aesm) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|‖F i ω‖ ^ 2 - hE.σ i ^ 2| -
                |‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2|),
              sq_abs (‖F i ω‖ ^ 2 - hE.σ i ^ 2), sq_abs (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)]
          have hp_c : Integrable (fun ω ↦
              (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) P := by
            refine Integrable.mono' ((hFi_sq.add hB2_sq).div_const 2)
              (hFi_aesm.mul hB2_aesm) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|‖F i ω‖ ^ 2 - hE.σ i ^ 2| -
              |@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)|),
              sq_abs (‖F i ω‖ ^ 2 - hE.σ i ^ 2),
              sq_abs (@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω))]
          have h_split : (fun ω ↦ (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * H (s + 1) ω) =
              fun ω ↦ ((1 - θ) ^ 2 * ((‖F i ω‖ ^ 2 - hE.σ i ^ 2) * H s ω) +
                (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) +
                2 * (1 - θ) * ((‖F i ω‖ ^ 2 - hE.σ i ^ 2) *
                  @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) := by
            ext ω
            rw [h_rec ω]
            ring
          have hp_ab : Integrable (fun ω ↦
              (1 - θ) ^ 2 * ((‖F i ω‖ ^ 2 - hE.σ i ^ 2) * H s ω) +
                (‖F i ω‖ ^ 2 - hE.σ i ^ 2) * (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) P :=
            (hp_a.const_mul _).add hp_b
          rw [h_split, integral_add hp_ab (hp_c.const_mul _),
            integral_add (hp_a.const_mul _) hp_b, integral_const_mul, integral_const_mul,
            ih.1 (by omega : s < i), horth1, horth2]
          ring
        · have hi1 : 1 ≤ i := by omega
          have hle : s + 1 ≤ i - 1 := by omega
          have horth1 := (orthogonal_of_adapted_sq_integrable hE hθ_star μ₀ θ hi1
            (hB1_meas.mono (wesHistorySigma_mono E hle) le_rfl) hB1_sq).2
          have horth2 := (orthogonal_of_adapted_sq_integrable hE hθ_star μ₀ θ hi1
            (hB2_meas.mono (wesHistorySigma_mono E hle) le_rfl) hB2_sq).2
          have hIn_aesm : AEStronglyMeasurable
              (fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) P :=
            aestronglyMeasurable_inner_quantileL2
              (hE.memLp_four_quantileResidualLp hθ_star μ₀ hi1).aestronglyMeasurable
              (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ
                (i - 1)).aestronglyMeasurable
          have hIn_sq : Integrable (fun ω ↦
              (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2) P := by
            have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀ hi1).2.2
            have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ (i - 1)).2.2
            refine Integrable.mono' ((hF4.add hG4).div_const 2)
              (hIn_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply, Pi.div_apply]
            have hcs := abs_real_inner_le_norm (F i ω) (G (i - 1) ω)
            have hsq : (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2 ≤
                ‖F i ω‖ ^ 2 * ‖G (i - 1) ω‖ ^ 2 := by
              calc (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)) ^ 2
                  = |@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| ^ 2 := (sq_abs _).symm
                _ ≤ (‖F i ω‖ * ‖G (i - 1) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
                _ = ‖F i ω‖ ^ 2 * ‖G (i - 1) ω‖ ^ 2 := by ring
            nlinarith [sq_nonneg (‖F i ω‖ ^ 2 - ‖G (i - 1) ω‖ ^ 2)]
          have hp_a : Integrable (fun ω ↦
              @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω) P := by
            refine Integrable.mono' ((hIn_sq.add (hH_sq_int s)).div_const 2)
              (hIn_aesm.mul (hH_meas_lp s)) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| - |H s ω|),
              sq_abs (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)), sq_abs (H s ω)]
          have hp_b : Integrable (fun ω ↦
              @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) P := by
            refine Integrable.mono' ((hIn_sq.add hB1_sq).div_const 2)
              (hIn_aesm.mul hB1_aesm) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| -
              |‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2|),
              sq_abs (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)),
              sq_abs (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)]
          have hp_c : Integrable (fun ω ↦
              @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) P := by
            refine Integrable.mono' ((hIn_sq.add hB2_sq).div_const 2)
              (hIn_aesm.mul hB2_aesm) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)| -
              |@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)|),
              sq_abs (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω)),
              sq_abs (@inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω))]
          have h_split : (fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H (s + 1) ω) =
              fun ω ↦ ((1 - θ) ^ 2 * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω) +
                @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                  (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) +
                2 * (1 - θ) * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                  @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω)) := by
            ext ω
            rw [h_rec ω]
            ring
          have hp_ab : Integrable (fun ω ↦
              (1 - θ) ^ 2 * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω) +
                @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                  (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) P :=
            (hp_a.const_mul _).add hp_b
          rw [h_split,
            integral_add (f := fun ω ↦
              (1 - θ) ^ 2 * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω) +
                @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                  (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2))
              (g := fun ω ↦ 2 * (1 - θ) * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                @inner ℝ QuantileL2 _ (F (s + 1) ω) (G s ω))) hp_ab (hp_c.const_mul _),
            integral_add (f := fun ω ↦
              (1 - θ) ^ 2 * (@inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) * H s ω))
              (g := fun ω ↦ @inner ℝ QuantileL2 _ (F i ω) (G (i - 1) ω) *
                (‖F (s + 1) ω‖ ^ 2 - hE.σ (s + 1) ^ 2)) (hp_a.const_mul _) hp_b,
            integral_const_mul, integral_const_mul,
            ih.2 (by omega : s < i), horth1, horth2]
          ring
  have hitem5 : ∀ {s t : ℕ}, s < t →
      ∫ ω, (‖G t ω‖ ^ 2 - m t) * (‖G s ω‖ ^ 2 - m s) ∂P ≤ (1 - θ) ^ (2 * (t - s)) * c := by
    intro s t hst
    have h_shift : ∀ d : ℕ,
        ∫ ω, H (s + d) ω * H s ω ∂P = (1 - θ) ^ (2 * d) * ∫ ω, H s ω ^ 2 ∂P := by
      intro d
      induction d with
      | zero =>
          simp only [Nat.add_zero, Nat.mul_zero, pow_zero, one_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
      | succ d ih =>
          have hFi_aesm : AEStronglyMeasurable
              (fun ω ↦ ‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) P :=
            ((hE.memLp_four_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 (s + d))).aestronglyMeasurable.norm.pow 2).sub
              aestronglyMeasurable_const
          have hFi_sq : Integrable (fun ω ↦
              (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) ^ 2) P := by
            have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 (s + d))).2.2
            refine Integrable.mono' ((hF4.const_mul 2).add
              (integrable_const (2 * hE.σ (s + d + 1) ^ 4)))
              (hFi_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (‖F (s + d + 1) ω‖ ^ 2 + hE.σ (s + d + 1) ^ 2)]
          have hIn_aesm : AEStronglyMeasurable
              (fun ω ↦ @inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)) P :=
            aestronglyMeasurable_inner_quantileL2
              (hE.memLp_four_quantileResidualLp hθ_star μ₀
                (Nat.le_add_left 1 (s + d))).aestronglyMeasurable
              (hE.memLp_four_quantileResidualCumulative hθ_star μ₀ θ
                (s + d)).aestronglyMeasurable
          have hIn_sq : Integrable (fun ω ↦
              (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)) ^ 2) P := by
            have hF4 := (hE.integrable_quantileResidualLp hθ_star μ₀
              (Nat.le_add_left 1 (s + d))).2.2
            have hG4 := (hE.integrable_quantileResidualCumulative hθ_star μ₀ θ (s + d)).2.2
            refine Integrable.mono' ((hF4.add hG4).div_const 2)
              (hIn_aesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply, Pi.div_apply]
            have hcs := abs_real_inner_le_norm (F (s + d + 1) ω) (G (s + d) ω)
            have hsq : (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)) ^ 2 ≤
                ‖F (s + d + 1) ω‖ ^ 2 * ‖G (s + d) ω‖ ^ 2 := by
              calc (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)) ^ 2
                  = |@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)| ^ 2 := (sq_abs _).symm
                _ ≤ (‖F (s + d + 1) ω‖ * ‖G (s + d) ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
                _ = ‖F (s + d + 1) ω‖ ^ 2 * ‖G (s + d) ω‖ ^ 2 := by ring
            nlinarith [sq_nonneg (‖F (s + d + 1) ω‖ ^ 2 - ‖G (s + d) ω‖ ^ 2)]
          have hp2 : Integrable (fun ω ↦
              (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) * H s ω) P := by
            refine Integrable.mono' ((hFi_sq.add (hH_sq_int s)).div_const 2)
              (hFi_aesm.mul (hH_meas_lp s)) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2| - |H s ω|),
              sq_abs (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2), sq_abs (H s ω)]
          have hp3 : Integrable (fun ω ↦
              @inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω) * H s ω) P := by
            refine Integrable.mono' ((hIn_sq.add (hH_sq_int s)).div_const 2)
              (hIn_aesm.mul (hH_meas_lp s)) (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            dsimp only [Pi.add_apply, Pi.div_apply]
            nlinarith [sq_nonneg (|@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)| -
                |H s ω|),
              sq_abs (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω)), sq_abs (H s ω)]
          have h_step : (fun ω ↦ H (s + d + 1) ω * H s ω) =
              fun ω ↦ ((1 - θ) ^ 2 * (H (s + d) ω * H s ω) +
                (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) * H s ω) +
                2 * (1 - θ) * (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω) *
                  H s ω) := by
            ext ω
            dsimp only [H, G, m]
            rw [quantileResidualCumulative_succ, residualCumulativeSecondMoment_succ,
              norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ),
              real_inner_smul_left, real_inner_comm]
            ring
          have horth_a := (horth_H s).1 (by omega : s < s + d + 1)
          have horth_b := (horth_H s).2 (by omega : s < s + d + 1)
          simp only [Nat.add_sub_cancel] at horth_b
          have hp_12 : Integrable (fun ω ↦
              (1 - θ) ^ 2 * (H (s + d) ω * H s ω) +
                (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) * H s ω) P :=
            ((hH_prod_int (s + d) s).const_mul _).add hp2
          rw [show s + (d + 1) = s + d + 1 by omega, h_step,
            integral_add (f := fun ω ↦
              (1 - θ) ^ 2 * (H (s + d) ω * H s ω) +
                (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) * H s ω)
              (g := fun ω ↦ 2 * (1 - θ) *
                (@inner ℝ QuantileL2 _ (F (s + d + 1) ω) (G (s + d) ω) * H s ω))
              hp_12 (hp3.const_mul _),
            integral_add (f := fun ω ↦ (1 - θ) ^ 2 * (H (s + d) ω * H s ω))
              (g := fun ω ↦ (‖F (s + d + 1) ω‖ ^ 2 - hE.σ (s + d + 1) ^ 2) * H s ω)
              ((hH_prod_int (s + d) s).const_mul _) hp2,
            integral_const_mul, integral_const_mul, ih, horth_a, horth_b]
          have hpow : (1 - θ) ^ (2 * (d + 1)) = (1 - θ) ^ 2 * (1 - θ) ^ (2 * d) := by
            rw [Nat.mul_succ, pow_add]
            ring
          rw [hpow]
          ring
    have heq_t : s + (t - s) = t := Nat.add_sub_of_le hst.le
    calc ∫ ω, (‖G t ω‖ ^ 2 - m t) * (‖G s ω‖ ^ 2 - m s) ∂P
        = ∫ ω, H (s + (t - s)) ω * H s ω ∂P := by rw [heq_t]
      _ = (1 - θ) ^ (2 * (t - s)) * ∫ ω, H s ω ^ 2 ∂P := h_shift (t - s)
      _ ≤ (1 - θ) ^ (2 * (t - s)) * c := by
            gcongr
            exact hitem4 s
  exact ⟨hitem1, hitem2, hitem3, hitem4, hitem5⟩

end Papers.arxiv_2606_05560
