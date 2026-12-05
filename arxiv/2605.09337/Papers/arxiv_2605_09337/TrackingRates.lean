module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.BoundednessAndTracking
public import Papers.arxiv_2605_09337.RateBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Finite-Horizon Tracking Error Bounds, Staleness Moment Rates, and Mean-Square Tracking Decay

This module formalizes Appendix C.1 of `arXiv:2605.09337v1` under standard Lean axioms:

1. **One-step conditional and total-expectation tracking contractions**: the residual forcing term
   `trackingResidualR`, the Young-inequality reduction `condExp_norm_sq_trackingError_young_le`
   valid for all positive fast-timescale step sizes $\beta_n > 0$, the strict contraction
   `condExp_norm_sq_trackingError_contraction_le` when $\beta_n < \frac{1}{2(4 K_2 + 1)}$, and
   their total-expectation counterparts `integral_norm_sq_trackingError_young_le` and
   `integral_norm_sq_trackingError_contraction_le`.
2. **Rate-admissible staleness and per-step delay expectation bound**: the strengthened moment
   condition `IsRateAdmissibleStaleness` ($\mathbb{E}[\tau^{2 + 2a}] < \infty$), its bounded-delay
   criterion `IsRateAdmissibleStaleness.of_bdd`, and the $\mathcal{O}(\alpha_n^2)$ per-step delay
   expectation bounds `exists_trackingDelaySum_expectation_le_alpha_sq` and
   `exists_delay_expectation_le_alpha_sq`.
3. **Finite-horizon tracking decomposition, polynomial mean-square rate, and $m^2 N^2$ scaling**:
   the effective bias coefficient `effectiveBiasK1`, active index predicate
   `isActiveTrackingIndex`, five-term finite-horizon tracking bound
   `finite_horizon_tracking_error_bound` (valid for arbitrary initial fast step-size scale
   $\beta > 0$), polynomial mean-square tracking decay `exists_mean_square_tracking_error_rate`
   and `exists_uniform_mean_square_tracking_error_rate`, and the $\mathcal{O}(m^2 N^2)$ leading
   constant verification `sum_leading_trackingConstant_div_beta_le_m_sq_N_sq`.

## Main declarations

* `Papers.arxiv_2605_09337.trackingResidualR`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_trackingError_young_le`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_trackingError_contraction_le`,
  `Papers.arxiv_2605_09337.integral_norm_sq_trackingError_young_le`,
  `Papers.arxiv_2605_09337.integral_norm_sq_trackingError_contraction_le`.
* `Papers.arxiv_2605_09337.IsRateAdmissibleStaleness`,
  `Papers.arxiv_2605_09337.IsRateAdmissibleStaleness.of_bdd`,
  `Papers.arxiv_2605_09337.delayPrefactorBound`,
  `Papers.arxiv_2605_09337.exists_trackingDelaySum_expectation_le_alpha_sq`,
  `Papers.arxiv_2605_09337.exists_delay_expectation_le_alpha_sq`.
* `Papers.arxiv_2605_09337.effectiveBiasK1`,
  `Papers.arxiv_2605_09337.isActiveTrackingIndex`,
  `Papers.arxiv_2605_09337.finite_horizon_tracking_error_bound`,
  `Papers.arxiv_2605_09337.exists_mean_square_tracking_error_rate`,
  `Papers.arxiv_2605_09337.exists_uniform_mean_square_tracking_error_rate`,
  `Papers.arxiv_2605_09337.sum_leading_trackingConstant_div_beta_le_m_sq_N_sq`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Proposition C.1 (`\label{propoenbound 1}`, lines 5155–5416) and
    total-expectation recursion (`\label{eq:total_exp_recap}`, lines 5477–5484):
    `trackingResidualR`, `condExp_norm_sq_trackingError_young_le`,
    `condExp_norm_sq_trackingError_contraction_le`,
    `integral_norm_sq_trackingError_young_le`,
    `integral_norm_sq_trackingError_contraction_le`.
  * Per-step delay expectation bound (`\label{Delaynew assumption}`, lines 5519–5530):
    `IsRateAdmissibleStaleness`, `IsRateAdmissibleStaleness.of_bdd`,
    `exists_trackingDelaySum_expectation_le_alpha_sq`, `exists_delay_expectation_le_alpha_sq`.
  * Proposition C.2 (`\label{thm:finite_horizon_alpha_beta_lambda}`, lines 5418–5613):
    `effectiveBiasK1`, `finite_horizon_tracking_error_bound`.
  * Corollary C.1 (`\label{mean square tracking raye}`, lines 5616–5637):
    `isActiveTrackingIndex`, `exists_mean_square_tracking_error_rate`,
    `exists_uniform_mean_square_tracking_error_rate`.
  * Remark C.1 (lines 5639–5641): `sum_leading_trackingConstant_div_beta_le_m_sq_N_sq`.

## Formalization notes

* Equation  (line 5520) claims the per-step bound
  $\mathbb{E}[D_n] = \mathcal{O}(\alpha_n^2) \mathbb{E}[\tau^2]$ under Assumption 5
  ($\mathbb{E}[\tau^2] < \infty$) alone, which fails for heavy-tailed $L^2$ delays when $2a > 1$
  (see `counterexample_delay_expectation_order` in `ErrataCounterexamples.lean`).
  `IsRateAdmissibleStaleness` strengthens Assumption 5 with finite $(2 + 2a)$-th moment
  $\mathbb{E}[\tau^{2 + 2a}] < \infty$, under which `exists_delay_expectation_le_alpha_sq`
  establishes $\mathbb{E}[D_n] \le C_D \mathbb{E}[\tau^2] \alpha_n^2$ for all $n \ge 0$.
* Proposition C.1 and Proposition C.2 inherit the $+2 K_{4,\lambda} \beta_n^2 \lambda_n^2$
  Taylor-bias variance term from `BoundednessAndTracking.lean`, absorbed into the Table 4 constant
  $C_2$ via `effectiveBiasK1`.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. One-Step Tracking Contraction and Total Expectation Bounds -/

/-- Deterministic residual forcing term $R_n = C_n + B_n^2 / \beta_n$ in the one-step
mean-square tracking recursion. -/
noncomputable def trackingResidualR
    (c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 : ℝ) : ℝ :=
  trackingNoiseTermC c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 +
    (trackingCoeffB A_bar L K5 α_n) ^ 2 / β_n

/-- Definitional expansion of `trackingResidualR`. -/
theorem trackingResidualR_def
    (c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 : ℝ) :
    trackingResidualR c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 =
      trackingNoiseTermC c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 +
        (trackingCoeffB A_bar L K5 α_n) ^ 2 / β_n := by rfl

@[simp, grind =]
theorem trackingResidualR_apply
    (c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 : ℝ) :
    trackingResidualR c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 =
      2 * K3 * β_n ^ 2 / lam_n ^ 2 + β_n / c2 * K1 ^ 2 * lam_n ^ 2 +
        2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + 2 * K4 * β_n ^ 2 +
        2 * K4_lam * β_n ^ 2 * lam_n ^ 2 + (2 * A_bar * L * K5 * α_n) ^ 2 / β_n := by
  rw [trackingResidualR_def, trackingNoiseTermC_apply, trackingCoeffB_apply]

/-- Nonnegativity of `trackingResidualR` under nonnegative variance coefficients and positive
Young and fast-timescale parameters. -/
theorem trackingResidualR_nonneg {c2 K3 K4 K4_lam β_n : ℝ}
    (hc2 : 0 < c2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK4_lam : 0 ≤ K4_lam) (hβ : 0 < β_n)
    (K1 α_n lam_n L A_bar K5 : ℝ) :
    0 ≤ trackingResidualR c2 K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 := by
  rw [trackingResidualR_apply]; positivity

private theorem integrable_of_bounded_nat_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (g : ℕ → ℝ) {τ_n : Ω → ℕ} {n : ℕ}
    (hmeas : Measurable τ_n) (hle : ∀ ω, τ_n ω ≤ n) :
    Integrable (fun ω ↦ g (τ_n ω)) μ := by
  refine Integrable.of_bound ((measurable_of_countable g).comp hmeas).aestronglyMeasurable
    (∑ t ∈ Finset.range (n + 1), |g t|) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun t ↦ |g t|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle ω)))

private lemma contraction_coeff_le {K2 b : ℝ} (hK2 : 0 ≤ K2)
    (hb : b < 1 / (2 * (4 * K2 + 1))) (hb0 : 0 < b) :
    1 - (3 / 2) * b + (4 * K2 + 1) * b ^ 2 ≤ 1 - b := by
  have hmul : (4 * K2 + 1) * b < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (4 * K2 + 1))).mp hb
    linarith
  nlinarith

/-- One-step conditional mean-square tracking inequality after applying Young's inequality with
$c_2 = 1 / 4$, valid for every honest worker $w \in \mathcal{A}^c$ and every positive fast
step size $\beta_n > 0$. -/
theorem condExp_norm_sq_trackingError_young_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ : 0 < β n) :
    μ[fun ω ↦ ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        (1 - (3 / 2) * β n + (4 * K2 + 1) * β n ^ 2) *
          ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        trackingResidualR (1 / 4) K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5 +
        trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) := by
  filter_upwards [condExp_norm_sq_trackingError_succ_le hf hA hp hx₀ hw hy₀ hα hβ.le
    (by norm_num : (0 : ℝ) < 1 / 4)] with ω hω
  let en := ‖trackingError A gradf (x n ω) (y n ω) w‖
  let Bn := trackingCoeffB A_bar L K5 (α n)
  have hyoung : Bn * en ≤ (1 / 4) * β n * en ^ 2 + Bn ^ 2 / β n := by
    have hdiv : 0 ≤ ((1 / 2) * β n * en - Bn) ^ 2 / β n := div_nonneg (sq_nonneg _) hβ.le
    have hrew : ((1 / 2) * β n * en - Bn) ^ 2 / β n =
        (1 / 4) * β n * en ^ 2 + Bn ^ 2 / β n - Bn * en := by
      field_simp [hβ.ne']; ring
    linarith
  rw [trackingResidualR_def]; rw [trackingCoeffA_apply] at hω
  dsimp only [en, Bn] at hyoung; linarith

/-- **Proposition C.1** (`\label{propoenbound 1}`, lines 5155–5416): conditional mean-square
tracking contraction for an honest worker $w \in \mathcal{A}^c$ whenever
$0 < \beta_n < \frac{1}{2(4 K_2 + 1)}$. -/
theorem condExp_norm_sq_trackingError_contraction_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ_pos : 0 < β n)
    (hβ_lt : β n < 1 / (2 * (4 * K2 + 1))) :
    μ[fun ω ↦ ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦
        (1 - β n) * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 +
        trackingResidualR (1 / 4) K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5 +
        trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) := by
  have hcoeff := contraction_coeff_le hp.K2_nonneg hβ_lt hβ_pos
  filter_upwards [condExp_norm_sq_trackingError_young_le hf hA hp hx₀ hw hy₀ hα hβ_pos] with ω hω
  have hterm := mul_le_mul_of_nonneg_right hcoeff
    (sq_nonneg ‖trackingError A gradf (x n ω) (y n ω) w‖)
  linarith

/-- Total-expectation one-step mean-square tracking inequality valid for every honest worker
$w \in \mathcal{A}^c$ and every positive fast step size $\beta_n > 0$. -/
theorem integral_norm_sq_trackingError_young_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ : 0 < β n) :
    (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
      (1 - (3 / 2) * β n + (4 * K2 + 1) * β n ^ 2) *
        (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) +
      trackingResidualR (1 / 4) K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5 +
      ∫ ω, trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) ∂μ := by
  let c := 1 - (3 / 2) * β n + (4 * K2 + 1) * β n ^ 2
  let Rn := trackingResidualR (1 / 4) K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5
  let f1 : Ω → ℝ := fun ω ↦ c * ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2
  let f2 : Ω → ℝ := fun _ ↦ Rn
  let f3 : Ω → ℝ := fun ω ↦ trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w)
  have hf1_int : Integrable f1 μ :=
    ((hp.memLp_trackingError hf hx₀ hw hy₀ n).norm.integrable_sq).const_mul c
  have hf2_int : Integrable f2 μ := integrable_const Rn
  have hf3_int : Integrable f3 μ := integrable_of_bounded_nat_comp
    (trackingDelayTermD K2 L A_bar K5 α (β n) n)
    ((hp.adapted_τ w n).mono (ℱ.le n)).measurable (fun ω ↦ hp.τ_le n ω w)
  have hmono := integral_mono_ae integrable_condExp ((hf1_int.add hf2_int).add hf3_int)
    (condExp_norm_sq_trackingError_young_le hf hA hp hx₀ hw hy₀ hα hβ)
  have hrhs_eq : (∫ ω, (f1 + f2 + f3) ω ∂μ) =
      c * (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) + Rn +
        ∫ ω, trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) ∂μ := by
    have h1 := integral_add (hf1_int.add hf2_int) hf3_int
    have h2 := integral_add hf1_int hf2_int
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp [f1, f2, f3, integral_const_mul]
  rw [integral_condExp (ℱ.le n), hrhs_eq] at hmono
  exact hmono

/-- Total-expectation one-step mean-square tracking contraction (`\label{eq:total_exp_recap}`,
line 5480) for an honest worker $w \in \mathcal{A}^c$ whenever
$0 < \beta_n < \frac{1}{2(4 K_2 + 1)}$. -/
theorem integral_norm_sq_trackingError_contraction_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf α β lam x y τ_w g_tilde h_tilde B_bias
      K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hα : ∀ k, 0 ≤ α k) {n : ℕ} (hβ_pos : 0 < β n)
    (hβ_lt : β n < 1 / (2 * (4 * K2 + 1))) :
    (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
      (1 - β n) * (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) +
      trackingResidualR (1 / 4) K1 K3 K4 K4_lam (α n) (β n) (lam n) L A_bar K5 +
      ∫ ω, trackingDelayTermD K2 L A_bar K5 α (β n) n (τ_w n ω w) ∂μ := by
  have hint_nn : 0 ≤ ∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hterm := mul_le_mul_of_nonneg_right
    (contraction_coeff_le hp.K2_nonneg hβ_lt hβ_pos) hint_nn
  linarith [integral_norm_sq_trackingError_young_le hf hA hp hx₀ hw hy₀ hα hβ_pos]

/-! ### 2. Rate-Admissible Staleness and Per-Step Delay Expectation Rate -/

/-- Strengthened staleness assumption for polynomial convergence rates (repairing Equation
`\label{Delaynew assumption}`, line 5520): `IsL2DominatedStaleness μ τ_w τ` together with
finite $(2 + 2a)$-th moment `Integrable (fun ω ↦ (τ ω : ℝ) ^ (2 + 2 * a)) μ`. -/
def IsRateAdmissibleStaleness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (τ_w : ℕ → Ω → Fin N → ℕ) (τ : Ω → ℕ) (a : ℝ) : Prop :=
  IsL2DominatedStaleness μ τ_w τ ∧ Integrable (fun ω ↦ (τ ω : ℝ) ^ (2 + 2 * a)) μ

/-- Definitional expansion of `IsRateAdmissibleStaleness`. -/
theorem isRateAdmissibleStaleness_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (τ_w : ℕ → Ω → Fin N → ℕ) (τ : Ω → ℕ) (a : ℝ) :
    IsRateAdmissibleStaleness μ τ_w τ a =
      (IsL2DominatedStaleness μ τ_w τ ∧ Integrable (fun ω ↦ (τ ω : ℝ) ^ (2 + 2 * a)) μ) := by rfl

/-- Characterization of `IsRateAdmissibleStaleness`. -/
@[simp, grind =]
theorem isRateAdmissibleStaleness_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} {a : ℝ} :
    IsRateAdmissibleStaleness μ τ_w τ a ↔
      IsL2DominatedStaleness μ τ_w τ ∧ Integrable (fun ω ↦ (τ ω : ℝ) ^ (2 + 2 * a)) μ := by rfl

namespace IsRateAdmissibleStaleness

/-- Projection to Assumption 5 (`IsL2DominatedStaleness`). -/
theorem to_isL2DominatedStaleness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} {a : ℝ}
    (h : IsRateAdmissibleStaleness μ τ_w τ a) :
    IsL2DominatedStaleness μ τ_w τ :=
  h.1

/-- An almost surely bounded staleness bound satisfies `IsRateAdmissibleStaleness` for every
exponent `a ≥ 0` on a finite measure space. -/
theorem of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} {M : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hmeas : Measurable τ) (hbdd : ∀ᵐ ω ∂μ, τ ω ≤ M)
    (hdom : ∀ w : Fin N, ∀ n ≥ 1, ∀ᵐ ω ∂μ, τ_w n ω w ≤ τ ω) :
    IsRateAdmissibleStaleness μ τ_w τ a := by
  have hcast_meas : Measurable (fun ω ↦ (τ ω : ℝ)) := measurable_from_top.comp hmeas
  have hL2 : MemLp (fun ω ↦ (τ ω : ℝ)) 2 μ := by
    refine MemLp.of_bound hcast_meas.aestronglyMeasurable (M : ℝ) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hω
  have hpow_int : Integrable (fun ω ↦ (τ ω : ℝ) ^ (2 + 2 * a)) μ := by
    refine Integrable.of_bound (hcast_meas.pow_const (2 + 2 * a)).aestronglyMeasurable
      ((M : ℝ) ^ (2 + 2 * a)) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hω) (by linarith)
  exact ⟨isL2DominatedStaleness_iff.mpr ⟨hmeas, hL2, hdom⟩, hpow_int⟩

end IsRateAdmissibleStaleness

/-- Uniform prefactor bound
$(4 K_2 \beta^2 + 1) L^2 \bar{A}^2 K_5^2$ for the delay term $D_n$ when
$\beta_n = \beta (1 + n)^{-b}$ with $b \ge 0$. -/
def delayPrefactorBound (K2 L A_bar K5 β : ℝ) : ℝ :=
  (4 * K2 * β ^ 2 + 1) * L ^ 2 * A_bar ^ 2 * K5 ^ 2

/-- Definitional expansion of `delayPrefactorBound`. -/
theorem delayPrefactorBound_def (K2 L A_bar K5 β : ℝ) :
    delayPrefactorBound K2 L A_bar K5 β =
      (4 * K2 * β ^ 2 + 1) * L ^ 2 * A_bar ^ 2 * K5 ^ 2 := by rfl

/-- Evaluation formula for `delayPrefactorBound`. -/
@[simp, grind =]
theorem delayPrefactorBound_apply (K2 L A_bar K5 β : ℝ) :
    delayPrefactorBound K2 L A_bar K5 β =
      (4 * K2 * β ^ 2 + 1) * L ^ 2 * A_bar ^ 2 * K5 ^ 2 := by rfl

private theorem rpow_neg_sq {x a : ℝ} (hx : 0 < x) : (x ^ (-a)) ^ 2 = x ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast (x ^ (-a)) 2, ← Real.rpow_mul hx.le]
  congr 1; ring

private theorem trackingDelaySum_le_pointwise {α a : ℝ} (ha : 0 < a)
    {n τ_val τ_dom : ℕ} (hn : 1 ≤ n) (hτ : τ_val ≤ τ_dom) :
    trackingDelaySum (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a)) n τ_val ≤
      ((2 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ 2 +
        2 * (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 + 2 * a)) *
        (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 := by
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  have hn_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hα_sq : α_seq n ^ 2 = α ^ 2 * (1 + (n : ℝ)) ^ (-(2 * a)) := by
    dsimp [α_seq]; rw [mul_pow, rpow_neg_sq hn_pos]
  have hτ_cast : (τ_val : ℝ) ≤ (τ_dom : ℝ) := by exact_mod_cast hτ
  have hcard_le : ((Finset.Ico (n - τ_val) n).card : ℝ) ≤ τ_val := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : n - (n - τ_val) ≤ τ_val)
  by_cases hτ_half : 2 * τ_dom ≤ n
  · have hterm : ∀ k ∈ Finset.Ico (n - τ_val) n,
        α_seq k ^ 2 ≤ (2 : ℝ) ^ (2 * a) * α_seq n ^ 2 := fun k hk ↦ by
      have hk_lo := (Finset.mem_Ico.mp hk).1
      have hk_half : (1 + (n : ℝ)) / 2 ≤ 1 + (k : ℝ) := by
        have : (n : ℝ) + 1 ≤ 2 * (1 + (k : ℝ)) := by exact_mod_cast (by omega : n + 1 ≤ 2 * (1 + k))
        linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk_half (by linarith : -(2 * a) ≤ 0)
      have hdiv : ((1 + (n : ℝ)) / 2) ^ (-(2 * a)) =
          (2 : ℝ) ^ (2 * a) * (1 + (n : ℝ)) ^ (-(2 * a)) := by
        rw [Real.div_rpow hn_pos.le (by positivity), div_eq_inv_mul,
          ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
      dsimp only [α_seq]; rw [mul_pow, rpow_neg_sq (by positivity), hα_sq]
      calc α ^ 2 * (1 + (k : ℝ)) ^ (-(2 * a))
          ≤ α ^ 2 * ((2 : ℝ) ^ (2 * a) * (1 + (n : ℝ)) ^ (-(2 * a))) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq hdiv) (sq_nonneg α)
        _ = (2 : ℝ) ^ (2 * a) * (α ^ 2 * (1 + (n : ℝ)) ^ (-(2 * a))) := by ring
    have hsum : trackingDelaySum α_seq n τ_val ≤
        (2 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ 2 * α_seq n ^ 2 := by
      rw [trackingDelaySum_def]
      have hs : ∑ k ∈ Finset.Ico (n - τ_val) n, α_seq k ^ 2 ≤
          (τ_val : ℝ) * ((2 : ℝ) ^ (2 * a) * α_seq n ^ 2) :=
        (Finset.sum_le_sum hterm).trans (by
          simpa using mul_le_mul_of_nonneg_right hcard_le (by positivity))
      have hsq : (τ_val : ℝ) ^ 2 ≤ (τ_dom : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_cast 2
      calc (τ_val : ℝ) * ∑ k ∈ Finset.Ico (n - τ_val) n, α_seq k ^ 2
          ≤ (τ_val : ℝ) * ((τ_val : ℝ) * ((2 : ℝ) ^ (2 * a) * α_seq n ^ 2)) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ 2 * α_seq n ^ 2 := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
              (by positivity : 0 ≤ (2 : ℝ) ^ (2 * a))) (sq_nonneg (α_seq n))
            linarith
    have h0 : 0 ≤ 2 * (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 + 2 * a) * α_seq n ^ 2 := by positivity
    linarith
  · have hn_lt : n < 2 * τ_dom := Nat.lt_of_not_ge hτ_half
    have hτ_pos : (0 : ℝ) < (τ_dom : ℝ) := by exact_mod_cast (by omega : 1 ≤ τ_dom)
    have hterm : ∀ k ∈ Finset.Ico (n - τ_val) n, α_seq k ^ 2 ≤ α ^ 2 := fun k _ ↦ by
      have hk1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : (1 + (k : ℝ)) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
      have h0 : 0 ≤ (1 + (k : ℝ)) ^ (-a) := Real.rpow_nonneg (by positivity) _
      have hsq : ((1 + (k : ℝ)) ^ (-a)) ^ 2 ≤ 1 := by nlinarith
      dsimp only [α_seq]; rw [mul_pow]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
    have hcard_n : ((Finset.Ico (n - τ_val) n).card : ℝ) ≤ 2 * (τ_dom : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : n - (n - τ_val) ≤ 2 * τ_dom)
    have hsum : trackingDelaySum α_seq n τ_val ≤ 2 * (τ_dom : ℝ) ^ 2 * α ^ 2 := by
      rw [trackingDelaySum_def]
      calc (τ_val : ℝ) * ∑ k ∈ Finset.Ico (n - τ_val) n, α_seq k ^ 2
          ≤ (τ_val : ℝ) * (((Finset.Ico (n - τ_val) n).card : ℝ) * α ^ 2) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans (by simp))
              (Nat.cast_nonneg _)
        _ ≤ (τ_dom : ℝ) * (2 * (τ_dom : ℝ) * α ^ 2) :=
            mul_le_mul hτ_cast (mul_le_mul_of_nonneg_right hcard_n (sq_nonneg α))
              (by positivity) (Nat.cast_nonneg _)
        _ = 2 * (τ_dom : ℝ) ^ 2 * α ^ 2 := by ring
    have hrpow_3 : (1 : ℝ) ≤
        (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 * a) * (1 + (n : ℝ)) ^ (-(2 * a)) := by
      have h1n : 1 + (n : ℝ) ≤ 3 * (τ_dom : ℝ) := by exact_mod_cast (by omega : 1 + n ≤ 3 * τ_dom)
      have hpow : (1 + (n : ℝ)) ^ (2 * a) ≤ (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 * a) :=
        (Real.rpow_le_rpow hn_pos.le h1n (by positivity)).trans_eq
          (Real.mul_rpow (by norm_num) hτ_pos.le)
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le (-(2 * a)))
      rwa [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hmul
    have hτ_rpow : (τ_dom : ℝ) ^ 2 * (τ_dom : ℝ) ^ (2 * a) = (τ_dom : ℝ) ^ (2 + 2 * a) := by
      rw [← Real.rpow_two (τ_dom : ℝ), ← Real.rpow_add hτ_pos]
    have hmain : trackingDelaySum α_seq n τ_val ≤
        2 * (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 + 2 * a) * α_seq n ^ 2 := by
      calc trackingDelaySum α_seq n τ_val
          ≤ 2 * (τ_dom : ℝ) ^ 2 * α ^ 2 * 1 := by linarith
        _ ≤ 2 * (τ_dom : ℝ) ^ 2 * α ^ 2 *
              ((3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 * a) * (1 + (n : ℝ)) ^ (-(2 * a))) :=
            mul_le_mul_of_nonneg_left hrpow_3 (by positivity)
        _ = 2 * (3 : ℝ) ^ (2 * a) * ((τ_dom : ℝ) ^ 2 * (τ_dom : ℝ) ^ (2 * a)) *
              (α ^ 2 * (1 + (n : ℝ)) ^ (-(2 * a))) := by ring
        _ = 2 * (3 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ (2 + 2 * a) * α_seq n ^ 2 := by
            rw [hτ_rpow, hα_sq]
    have h0 : 0 ≤ (2 : ℝ) ^ (2 * a) * (τ_dom : ℝ) ^ 2 * α_seq n ^ 2 := by positivity
    linarith

/-- Expected cumulative delay bound: under `IsRateAdmissibleStaleness μ τ_w τ a` with `a > 0`,
$\mathbb{E}[\tau_n^{(w)} \sum_{k = n - \tau_n^{(w)}}^{n-1} \alpha_k^2] \le C_S \mathbb{E}[\tau^2]
\alpha_n^2$ for all $w$ and $n \ge 0$. -/
theorem exists_trackingDelaySum_expectation_le_alpha_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} {a α : ℝ}
    (hτ : IsRateAdmissibleStaleness μ τ_w τ a) (ha : 0 < a)
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) :
    ∃ C_S > 0, ∀ (w : Fin N) (n : ℕ),
      (∫ ω, trackingDelaySum (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a)) n (τ_w n ω w) ∂μ) ≤
        C_S * (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 := by
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  have hτ_sq_int : Integrable (fun ω ↦ (τ ω : ℝ) ^ 2) μ := hτ.1.integrable_sq
  have hτ_dom := (isL2DominatedStaleness_iff.mp hτ.1).2.2
  rcases eq_or_lt_of_le (integral_nonneg fun ω ↦ sq_nonneg (τ ω : ℝ)) with hE_zero | hE_pos
  · refine ⟨1, one_pos, fun w n ↦ ?_⟩
    rw [← hE_zero, mul_zero, zero_mul]
    cases n with
    | zero => simp [trackingDelaySum_zero_left]
    | succ m =>
      have hsq_ae : (fun ω ↦ (τ ω : ℝ) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hτ_sq_int).mp hE_zero.symm
      have hsum_ae :
          (fun ω ↦ trackingDelaySum α_seq (m + 1) (τ_w (m + 1) ω w)) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hsq_ae, hτ_dom w (m + 1) (Nat.succ_pos m)] with ω hsqω hdomω
        have hτ0 : τ ω = 0 := Nat.cast_eq_zero.mp (sq_eq_zero_iff.mp hsqω)
        simp [Nat.le_zero.mp (hdomω.trans hτ0.le)]
      rw [integral_congr_ae hsum_ae, integral_zero]
  · let E2 : ℝ := ∫ ω, (τ ω : ℝ) ^ 2 ∂μ
    let E2a : ℝ := ∫ ω, (τ ω : ℝ) ^ (2 + 2 * a) ∂μ
    have hE2a_nonneg : 0 ≤ E2a := integral_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    let C_S : ℝ := (2 : ℝ) ^ (2 * a) + 2 * (3 : ℝ) ^ (2 * a) * E2a / E2
    refine ⟨C_S, by positivity, fun w n ↦ ?_⟩
    cases n with
    | zero => simp only [trackingDelaySum_zero_left, integral_zero]; positivity
    | succ m =>
      let f_dom : Ω → ℝ := fun ω ↦
        ((2 : ℝ) ^ (2 * a) * (τ ω : ℝ) ^ 2 +
          2 * (3 : ℝ) ^ (2 * a) * (τ ω : ℝ) ^ (2 + 2 * a)) * α_seq (m + 1) ^ 2
      have hf_dom_int : Integrable f_dom μ :=
        ((hτ_sq_int.const_mul _).add (hτ.2.const_mul _)).mul_const _
      have hD_int : Integrable (fun ω ↦ trackingDelaySum α_seq (m + 1) (τ_w (m + 1) ω w)) μ :=
        integrable_of_bounded_nat_comp (trackingDelaySum α_seq (m + 1)) (hτ_meas (m + 1) w)
          (fun ω ↦ hτ_le (m + 1) ω w)
      have hae : (fun ω ↦ trackingDelaySum α_seq (m + 1) (τ_w (m + 1) ω w)) ≤ᵐ[μ] f_dom := by
        filter_upwards [hτ_dom w (m + 1) (Nat.succ_pos m)] with ω hω
        exact trackingDelaySum_le_pointwise ha (Nat.succ_pos m) hω
      refine (integral_mono_ae hD_int hf_dom_int hae).trans_eq ?_
      change (∫ ω, ((2 : ℝ) ^ (2 * a) * (τ ω : ℝ) ^ 2 +
          2 * (3 : ℝ) ^ (2 * a) * (τ ω : ℝ) ^ (2 + 2 * a)) * α_seq (m + 1) ^ 2 ∂μ) = _
      rw [integral_mul_const, integral_add (hτ_sq_int.const_mul _) (hτ.2.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [C_S, E2, E2a, α_seq]; field_simp [hE_pos.ne']

/-- Repaired per-step delay expectation bound (Eq. `\label{Delaynew assumption}`, line 5520):
under `IsRateAdmissibleStaleness μ τ_w τ a` with `a > 0`, `b ≥ 0`, `β ≥ 0`, `K2 ≥ 0`, and causal
delays, there exists `C_D > 0` such that
$\mathbb{E}[D_n^{(w)}] \le C_D \, \mathbb{E}[\tau^2] \, \alpha_n^2$ for all $w$ and $n \ge 0$. -/
theorem exists_delay_expectation_le_alpha_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ} {a b α β K2 L A_bar K5 : ℝ}
    (hτ : IsRateAdmissibleStaleness μ τ_w τ a) (ha : 0 < a) (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (hK2 : 0 ≤ K2)
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hτ_meas : ∀ n w, Measurable (fun ω ↦ τ_w n ω w)) :
    ∃ C_D > 0, ∀ (w : Fin N) (n : ℕ),
      (∫ ω, trackingDelayTermD K2 L A_bar K5
          (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a)) (β * (1 + (n : ℝ)) ^ (-b)) n
          (τ_w n ω w) ∂μ) ≤
        C_D * (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 := by
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  let M_pref : ℝ := delayPrefactorBound K2 L A_bar K5 β
  rcases exists_trackingDelaySum_expectation_le_alpha_sq (α := α) hτ ha hτ_le hτ_meas with
    ⟨C_S, hC_S, hS_le⟩
  refine ⟨max M_pref 1 * C_S, by positivity, fun w n ↦ ?_⟩
  let c_n : ℝ :=
    4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * (β * (1 + (n : ℝ)) ^ (-b)) ^ 2 +
      L ^ 2 * A_bar ^ 2 * K5 ^ 2
  have hc_n_le : c_n ≤ M_pref := by
    have hn1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (1 + (n : ℝ)) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hβn_sq : (β * (1 + (n : ℝ)) ^ (-b)) ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    dsimp only [c_n, M_pref]; rw [delayPrefactorBound_apply]
    have h4 := mul_le_mul_of_nonneg_left hβn_sq
      (by positivity : 0 ≤ 4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2)
    linarith
  have hD_eq :
      (∫ ω, trackingDelayTermD K2 L A_bar K5 α_seq (β * (1 + (n : ℝ)) ^ (-b)) n
          (τ_w n ω w) ∂μ) =
        c_n * ∫ ω, trackingDelaySum α_seq n (τ_w n ω w) ∂μ := by
    have heq : (fun ω ↦ trackingDelayTermD K2 L A_bar K5 α_seq (β * (1 + (n : ℝ)) ^ (-b)) n
          (τ_w n ω w)) =
        fun ω ↦ c_n * trackingDelaySum α_seq n (τ_w n ω w) := by
      ext ω; exact trackingDelayTermD_apply K2 L A_bar K5 α_seq _ n (τ_w n ω w)
    rw [heq, integral_const_mul]
  have hsum_nn : 0 ≤ ∫ ω, trackingDelaySum α_seq n (τ_w n ω w) ∂μ :=
    integral_nonneg fun _ ↦ trackingDelaySum_nonneg α_seq n _
  calc (∫ ω, trackingDelayTermD K2 L A_bar K5 α_seq (β * (1 + (n : ℝ)) ^ (-b)) n
          (τ_w n ω w) ∂μ)
      = c_n * ∫ ω, trackingDelaySum α_seq n (τ_w n ω w) ∂μ := hD_eq
    _ ≤ max M_pref 1 * ∫ ω, trackingDelaySum α_seq n (τ_w n ω w) ∂μ :=
        mul_le_mul_of_nonneg_right (hc_n_le.trans (le_max_left M_pref 1)) hsum_nn
    _ ≤ max M_pref 1 * (C_S * (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * α_seq n ^ 2) :=
        mul_le_mul_of_nonneg_left (hS_le w n) (le_trans zero_le_one (le_max_right M_pref 1))
    _ = (max M_pref 1 * C_S) * (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) * α_seq n ^ 2 := by ring

/-! ### 3. Proposition C.2, Corollary C.1, and Remark C.1 -/

/-- Effective bias coefficient $\sqrt{K_1^2 + 2 c_2 \beta_0 K_{4,\lambda}}$ absorbing the
$2 K_{4,\lambda} \beta_n^2 \lambda_n^2$ Taylor-bias variance term into the Table 4 bias constant
$C_2$ when $\beta_n \le \beta_0$. -/
noncomputable def effectiveBiasK1 (K1 K4_lam β_0 c2 : ℝ) : ℝ :=
  Real.sqrt (K1 ^ 2 + 2 * c2 * β_0 * K4_lam)

/-- Definitional expansion of `effectiveBiasK1`. -/
theorem effectiveBiasK1_def (K1 K4_lam β_0 c2 : ℝ) :
    effectiveBiasK1 K1 K4_lam β_0 c2 = Real.sqrt (K1 ^ 2 + 2 * c2 * β_0 * K4_lam) := by rfl

@[simp, grind =]
theorem effectiveBiasK1_zero (β_0 c2 : ℝ) :
    effectiveBiasK1 0 0 β_0 c2 = 0 := by
  simp [effectiveBiasK1_def]

/-- Nonnegativity of `effectiveBiasK1`. -/
theorem effectiveBiasK1_nonneg (K1 K4_lam β_0 c2 : ℝ) :
    0 ≤ effectiveBiasK1 K1 K4_lam β_0 c2 :=
  Real.sqrt_nonneg _

/-- Exact square of `effectiveBiasK1` under nonnegative parameters. -/
theorem sq_effectiveBiasK1 {K1 K4_lam β_0 c2 : ℝ}
    (hK4 : 0 ≤ K4_lam) (hβ : 0 ≤ β_0) (hc2 : 0 ≤ c2) :
    effectiveBiasK1 K1 K4_lam β_0 c2 ^ 2 = K1 ^ 2 + 2 * c2 * β_0 * K4_lam :=
  Real.sq_sqrt (by positivity)

/-- Algebraic five-term polynomial bound on `trackingResidualR + C_D * E_tau_sq * α_n^2`. -/
theorem trackingResidualR_plus_delay_le_sum_five
    {K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam a b p : ℝ}
    (hK4_lam : 0 ≤ K4_lam) (hβ : 0 < β) (hb : 0 ≤ b) (n : ℕ) :
    trackingResidualR (1 / 4) K1 K3 K4 K4_lam
        (α * (1 + (n : ℝ)) ^ (-a)) (β * (1 + (n : ℝ)) ^ (-b)) (lam * (1 + (n : ℝ)) ^ (-p))
        L A_bar K5 +
      C_D * E_tau_sq * (α * (1 + (n : ℝ)) ^ (-a)) ^ 2 ≤
      ∑ j : Fin 5,
        trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4)) K3 K4 K5 L A_bar (1 / 4)
          C_D E_tau_sq α β lam j *
          (1 + (n : ℝ)) ^ (-trackingExponent a b p j) := by
  let α_n := α * (1 + (n : ℝ)) ^ (-a)
  let β_n := β * (1 + (n : ℝ)) ^ (-b)
  let lam_n := lam * (1 + (n : ℝ)) ^ (-p)
  let K1_eff := effectiveBiasK1 K1 K4_lam β (1 / 4)
  have hn1 : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : (1 + (n : ℝ)) ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hβn_le : β_n ≤ β := by dsimp [β_n]; nlinarith
  have hsq : K1_eff ^ 2 = K1 ^ 2 + 2 * (1 / 4 : ℝ) * β * K4_lam :=
    sq_effectiveBiasK1 hK4_lam hβ.le (by norm_num)
  have hbias_le :
      β_n / (1 / 4 : ℝ) * K1 ^ 2 * lam_n ^ 2 + 2 * K4_lam * β_n ^ 2 * lam_n ^ 2 ≤
        β_n * K1_eff ^ 2 * lam_n ^ 2 / (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hβn_le
      (by dsimp [β_n]; positivity : 0 ≤ 2 * K4_lam * β_n * lam_n ^ 2)
    rw [hsq]; linarith
  have hres_le :
      trackingResidualR (1 / 4) K1 K3 K4 K4_lam α_n β_n lam_n L A_bar K5 +
          C_D * E_tau_sq * α_n ^ 2 ≤
        2 * K3 * β_n ^ 2 / lam_n ^ 2 + β_n * K1_eff ^ 2 * lam_n ^ 2 / (1 / 4 : ℝ) +
          2 * α_n ^ 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 + 2 * K4 * β_n ^ 2 +
          4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α_n ^ 2 / β_n + C_D * E_tau_sq * α_n ^ 2 := by
    rw [trackingResidualR_apply]
    have h5 : (2 * A_bar * L * K5 * α_n) ^ 2 / β_n =
        4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * α_n ^ 2 / β_n := by ring
    linarith
  exact hres_le.trans_eq
    (trackingDriver_eq_sum_five K1_eff K3 K4 K5 L A_bar (1 / 4) C_D E_tau_sq α β lam a b p n)

/-- Threshold index $N_0$ beyond which $\beta (1 + n)^{-b} < \frac{1}{2(4 K_2 + 1)}$ and
$\beta (1 + n)^{-b} \le 1$. -/
theorem exists_threshold_beta_contraction {K2 β b : ℝ} (hK2 : 0 ≤ K2) (hb0 : 0 < b) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      β * (1 + (n : ℝ)) ^ (-b) < 1 / (2 * (4 * K2 + 1)) ∧ β * (1 + (n : ℝ)) ^ (-b) ≤ 1 := by
  have hden : 0 < 2 * (4 * K2 + 1) := by positivity
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-b)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hb0).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ β * (1 + (n : ℝ)) ^ (-b)) atTop (nhds 0) := by
    simpa only [mul_zero] using hlim0.const_mul β
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds
      (lt_min (div_pos one_pos hden) one_pos))) with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun n hn ↦ ⟨lt_of_lt_of_le (hN₀ n hn) (min_le_left _ _),
    (lt_of_lt_of_le (hN₀ n hn) (min_le_right _ _)).le⟩⟩

private theorem iterate_contraction_from_N0 {u β_seq D_sum : ℕ → ℝ} {N₀ : ℕ}
    (hβ : ∀ n ≥ N₀, β_seq n ≤ 1)
    (hrec : ∀ n ≥ N₀, u (n + 1) ≤ (1 - β_seq n) * u n + D_sum n)
    {n : ℕ} (hn : N₀ ≤ n) :
    u (n + 1) ≤
      (∏ k ∈ Finset.Ico N₀ (n + 1), (1 - β_seq k)) * u N₀ +
        ∑ i ∈ Finset.Ico N₀ (n + 1),
          (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β_seq k)) * D_sum i := by
  induction n, hn using Nat.le_induction with
  | base => simpa [Nat.Ico_succ_singleton] using hrec N₀ le_rfl
  | succ m hm ih =>
    have h1 : 0 ≤ 1 - β_seq (m + 1) := sub_nonneg.mpr (hβ (m + 1) (Nat.le_succ_of_le hm))
    have hm1 : N₀ ≤ m + 1 := Nat.le_succ_of_le hm
    have hprod_step :
        (1 - β_seq (m + 1)) * (∏ k ∈ Finset.Ico N₀ (m + 1), (1 - β_seq k)) =
          ∏ k ∈ Finset.Ico N₀ (m + 1 + 1), (1 - β_seq k) := by
      rw [Finset.prod_Ico_succ_top hm1, mul_comm]
    have hsum_step :
        (1 - β_seq (m + 1)) *
            (∑ i ∈ Finset.Ico N₀ (m + 1),
              (∏ k ∈ Finset.Ico (i + 1) (m + 1), (1 - β_seq k)) * D_sum i) + D_sum (m + 1) =
          ∑ i ∈ Finset.Ico N₀ (m + 1 + 1),
            (∏ k ∈ Finset.Ico (i + 1) (m + 1 + 1), (1 - β_seq k)) * D_sum i := by
      rw [Finset.sum_Ico_succ_top hm1, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hi).2]; ring
    calc u (m + 1 + 1)
        ≤ (1 - β_seq (m + 1)) * u (m + 1) + D_sum (m + 1) := hrec (m + 1) hm1
      _ ≤ (1 - β_seq (m + 1)) *
            ((∏ k ∈ Finset.Ico N₀ (m + 1), (1 - β_seq k)) * u N₀ +
              ∑ i ∈ Finset.Ico N₀ (m + 1),
                (∏ k ∈ Finset.Ico (i + 1) (m + 1), (1 - β_seq k)) * D_sum i) +
            D_sum (m + 1) := by gcongr
      _ = (∏ k ∈ Finset.Ico N₀ (m + 1 + 1), (1 - β_seq k)) * u N₀ +
            ∑ i ∈ Finset.Ico N₀ (m + 1 + 1),
              (∏ k ∈ Finset.Ico (i + 1) (m + 1 + 1), (1 - β_seq k)) * D_sum i := by
          linear_combination u N₀ * hprod_step + hsum_step

private theorem tendsto_rpow_mul_prod_Ico_one_sub_zero {C_b b : ℝ}
    (hCb : 0 < C_b) (hb0 : 0 < b) (hb1 : b < 1) {N₀ : ℕ}
    (hN₀ : ∀ k ≥ N₀, C_b * (1 + (k : ℝ)) ^ (-b) ≤ 1) (r : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) + 1) ^ r *
          ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - C_b * (1 + (k : ℝ)) ^ (-b)))
      atTop (nhds 0) := by
  have hdecay0 : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b)))
      atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / (1 - b)) (C_b / 2) (by linarith)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - b)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine (h1.comp h2).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1), mul_div_cancel₀ r (by linarith)]
  have hdecay : Tendsto
      (fun n : ℕ ↦ Real.exp (C_b * (N₀ : ℝ)) *
        (((n : ℝ) + 1) ^ r * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b))))
      atTop (nhds 0) := by
    simpa only [mul_zero] using hdecay0.const_mul (Real.exp (C_b * (N₀ : ℝ)))
  refine squeeze_zero_norm' ?_ hdecay
  rw [eventually_atTop]
  refine ⟨2 * N₀ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - C_b * (1 + (k : ℝ)) ^ (-b)) :=
    Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (hN₀ k (Finset.mem_Ico.mp hk).1)
  have hfac : ∀ k ∈ Finset.Ico N₀ (n + 1),
      1 - C_b * (1 + (k : ℝ)) ^ (-b) ≤ Real.exp (-(C_b * (1 + (n : ℝ)) ^ (-b))) := fun k hk ↦ by
    have hk_lt : k < n + 1 := (Finset.mem_Ico.mp hk).2
    have hkn : 1 + (k : ℝ) ≤ 1 + (n : ℝ) := by exact_mod_cast (by omega : 1 + k ≤ 1 + n)
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hkn (by linarith : -b ≤ 0)
    have hβ := mul_le_mul_of_nonneg_left hpow hCb.le
    linarith [Real.add_one_le_exp (-(C_b * (1 + (n : ℝ)) ^ (-b)))]
  have htail :
      ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - C_b * (1 + (k : ℝ)) ^ (-b)) ≤
        Real.exp (C_b * (N₀ : ℝ)) * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b)) := by
    calc ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - C_b * (1 + (k : ℝ)) ^ (-b))
        ≤ ∏ _k ∈ Finset.Ico N₀ (n + 1), Real.exp (-(C_b * (1 + (n : ℝ)) ^ (-b))) :=
          Finset.prod_le_prod₀ (fun k hk ↦ sub_nonneg.mpr (hN₀ k (Finset.mem_Ico.mp hk).1)) hfac
      _ = Real.exp (-(((n + 1 - N₀ : ℕ) : ℝ) * (C_b * (1 + (n : ℝ)) ^ (-b)))) := by
          rw [Finset.prod_const, Nat.card_Ico, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (C_b * (N₀ : ℝ) + -(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b)) := by
          refine Real.exp_le_exp.mpr ?_
          have hhalf : ((n : ℝ) + 1) / 2 ≤ ((n + 1 - N₀ : ℕ) : ℝ) := by
            have : (n : ℝ) + 1 ≤ 2 * ((n + 1 - N₀ : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n + 1 ≤ 2 * (n + 1 - N₀))
            linarith
          have hmul := mul_le_mul_of_nonneg_right hhalf
            (by positivity : 0 ≤ C_b * (1 + (n : ℝ)) ^ (-b))
          have hrpow : (((n : ℝ) + 1) / 2) * (C_b * (1 + (n : ℝ)) ^ (-b)) =
              (C_b / 2) * ((n : ℝ) + 1) ^ (1 - b) := by
            rw [add_comm (1 : ℝ) (n : ℝ), Real.rpow_sub hn_pos, Real.rpow_one,
              Real.rpow_neg hn_pos.le b]
            have hne : ((n : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos hn_pos b).ne'
            field_simp [hne]
          have hN0_nn : 0 ≤ C_b * (N₀ : ℝ) := by positivity
          linarith
      _ = Real.exp (C_b * (N₀ : ℝ)) * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b)) :=
          Real.exp_add _ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le r) hprod_nn)]
  calc ((n : ℝ) + 1) ^ r * ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - C_b * (1 + (k : ℝ)) ^ (-b))
      ≤ ((n : ℝ) + 1) ^ r *
          (Real.exp (C_b * (N₀ : ℝ)) * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b))) :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hn_pos.le r)
    _ = Real.exp (C_b * (N₀ : ℝ)) *
          (((n : ℝ) + 1) ^ r * Real.exp (-(C_b / 2) * ((n : ℝ) + 1) ^ (1 - b))) := by ring

private theorem eventual_contraction_five_term_bound
    {u : ℕ → ℝ} {E0 β b : ℝ} {C q : Fin 5 → ℝ}
    (hE0 : 0 ≤ E0) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hC : ∀ j : Fin 5, 0 ≤ C j) (hq : ∀ j : Fin 5, 0 < C j → 0 < q j)
    {N₀ : ℕ} (hβ_le : ∀ n ≥ N₀, β * (1 + (n : ℝ)) ^ (-b) ≤ 1)
    (hrec : ∀ n ≥ N₀,
      u (n + 1) ≤
        (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
          ∑ j : Fin 5, C j * (1 + (n : ℝ)) ^ (-q j)) :
    ∃ rem : ℕ → ℝ,
      (∀ n, 0 ≤ rem n) ∧
      (∀ n,
        u (n + 1) ≤
          (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 +
            ∑ j : Fin 5,
              (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
                (β * ((n : ℝ) + 2) ^ (q j)) +
            rem n) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * rem n) atTop (nhds 0)) := by
  let β_seq : ℕ → ℝ := fun k ↦ β * (1 + (k : ℝ)) ^ (-b)
  let q_eff : Fin 5 → ℝ := fun j ↦ if 0 < C j then q j else 1
  have hq_eff : ∀ j : Fin 5, 0 < q_eff j := fun j ↦ by
    dsimp only [q_eff]; split_ifs with hj
    · exact hq j hj
    · exact one_pos
  have hlead_eq : ∀ (n : ℕ) (j : Fin 5),
      (3 * C j * (2 : ℝ) ^ (q_eff j) * ((n : ℝ) + 1) ^ b) / (β * ((n : ℝ) + 2) ^ (q_eff j)) =
        (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) / (β * ((n : ℝ) + 2) ^ (q j)) := by
    intro n j; dsimp only [q_eff]; split_ifs with hj
    · rfl
    · simp [le_antisymm (not_lt.mp hj) (hC j)]
  have hsum_eq : ∀ k : ℕ,
      (∑ j : Fin 5, C j * (1 + (k : ℝ)) ^ (-q j)) =
        ∑ j : Fin 5, C j * (1 + (k : ℝ)) ^ (-q_eff j) := fun k ↦
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [q_eff]; split_ifs with hj
      · rfl
      · simp [le_antisymm (not_lt.mp hj) (hC j)]
  let D_sum : ℕ → ℝ := fun k ↦ ∑ j : Fin 5, C j * (1 + (k : ℝ)) ^ (-q_eff j)
  have hD_nn : ∀ k, 0 ≤ D_sum k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j) (by positivity)
  choose rem_j hrem_j_nn hrem_j_bd hrem_j_lim using
    fun j ↦ proposition_Sn_bound hβ (hC j) hb0 hb1 (hq_eff j)
  let lead : ℕ → ℝ := fun n ↦
    ∑ j : Fin 5,
      (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) / (β * ((n : ℝ) + 2) ^ (q j))
  let M_hom : ℝ :=
    |∏ k ∈ Finset.range N₀, (1 - β_seq k)| * E0 + |u N₀| +
      ∑ i ∈ Finset.range N₀, |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i
  have hM_hom_nn : 0 ≤ M_hom := by
    have h3 : 0 ≤ ∑ i ∈ Finset.range N₀,
        |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hD_nn i)
    linarith [mul_nonneg (abs_nonneg (∏ k ∈ Finset.range N₀, (1 - β_seq k))) hE0, abs_nonneg (u N₀)]
  let P_N0 : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.Ico N₀ (n + 1), (1 - β_seq k)
  have hP_N0_nn : ∀ n, 0 ≤ P_N0 n := fun n ↦
    Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (hβ_le k (Finset.mem_Ico.mp hk).1)
  let tail : ℕ → ℝ := fun n ↦ M_hom * P_N0 n + ∑ j : Fin 5, rem_j j n
  have htail_nn : ∀ n, 0 ≤ tail n := fun n ↦
    add_nonneg (mul_nonneg hM_hom_nn (hP_N0_nn n)) (Finset.sum_nonneg fun j _ ↦ hrem_j_nn j n)
  let fin_corr : ℕ → ℝ := fun n ↦
    if n < N₀ then max 0 (u (n + 1) - (∏ k ∈ Finset.range (n + 1), (1 - β_seq k)) * E0 - lead n)
    else 0
  have hfin_nn : ∀ n, 0 ≤ fin_corr n := fun n ↦ by
    dsimp only [fin_corr]; split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  refine ⟨fun n ↦ tail n + fin_corr n, fun n ↦ add_nonneg (htail_nn n) (hfin_nn n),
      fun n ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hn : n < N₀
    · have hfc : u (n + 1) - (∏ k ∈ Finset.range (n + 1), (1 - β_seq k)) * E0 - lead n ≤
          fin_corr n := by
        dsimp only [fin_corr]; split_ifs; exact le_max_right 0 _
      have ht := htail_nn n
      dsimp only [β_seq, lead] at hfc ht ⊢; linarith
    · have hnN₀ : N₀ ≤ n := not_lt.mp hn
      have hiter : u (n + 1) ≤ P_N0 n * u N₀ +
          ∑ i ∈ Finset.Ico N₀ (n + 1),
            (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β_seq k)) * D_sum i := by
        simpa only [P_N0, β_seq] using iterate_contraction_from_N0 (D_sum := D_sum) hβ_le
          (fun m hm ↦ by simpa only [D_sum, ← hsum_eq m] using hrec m hm) hnN₀
      have hsplit_range :
          ∏ k ∈ Finset.range (n + 1), (1 - β_seq k) =
            (∏ k ∈ Finset.range N₀, (1 - β_seq k)) * P_N0 n := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N₀ (n + 1)),
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N₀) (Nat.le_succ_of_le hnN₀)]
      have hhom1 : -((∏ k ∈ Finset.range (n + 1), (1 - β_seq k)) * E0) ≤
          (|∏ k ∈ Finset.range N₀, (1 - β_seq k)| * E0) * P_N0 n := by
        rw [hsplit_range]
        calc -((∏ k ∈ Finset.range N₀, (1 - β_seq k)) * P_N0 n * E0)
            = (-(∏ k ∈ Finset.range N₀, (1 - β_seq k))) * E0 * P_N0 n := by ring
          _ ≤ |∏ k ∈ Finset.range N₀, (1 - β_seq k)| * E0 * P_N0 n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (neg_le_abs _) hE0) (hP_N0_nn n)
      have hIco_sum_le :
          ∑ i ∈ Finset.Ico N₀ (n + 1),
              (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β_seq k)) * D_sum i ≤
            contractionConvSum β_seq D_sum n +
              (∑ i ∈ Finset.range N₀,
                |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i) * P_N0 n := by
        have hsplit : Finset.range (n + 1) = Finset.range N₀ ∪ Finset.Ico N₀ (n + 1) := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N₀) (Nat.le_succ_of_le hnN₀)]
        have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ (n + 1)) := by
          rw [← Nat.Ico_zero_eq_range]; exact Finset.Ico_disjoint_Ico_consecutive 0 N₀ (n + 1)
        rw [contractionConvSum_def, hsplit, Finset.sum_union hdisj, Finset.sum_mul]
        have hneg_pre :
            -(∑ i ∈ Finset.range N₀,
                (∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β_seq k)) * D_sum i) ≤
              ∑ i ∈ Finset.range N₀,
                |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i * P_N0 n := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN₀ : i + 1 ≤ N₀ := Finset.mem_range.mp hi
          have hsp : ∏ k ∈ Finset.Ico (i + 1) (n + 1), (1 - β_seq k) =
              (∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)) * P_N0 n := by
            rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive (i + 1) N₀ (n + 1)),
              Finset.Ico_union_Ico_eq_Ico hiN₀ (Nat.le_succ_of_le hnN₀)]
          rw [hsp]
          calc -((∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)) * P_N0 n * D_sum i)
              = (-(∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k))) * D_sum i * P_N0 n := by ring
            _ ≤ |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i * P_N0 n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (neg_le_abs _) (hD_nn i)) (hP_N0_nn n)
        linarith
      have hconv_eq : contractionConvSum β_seq D_sum n =
          ∑ j : Fin 5,
            contractionConvSum (fun k ↦ β * ((k : ℝ) + 1) ^ (-b))
              (fun i ↦ C j * (1 + (i : ℝ)) ^ (-q_eff j)) n := by
        dsimp only [D_sum]; rw [contractionConvSum_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; ext k; dsimp only [β_seq]; rw [add_comm (1 : ℝ) (k : ℝ)]
      have hconv_le : contractionConvSum β_seq D_sum n ≤ lead n + ∑ j : Fin 5, rem_j j n := by
        rw [hconv_eq]
        calc ∑ j : Fin 5,
              contractionConvSum (fun k ↦ β * ((k : ℝ) + 1) ^ (-b))
                (fun i ↦ C j * (1 + (i : ℝ)) ^ (-q_eff j)) n
            ≤ ∑ j : Fin 5, (snLeadingBound β b (C j) (q_eff j) n + rem_j j n) :=
              Finset.sum_le_sum fun j _ ↦ hrem_j_bd j n
          _ = (∑ j : Fin 5, snLeadingBound β b (C j) (q_eff j) n) + ∑ j : Fin 5, rem_j j n :=
              Finset.sum_add_distrib
          _ = lead n + ∑ j : Fin 5, rem_j j n := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [snLeadingBound_def, hlead_eq n j]
      have hfc0 : fin_corr n = 0 := by dsimp only [fin_corr]; split_ifs; rfl
      have hhom2 : P_N0 n * u N₀ ≤ |u N₀| * P_N0 n := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (hP_N0_nn n)
      have htail_eq : M_hom * P_N0 n =
          (|∏ k ∈ Finset.range N₀, (1 - β_seq k)| * E0) * P_N0 n + |u N₀| * P_N0 n +
            (∑ i ∈ Finset.range N₀,
              |∏ k ∈ Finset.Ico (i + 1) N₀, (1 - β_seq k)| * D_sum i) * P_N0 n := by
        dsimp only [M_hom]; ring
      have hcomb : u (n + 1) ≤ (∏ k ∈ Finset.range (n + 1), (1 - β_seq k)) * E0 +
          lead n + tail n := by
        change u (n + 1) ≤ (∏ k ∈ Finset.range (n + 1), (1 - β_seq k)) * E0 +
          lead n + (M_hom * P_N0 n + ∑ j : Fin 5, rem_j j n)
        linarith
      dsimp only [lead, β_seq] at hcomb
      linarith
  · have hP_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * P_N0 n) atTop (nhds 0) :=
      tendsto_rpow_mul_prod_Ico_one_sub_zero hβ hb0 hb1 hβ_le r
    have hrem_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * ∑ j : Fin 5, rem_j j n)
        atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * ∑ j : Fin 5, rem_j j n) =
          fun n : ℕ ↦ ∑ j : Fin 5, ((n : ℝ) + 1) ^ r * rem_j j n := by
        ext n; rw [Finset.mul_sum]
      rw [heq]
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin 5)) fun j _ ↦ hrem_j_lim j r hr
      simpa [Finset.sum_const_zero] using h
    have htail_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * tail n) atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * tail n) =
          fun n : ℕ ↦ M_hom * (((n : ℝ) + 1) ^ r * P_N0 n) +
            ((n : ℝ) + 1) ^ r * ∑ j : Fin 5, rem_j j n := by
        ext n; dsimp only [tail]; ring
      rw [heq]
      simpa only [mul_zero, add_zero] using (hP_lim.const_mul M_hom).add hrem_lim
    refine htail_lim.congr' (EventuallyEq.symm (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩))
    have hfc0 : fin_corr n = 0 := by
      dsimp only [fin_corr]; split_ifs with hlt
      · exact False.elim (not_lt_of_ge hn hlt)
      · rfl
    dsimp only; rw [hfc0, add_zero]

/-- Predicate identifying active tracking terms $j \in \mathrm{Fin}\,5$ with $C_j > 0$. -/
def isActiveTrackingIndex
    (K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam : ℝ) (j : Fin 5) : Prop :=
  0 < trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4)) K3 K4 K5 L A_bar (1 / 4)
    C_D E_tau_sq α β lam j

/-- Definitional expansion of `isActiveTrackingIndex`. -/
theorem isActiveTrackingIndex_def
    (K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam : ℝ) (j : Fin 5) :
    isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam j =
      (0 < trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4)) K3 K4 K5 L A_bar (1 / 4)
        C_D E_tau_sq α β lam j) := by rfl

@[simp, grind =]
theorem isActiveTrackingIndex_iff
    {K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam : ℝ} {j : Fin 5} :
    isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D E_tau_sq α β lam j ↔
      0 < trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4)) K3 K4 K5 L A_bar (1 / 4)
        C_D E_tau_sq α β lam j := by rfl

/-- **Proposition C.2** (`\label{thm:finite_horizon_alpha_beta_lambda}`, lines 5418–5613):
for every honest worker $w \in \mathcal{A}^c$, polynomial step sizes
$\alpha_n = \alpha (1 + n)^{-a}$, $\beta_n = \beta (1 + n)^{-b}$, $\lambda_n = \lambda (1 + n)^{-p}$
with $\alpha, \beta > 0$, $a > 0$, $b \in (0, 1)$, and rate-admissible staleness
`IsRateAdmissibleStaleness μ τ_w τ a`, there exist a delay constant $C_D > 0$ (independent of
$w$ and $n$) and a remainder sequence $\mathrm{rem}(n) = o((n+1)^{-r})$ ($\forall r > 0$) such
that, whenever all active Table 4 exponents satisfy $q_j > 0$, the mean-square tracking error
$\mathbb{E}\|e_{n+1}^{(w)}\|^2$ satisfies the five-term finite-horizon decomposition for every
$n \ge 0$ and every initial fast step-size scale $\beta > 0$. -/
theorem finite_horizon_tracking_error_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam a b p : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a))
      (fun k : ℕ ↦ β * (1 + (k : ℝ)) ^ (-b))
      (fun k : ℕ ↦ lam * (1 + (k : ℝ)) ^ (-p))
      x y τ_w g_tilde h_tilde B_bias K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ : IsRateAdmissibleStaleness μ τ_w τ a)
    (hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w'))
    {E0 : ℝ}
    (hE0 : (∫ ω, ‖trackingError A gradf (x 0 ω) (y 0 ω) w‖ ^ 2 ∂μ) ≤ E0) :
    ∃ C_D > 0,
      (∀ j : Fin 5,
        isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
          0 < trackingExponent a b p j) →
      ∃ rem : ℕ → ℝ,
        (∀ n, 0 ≤ rem n) ∧
        (∀ n,
          (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
            (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 +
              ∑ j : Fin 5,
                (3 *
                    trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4)) K3 K4 K5 L A_bar (1 / 4)
                      C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j *
                    (2 : ℝ) ^ (trackingExponent a b p j) * ((n : ℝ) + 1) ^ b) /
                  (β * ((n : ℝ) + 2) ^ (trackingExponent a b p j)) +
              rem n) ∧
        (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r * rem n) atTop (nhds 0)) := by
  have hE0_nn : 0 ≤ E0 := (integral_nonneg fun _ ↦ sq_nonneg _).trans hE0
  rcases exists_delay_expectation_le_alpha_sq (α := α) (K2 := K2) (L := L) (A_bar := A_bar)
      (K5 := K5) hτ ha hb0.le hβ.le hp.K2_nonneg hp.τ_le hτ_meas with
    ⟨C_D, hC_D_pos, hD_bound⟩
  refine ⟨C_D, hC_D_pos, fun hq_active ↦ ?_⟩
  let E_tau_sq : ℝ := ∫ ω, (τ ω : ℝ) ^ 2 ∂μ
  let C_vec : Fin 5 → ℝ := trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4))
    K3 K4 K5 L A_bar (1 / 4) C_D E_tau_sq α β lam
  have hE_tau_nn : 0 ≤ E_tau_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : ∀ j : Fin 5, 0 ≤ C_vec j := fun j ↦
    trackingConstant_nonneg hp.K3_nonneg hp.K4_nonneg (by norm_num) hC_D_pos.le hE_tau_nn hβ j
  rcases exists_threshold_beta_contraction (K2 := K2) (β := β) (b := b) hp.K2_nonneg hb0 with
    ⟨N₀, hN₀⟩
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ
  have hrec : ∀ n ≥ N₀,
      u (n + 1) ≤ (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
        ∑ j : Fin 5, C_vec j * (1 + (n : ℝ)) ^ (-trackingExponent a b p j) := fun n hn ↦ by
    have hα_nn : ∀ k : ℕ, 0 ≤ α * (1 + (k : ℝ)) ^ (-a) := fun k ↦
      mul_nonneg hα (Real.rpow_nonneg (by positivity) _)
    have hβ_pos : 0 < β * (1 + (n : ℝ)) ^ (-b) :=
      mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)
    have hstep := integral_norm_sq_trackingError_contraction_le hf hA hp hx₀ hw hy₀
      hα_nn hβ_pos (hN₀ n hn).1
    have hD_n := hD_bound w n
    have hsum_n := trackingResidualR_plus_delay_le_sum_five
      (K1 := K1) (K3 := K3) (K4 := K4) (K4_lam := K4_lam) (K5 := K5) (L := L) (A_bar := A_bar)
      (C_D := C_D) (E_tau_sq := E_tau_sq) (α := α) (β := β) (lam := lam)
      (a := a) (b := b) (p := p) hp.K4_lam_nonneg hβ hb0.le n
    dsimp only [u, C_vec, E_tau_sq] at hstep hD_n hsum_n ⊢
    linarith
  exact eventual_contraction_five_term_bound hE0_nn hβ hb0 hb1 hC_nn hq_active
    (fun n hn ↦ (hN₀ n hn).2) hrec

private theorem exists_pos_const_le_rpow {γ : ℝ} {seq : ℕ → ℝ}
    (hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (max γ 1) * seq n) atTop (nhds 0)) :
    ∃ M > 0, ∀ n : ℕ, seq n ≤ M * (1 + (n : ℝ)) ^ (-γ) := by
  let r := max γ (1 : ℝ)
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ r * seq n
  rcases eventually_atTop.mp (hseq.eventually (gt_mem_nhds zero_lt_one)) with ⟨N₁, hN₁⟩
  let M : ℝ := 1 + ∑ k ∈ Finset.range N₁, |g k|
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₁, |g k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M, by linarith, fun n ↦ ?_⟩
  have hgn : g n ≤ M := by
    by_cases hn : n < N₁
    · have h1 := le_abs_self (g n)
      have h2 := Finset.single_le_sum (f := fun k ↦ |g k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hn)
      linarith
    · exact (hN₁ n (not_lt.mp hn)).le.trans (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hseqn : seq n ≤ M * ((n : ℝ) + 1) ^ (-r) := by
    have hmul := mul_le_mul_of_nonneg_right hgn (Real.rpow_pos_of_pos hn_pos (-r)).le
    have hcancel : g n * ((n : ℝ) + 1) ^ (-r) = seq n := by
      dsimp [g]
      rw [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hrpow : ((n : ℝ) + 1) ^ (-r) ≤ (1 + (n : ℝ)) ^ (-γ) := by
    rw [add_comm (1 : ℝ) (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (neg_le_neg (le_max_left γ 1))
  exact hseqn.trans (mul_le_mul_of_nonneg_left hrpow (by linarith))

/-- Polynomial decay rate for any nonnegative sequence eventually satisfying the five-term
contraction recursion beyond a threshold index `N₀`. -/
theorem exists_rate_of_eventual_contraction
    {u : ℕ → ℝ} {E0 β b γ : ℝ} {C q : Fin 5 → ℝ}
    (hu0 : u 0 ≤ E0) (hE0 : 0 ≤ E0) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1) (hγ : 0 < γ)
    (hC : ∀ j : Fin 5, 0 ≤ C j) (hq : ∀ j : Fin 5, 0 < C j → 0 < q j)
    (hγ_le : ∀ j : Fin 5, 0 < C j → γ ≤ q j - b)
    {N₀ : ℕ} (hβ_le : ∀ n ≥ N₀, β * (1 + (n : ℝ)) ^ (-b) ≤ 1)
    (hrec : ∀ n ≥ N₀,
      u (n + 1) ≤
        (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
          ∑ j : Fin 5, C j * (1 + (n : ℝ)) ^ (-q j)) :
    ∃ C_tilde > 0, ∀ n : ℕ,
      u n ≤ C_tilde * (1 + (n : ℝ)) ^ (-γ) ∧
        u (n + 1) ≤ C_tilde * (1 + (n : ℝ)) ^ (-γ) := by
  rcases eventual_contraction_five_term_bound hE0 hβ hb0 hb1 hC hq hβ_le hrec with
    ⟨rem, _hrem_nn, hu_bound, hrem_tendsto⟩
  have hhom_tendsto :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (max γ (1 : ℝ)) *
        ((∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0)) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (max γ (1 : ℝ)) *
        ∏ k ∈ Finset.range (n + 1), (1 - β * ((k : ℝ) + 1) ^ (-b))) * E0) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_rpow_mul_prod_one_sub_zero hβ hb0 hb1 (max γ (1 : ℝ))).mul_const E0
    refine h2.congr fun n ↦ ?_
    have hprod_eq : (∏ k ∈ Finset.range (n + 1), (1 - β * ((k : ℝ) + 1) ^ (-b))) =
        ∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b)) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [add_comm (k : ℝ) (1 : ℝ)]
    rw [hprod_eq, mul_assoc]
  rcases exists_pos_const_le_rpow hhom_tendsto with ⟨M₀, hM₀, hhom_le⟩
  rcases exists_pos_const_le_rpow
      (hrem_tendsto (max γ (1 : ℝ)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) with
    ⟨M_rem, hM_rem, hrem_le⟩
  let C_lead : ℝ := ∑ j : Fin 5, 3 * C j * (2 : ℝ) ^ (q j) / β
  have hC_lead_nn : 0 ≤ C_lead := Finset.sum_nonneg fun j _ ↦ by have := hC j; positivity
  let C₁ : ℝ := M₀ + C_lead + M_rem
  have hu_succ : ∀ n : ℕ, u (n + 1) ≤ C₁ * (1 + (n : ℝ)) ^ (-γ) := fun n ↦ by
    have hsum_lead :
        (∑ j : Fin 5, (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
            (β * ((n : ℝ) + 2) ^ (q j))) ≤ C_lead * (1 + (n : ℝ)) ^ (-γ) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_lt_of_le (hC j) with hCj0 | hCj_pos
      · simp [← hCj0]
      · have h1 := snLeadingBound_le_rpow (b := b) hβ (hC j) (hq j hCj_pos) n
        have hrpow := Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ 1 + (n : ℝ))
          (neg_le_neg (hγ_le j hCj_pos))
        exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
    calc u (n + 1)
        ≤ (∏ k ∈ Finset.range (n + 1), (1 - β * (1 + (k : ℝ)) ^ (-b))) * E0 +
            (∑ j : Fin 5, (3 * C j * (2 : ℝ) ^ (q j) * ((n : ℝ) + 1) ^ b) /
              (β * ((n : ℝ) + 2) ^ (q j))) + rem n := hu_bound n
      _ ≤ M₀ * (1 + (n : ℝ)) ^ (-γ) + C_lead * (1 + (n : ℝ)) ^ (-γ) +
            M_rem * (1 + (n : ℝ)) ^ (-γ) :=
          add_le_add (add_le_add (hhom_le n) hsum_lead) (hrem_le n)
      _ = C₁ * (1 + (n : ℝ)) ^ (-γ) := by dsimp only [C₁]; ring
  let C_tilde : ℝ := max E0 1 + (2 : ℝ) ^ γ * C₁
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ.le
  have hmax_nn : 0 ≤ max E0 1 := le_trans zero_le_one (le_max_right E0 1)
  have hC₁_le : C₁ ≤ C_tilde := by nlinarith
  refine ⟨C_tilde, by linarith, fun n ↦ ⟨?_, (hu_succ n).trans
      (mul_le_mul_of_nonneg_right hC₁_le (by positivity))⟩⟩
  cases n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
    have hu0' : u 0 ≤ max E0 1 := hu0.trans (le_max_left E0 1)
    have h0 : 0 ≤ (2 : ℝ) ^ γ * C₁ := by positivity
    dsimp only [C_tilde] at hu0' ⊢; linarith
  | succ k =>
    have hratio : (1 + (k : ℝ)) ^ (-γ) ≤ (2 : ℝ) ^ γ * (1 + ((k + 1 : ℕ) : ℝ)) ^ (-γ) := by
      have hle : (1 + ((k + 1 : ℕ) : ℝ)) / 2 ≤ 1 + (k : ℝ) := by push_cast; linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith : -γ ≤ 0)).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul,
        ← Real.rpow_neg (by positivity), neg_neg]
    have h1 := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ C₁)
    have h2 := mul_le_mul_of_nonneg_right
      (by dsimp only [C_tilde]; linarith : (2 : ℝ) ^ γ * C₁ ≤ C_tilde)
      (by positivity : 0 ≤ (1 + ((k + 1 : ℕ) : ℝ)) ^ (-γ))
    exact (hu_succ k).trans (h1.trans (le_trans (by ring_nf; rfl) h2))

/-- **Corollary C.1** (`\label{mean square tracking raye}`, lines 5616–5637):
under the hypotheses of Proposition C.2, if $\gamma > 0$ satisfies $\gamma \le q_j - b$ for all
active terms $j \in \mathcal{I}$, then there exists a constant $\widetilde{C}_1 > 0$ such that
$\mathbb{E}\|e_n^{(w)}\|^2 \le \widetilde{C}_1 (1+n)^{-\gamma}$ and
$\mathbb{E}\|e_{n+1}^{(w)}\|^2 \le \widetilde{C}_1 (1+n)^{-\gamma}$ for all $n \ge 0$. -/
theorem exists_mean_square_tracking_error_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam a b p γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hγ : 0 < γ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a))
      (fun k : ℕ ↦ β * (1 + (k : ℝ)) ^ (-b))
      (fun k : ℕ ↦ lam * (1 + (k : ℝ)) ^ (-p))
      x y τ_w g_tilde h_tilde B_bias K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ) {w : Fin N} (hw : w ∈ A_advᶜ)
    (hy₀ : MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ : IsRateAdmissibleStaleness μ τ_w τ a)
    (hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w'))
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ C_tilde > 0, ∀ n : ℕ,
      (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) ≤
          C_tilde * (1 + (n : ℝ)) ^ (-γ) ∧
        (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
          C_tilde * (1 + (n : ℝ)) ^ (-γ) := by
  let u : ℕ → ℝ := fun n ↦ ∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ
  have hE0_nn : 0 ≤ u 0 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases exists_delay_expectation_le_alpha_sq (α := α) (K2 := K2) (L := L) (A_bar := A_bar)
      (K5 := K5) hτ ha hb0.le hβ.le hp.K2_nonneg hp.τ_le hτ_meas with
    ⟨C_D, hC_D_pos, hD_bound⟩
  let E_tau_sq : ℝ := ∫ ω, (τ ω : ℝ) ^ 2 ∂μ
  let C_vec : Fin 5 → ℝ := trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4))
    K3 K4 K5 L A_bar (1 / 4) C_D E_tau_sq α β lam
  let q_vec : Fin 5 → ℝ := trackingExponent a b p
  have hC_nn : ∀ j : Fin 5, 0 ≤ C_vec j := fun j ↦
    trackingConstant_nonneg hp.K3_nonneg hp.K4_nonneg (by norm_num) hC_D_pos.le
      (integral_nonneg fun _ ↦ sq_nonneg _) hβ j
  have hq_active : ∀ j : Fin 5, 0 < C_vec j → 0 < q_vec j := fun j hj ↦ by
    have := hγ_active C_D hC_D_pos j hj; linarith
  rcases exists_threshold_beta_contraction (K2 := K2) (β := β) (b := b) hp.K2_nonneg hb0 with
    ⟨N₀, hN₀⟩
  have hrec : ∀ n ≥ N₀,
      u (n + 1) ≤ (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
        ∑ j : Fin 5, C_vec j * (1 + (n : ℝ)) ^ (-q_vec j) := fun n hn ↦ by
    have hα_nn : ∀ k : ℕ, 0 ≤ α * (1 + (k : ℝ)) ^ (-a) := fun k ↦
      mul_nonneg hα (Real.rpow_nonneg (by positivity) _)
    have hβ_pos : 0 < β * (1 + (n : ℝ)) ^ (-b) :=
      mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)
    have hstep := integral_norm_sq_trackingError_contraction_le hf hA hp hx₀ hw hy₀
      hα_nn hβ_pos (hN₀ n hn).1
    have hD_n := hD_bound w n
    have hsum_n := trackingResidualR_plus_delay_le_sum_five
      (K1 := K1) (K3 := K3) (K4 := K4) (K4_lam := K4_lam) (K5 := K5) (L := L) (A_bar := A_bar)
      (C_D := C_D) (E_tau_sq := E_tau_sq) (α := α) (β := β) (lam := lam)
      (a := a) (b := b) (p := p) hp.K4_lam_nonneg hβ hb0.le n
    dsimp only [u, C_vec, E_tau_sq] at hstep hD_n hsum_n ⊢
    linarith
  exact exists_rate_of_eventual_contraction le_rfl hE0_nn hβ hb0 hb1 hγ hC_nn hq_active
    (fun j hj ↦ hγ_active C_D hC_D_pos j hj) (fun n hn ↦ (hN₀ n hn).2) hrec

/-- Uniform Corollary C.1 over all honest workers $w \in \mathcal{A}^c$: produces a single
constant $\widetilde{C}_1 > 0$ independent of both $n$ and $w \in \mathcal{A}^c$. -/
theorem exists_uniform_mean_square_tracking_error_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam a b p γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hγ : 0 < γ)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun k : ℕ ↦ α * (1 + (k : ℝ)) ^ (-a))
      (fun k : ℕ ↦ β * (1 + (k : ℝ)) ^ (-b))
      (fun k : ℕ ↦ lam * (1 + (k : ℝ)) ^ (-p))
      x y τ_w g_tilde h_tilde B_bias K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ)
    (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ : IsRateAdmissibleStaleness μ τ_w τ a)
    (hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w'))
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ C_tilde > 0, ∀ w ∈ A_advᶜ, ∀ n : ℕ,
      (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) ≤
          C_tilde * (1 + (n : ℝ)) ^ (-γ) ∧
        (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
          C_tilde * (1 + (n : ℝ)) ^ (-γ) := by
  classical
  have hper : ∀ w : Fin N, ∃ C_w > 0, w ∈ A_advᶜ → ∀ n : ℕ,
      (∫ ω, ‖trackingError A gradf (x n ω) (y n ω) w‖ ^ 2 ∂μ) ≤
          C_w * (1 + (n : ℝ)) ^ (-γ) ∧
        (∫ ω, ‖trackingError A gradf (x (n + 1) ω) (y (n + 1) ω) w‖ ^ 2 ∂μ) ≤
          C_w * (1 + (n : ℝ)) ^ (-γ) := fun w ↦ by
    by_cases hw : w ∈ A_advᶜ
    · rcases exists_mean_square_tracking_error_rate hf hA hα hβ ha hb0 hb1 hγ hp hx₀ hw
          (hy₀ w hw) hτ hτ_meas hγ_active with ⟨C_w, hC_w, hbd⟩
      exact ⟨C_w, hC_w, fun _ ↦ hbd⟩
    · exact ⟨1, one_pos, fun hcontra ↦ False.elim (hw hcontra)⟩
  choose C_w hC_w_pos hbd_w using hper
  let C_tilde : ℝ := 1 + ∑ w : Fin N, C_w w
  have hsum_nn : 0 ≤ ∑ w : Fin N, C_w w := Finset.sum_nonneg fun w _ ↦ (hC_w_pos w).le
  refine ⟨C_tilde, by linarith, fun w hw n ↦ ?_⟩
  have hle : C_w w ≤ C_tilde := by
    have := Finset.single_le_sum (f := C_w) (fun u _ ↦ (hC_w_pos u).le) (Finset.mem_univ w)
    dsimp only [C_tilde]; linarith
  rcases hbd_w w hw n with ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

/-- **Remark C.1** (lines 5639–5641): when $\alpha = \beta = \frac{1}{m N}$ ($m, N \ge 1$) and
the drift-process constants scale as $K_1 \le c_1 \sqrt{m}$, $K_2 \le c_2 m N$,
$K_3 \le c_3 m^2 N$, $K_4 \le c_4 m N$, $K_{4,\lambda} \le c_{4,\lambda} m^2 N$,
$K_5 \le c_5 m N$, every leading tracking constant ratio $C_j / \beta$ ($j \in \mathrm{Fin}\,5$)
and their sum scale at most as $C_{\mathrm{rem}} m^2 N^2$ with a constant $C_{\mathrm{rem}} > 0$
independent of $m$ and $N$. -/
theorem sum_leading_trackingConstant_div_beta_le_m_sq_N_sq
    {L A_bar lam c_1 c_2 c_3 c_4 c_4l c_5 C_S E_tau_sq : ℝ} (hlam : 0 < lam)
    (hc2 : 0 ≤ c_2) (hc3 : 0 ≤ c_3) (hc4 : 0 ≤ c_4)
    (hc4l : 0 ≤ c_4l) (hCS : 0 ≤ C_S) (hEtau : 0 ≤ E_tau_sq) :
    ∃ C_rem > 0, ∀ (m N : ℕ), 1 ≤ m → 1 ≤ N →
      ∀ (K1 K2 K3 K4 K4_lam K5 : ℝ),
        0 ≤ K1 → K1 ≤ c_1 * Real.sqrt m →
        0 ≤ K2 → K2 ≤ c_2 * (m : ℝ) * (N : ℝ) →
        0 ≤ K3 → K3 ≤ c_3 * (m : ℝ) ^ 2 * (N : ℝ) →
        0 ≤ K4 → K4 ≤ c_4 * (m : ℝ) * (N : ℝ) →
        0 ≤ K4_lam → K4_lam ≤ c_4l * (m : ℝ) ^ 2 * (N : ℝ) →
        0 ≤ K5 → K5 ≤ c_5 * (m : ℝ) * (N : ℝ) →
        let α := 1 / ((m : ℝ) * (N : ℝ))
        let β := 1 / ((m : ℝ) * (N : ℝ))
        let C_D := delayPrefactorBound K2 L A_bar K5 β * C_S
        let K1_eff := effectiveBiasK1 K1 K4_lam β (1 / 4)
        (∑ j : Fin 5,
          trackingConstant K1_eff K3 K4 K5 L A_bar (1 / 4) C_D E_tau_sq α β lam j / β) ≤
          C_rem * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
  let B0 := 2 * c_3 / lam ^ 2
  let B1 := 4 * (c_1 ^ 2 + (1 / 2) * c_4l) * lam ^ 2
  let B2 := 2 * L ^ 2 * A_bar ^ 2 * c_5 ^ 2 +
    (4 * c_2 + 1) * L ^ 2 * A_bar ^ 2 * c_5 ^ 2 * C_S * E_tau_sq
  let B3 := 2 * c_4
  let B4 := 4 * A_bar ^ 2 * L ^ 2 * c_5 ^ 2
  let C_rem : ℝ := B0 + B1 + B2 + B3 + B4 + 1
  refine ⟨C_rem, by dsimp [C_rem, B0, B1, B2, B3, B4]; positivity,
    fun m N hm hN K1 K2 K3 K4 K4_lam K5 hK1_nn hK1 _hK2_nn hK2
      _hK3_nn hK3 _hK4_nn hK4 hK4l_nn hK4l hK5_nn hK5 ↦ ?_⟩
  dsimp only
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmN_pos : (0 : ℝ) < (m : ℝ) * (N : ℝ) := mul_pos hm_pos hN_pos
  have hmN1 : (1 : ℝ) ≤ (m : ℝ) * (N : ℝ) := by nlinarith
  have hmN_ne : ((m : ℝ) * (N : ℝ)) ≠ 0 := hmN_pos.ne'
  let M2N2 := (m : ℝ) ^ 2 * (N : ℝ) ^ 2
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hN_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hm_le : (m : ℝ) ≤ M2N2 := by dsimp [M2N2]; nlinarith
  have h1_le : (1 : ℝ) ≤ M2N2 := by dsimp [M2N2]; nlinarith
  have hmN_le : (m : ℝ) * (N : ℝ) ≤ M2N2 := by dsimp [M2N2]; nlinarith
  have hK5_sq : K5 ^ 2 ≤ c_5 ^ 2 * M2N2 :=
    (pow_le_pow_left₀ hK5_nn hK5 2).trans_eq (by dsimp [M2N2]; ring)
  have hCD_le : delayPrefactorBound K2 L A_bar K5 (1 / ((m : ℝ) * (N : ℝ))) * C_S ≤
      (4 * c_2 + 1) * L ^ 2 * A_bar ^ 2 * c_5 ^ 2 * C_S * M2N2 := by
    rw [delayPrefactorBound_apply]
    have hK2β : K2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 ≤ c_2 := by
      have h1 := mul_le_mul_of_nonneg_right hK2
        (by positivity : 0 ≤ (1 / ((m : ℝ) * (N : ℝ))) ^ 2)
      have h2 : (c_2 * (m : ℝ) * (N : ℝ)) * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 =
          c_2 / ((m : ℝ) * (N : ℝ)) := by field_simp [hmN_ne]
      have h3 : c_2 / ((m : ℝ) * (N : ℝ)) ≤ c_2 := by rw [div_le_iff₀ hmN_pos]; nlinarith
      linarith
    have hmul1 : (4 * K2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 + 1) * K5 ^ 2 ≤
        (4 * c_2 + 1) * (c_5 ^ 2 * M2N2) :=
      mul_le_mul (by linarith) hK5_sq (sq_nonneg K5) (by positivity)
    calc (4 * K2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 + 1) * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * C_S
        = (L ^ 2 * A_bar ^ 2 * C_S) *
            ((4 * K2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 + 1) * K5 ^ 2) := by ring
      _ ≤ (L ^ 2 * A_bar ^ 2 * C_S) * ((4 * c_2 + 1) * (c_5 ^ 2 * M2N2)) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ = (4 * c_2 + 1) * L ^ 2 * A_bar ^ 2 * c_5 ^ 2 * C_S * M2N2 := by ring
  have hK1eff_sq : effectiveBiasK1 K1 K4_lam (1 / ((m : ℝ) * (N : ℝ))) (1 / 4) ^ 2 ≤
      (c_1 ^ 2 + (1 / 2) * c_4l) * (m : ℝ) := by
    rw [sq_effectiveBiasK1 hK4l_nn (by positivity) (by norm_num)]
    have h1 : K1 ^ 2 ≤ c_1 ^ 2 * (m : ℝ) := by
      have := pow_le_pow_left₀ hK1_nn hK1 2
      rwa [mul_pow, Real.sq_sqrt hm_pos.le] at this
    have h2 : 2 * (1 / 4 : ℝ) * (1 / ((m : ℝ) * (N : ℝ))) * K4_lam ≤ (1 / 2) * c_4l * (m : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hK4l
        (by positivity : 0 ≤ 2 * (1 / 4 : ℝ) * (1 / ((m : ℝ) * (N : ℝ))))
      have hb : 2 * (1 / 4 : ℝ) * (1 / ((m : ℝ) * (N : ℝ))) * (c_4l * (m : ℝ) ^ 2 * (N : ℝ)) =
          (1 / 2) * c_4l * (m : ℝ) := by field_simp [hmN_ne]; ring
      linarith
    linarith
  rw [Fin.sum_univ_five]
  simp only [trackingConstant_zero, trackingConstant_one, trackingConstant_two,
    trackingConstant_three, trackingConstant_four]
  have ht0 :
      (2 * K3 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 / lam ^ 2) / (1 / ((m : ℝ) * (N : ℝ))) ≤
        B0 * M2N2 := by
    calc (2 * K3 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 / lam ^ 2) / (1 / ((m : ℝ) * (N : ℝ)))
        = 2 * K3 / (lam ^ 2 * ((m : ℝ) * (N : ℝ))) := by field_simp [hmN_ne, hlam.ne']
      _ ≤ 2 * (c_3 * (m : ℝ) ^ 2 * (N : ℝ)) / (lam ^ 2 * ((m : ℝ) * (N : ℝ))) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = B0 * (m : ℝ) := by dsimp [B0]; field_simp [hmN_ne, hlam.ne']
      _ ≤ B0 * M2N2 := mul_le_mul_of_nonneg_left hm_le (by dsimp [B0]; positivity)
  have ht1 :
      (1 / ((m : ℝ) * (N : ℝ)) *
          effectiveBiasK1 K1 K4_lam (1 / ((m : ℝ) * (N : ℝ))) (1 / 4) ^ 2 * lam ^ 2 / (1 / 4 : ℝ)) /
          (1 / ((m : ℝ) * (N : ℝ))) ≤ B1 * M2N2 := by
    calc (1 / ((m : ℝ) * (N : ℝ)) *
            effectiveBiasK1 K1 K4_lam (1 / ((m : ℝ) * (N : ℝ))) (1 / 4) ^ 2 * lam ^ 2 /
              (1 / 4 : ℝ)) / (1 / ((m : ℝ) * (N : ℝ)))
        = 4 * effectiveBiasK1 K1 K4_lam (1 / ((m : ℝ) * (N : ℝ))) (1 / 4) ^ 2 * lam ^ 2 := by
          field_simp [hmN_ne]
      _ ≤ 4 * ((c_1 ^ 2 + (1 / 2) * c_4l) * (m : ℝ)) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1eff_sq (by norm_num))
            (sq_nonneg lam)
      _ = B1 * (m : ℝ) := by dsimp [B1]; ring
      _ ≤ B1 * M2N2 := mul_le_mul_of_nonneg_left hm_le (by dsimp [B1]; positivity)
  have ht2 :
      ((2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
          delayPrefactorBound K2 L A_bar K5 (1 / ((m : ℝ) * (N : ℝ))) * C_S * E_tau_sq) *
          (1 / ((m : ℝ) * (N : ℝ))) ^ 2) / (1 / ((m : ℝ) * (N : ℝ))) ≤ B2 * M2N2 := by
    have hnum : 2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
          delayPrefactorBound K2 L A_bar K5 (1 / ((m : ℝ) * (N : ℝ))) * C_S * E_tau_sq ≤
        B2 * M2N2 := by
      have h1 := mul_le_mul_of_nonneg_left hK5_sq (by positivity : 0 ≤ 2 * L ^ 2 * A_bar ^ 2)
      have h2 := mul_le_mul_of_nonneg_right hCD_le hEtau
      dsimp only [B2]; linarith
    have hB2M : 0 ≤ B2 * M2N2 := by dsimp [B2, M2N2]; positivity
    calc ((2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
            delayPrefactorBound K2 L A_bar K5 (1 / ((m : ℝ) * (N : ℝ))) * C_S * E_tau_sq) *
            (1 / ((m : ℝ) * (N : ℝ))) ^ 2) / (1 / ((m : ℝ) * (N : ℝ)))
        = (2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 +
            delayPrefactorBound K2 L A_bar K5 (1 / ((m : ℝ) * (N : ℝ))) * C_S * E_tau_sq) /
            ((m : ℝ) * (N : ℝ)) := by field_simp [hmN_ne]
      _ ≤ B2 * M2N2 / ((m : ℝ) * (N : ℝ)) := div_le_div_of_nonneg_right hnum hmN_pos.le
      _ ≤ B2 * M2N2 := div_le_self hB2M hmN1
  have ht3 :
      (2 * K4 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2) / (1 / ((m : ℝ) * (N : ℝ))) ≤ B3 * M2N2 := by
    calc (2 * K4 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2) / (1 / ((m : ℝ) * (N : ℝ)))
        = 2 * K4 / ((m : ℝ) * (N : ℝ)) := by field_simp [hmN_ne]
      _ ≤ 2 * (c_4 * (m : ℝ) * (N : ℝ)) / ((m : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hmN_pos.le
      _ = B3 := by dsimp [B3]; field_simp [hmN_ne]
      _ ≤ B3 * M2N2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le (by dsimp [B3]; positivity)
  have ht4 :
      (4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 /
          (1 / ((m : ℝ) * (N : ℝ)))) / (1 / ((m : ℝ) * (N : ℝ))) ≤ B4 * M2N2 := by
    calc (4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 * (1 / ((m : ℝ) * (N : ℝ))) ^ 2 /
            (1 / ((m : ℝ) * (N : ℝ)))) / (1 / ((m : ℝ) * (N : ℝ)))
        = 4 * A_bar ^ 2 * L ^ 2 * K5 ^ 2 := by field_simp [hmN_ne]
      _ ≤ 4 * A_bar ^ 2 * L ^ 2 * (c_5 ^ 2 * M2N2) :=
          mul_le_mul_of_nonneg_left hK5_sq (by positivity)
      _ = B4 * M2N2 := by dsimp [B4]; ring
  have h1_nn : 0 ≤ 1 * M2N2 := by dsimp [M2N2]; positivity
  calc _ ≤ B0 * M2N2 + B1 * M2N2 + B2 * M2N2 + B3 * M2N2 + B4 * M2N2 + 1 * M2N2 := by
          linarith
    _ = C_rem * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by dsimp [C_rem, M2N2]; ring

end Papers.arxiv_2605_09337
