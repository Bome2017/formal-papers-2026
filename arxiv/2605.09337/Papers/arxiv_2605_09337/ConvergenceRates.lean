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

public import Papers.arxiv_2605_09337.AlmostSureBoundedness
public import Papers.arxiv_2605_09337.TrackingRates

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.FinCases

/-!
# Ergodic Gradient Convergence Rates for FAR-SIGN

This module formalizes the ergodic gradient convergence-rate analysis of `arXiv:2605.09337v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Expectation, Jensen, and weighted tracking-sum helpers** (`sq_integral_le_integral_sq`,
   `integral_l1Norm_le_sqrt_mul_sqrt_integral_norm_sq`, `stepPartialSum_add_comm`,
   `ergodic_ratio_const_mul`, `exists_uniform_weighted_tracking_error_sum_bound`): Jensen's
   inequality in $L^2(\mu)$ on a probability space, expected $\ell^1$-to-mean-square tracking error
   comparison, positive scalar cancellation in ergodic step-size ratios, and a deterministic/delay
   splitting with Cauchy–Schwarz proving the weighted $\ell^1$ tracking-sum bound under
   $L^2$-dominated staleness (`IsL2DominatedStaleness`, Assumption 5) alone.
2. **Proposition C.3** (`ergodic_gradient_norm_bound`): telescopes the slow-timescale expected
   descent inequality from `AlmostSureBoundedness` over $k = 1, \dots, n$ and bounds the weighted
   tracking-error sum uniformly via `exists_uniform_weighted_tracking_error_sum_bound`.
3. **Corollary C.2** (`ergodic_gradient_norm_rate_constants`): supplies the explicit positive
   summation constants $K_{M1}, K_{M2} > 0$ for the three-term ergodic bound together with the
   unified bottleneck rate $\mathcal{O}((n+1)^{-\min\{\gamma/2, a, 1-a\}})$.
4. **Theorem 2.2** (`firstOrder_ergodic_convergence_rate`): establishes the near-optimal
   $\mathcal{O}(m^{3/2} N (n+1)^{-1/4 + \epsilon})$ ergodic gradient rate for first-order
   feedback ($0 < \epsilon < 1/4$) under Assumption 5 (`IsL2DominatedStaleness`).
5. **Theorem 2.3** (`zerothOrder_decoupled_ergodic_convergence_rate`,
   `zerothOrder_coupled_ergodic_convergence_rate`): establishes the
   $\mathcal{O}(m^{3/2} N (n+1)^{-1/6 + \epsilon})$ rate under independent two-point noise
   ($0 < \epsilon < 1/6$) and the $\mathcal{O}(m^{3/2} N (n+1)^{-1/2 + \epsilon_1})$ rate under
   common-seed two-point noise ($0 < \epsilon_2 < \epsilon_1 < 1/2$) under Assumption 5
   (`IsL2DominatedStaleness`).

## Main declarations

* `Papers.arxiv_2605_09337.sq_integral_le_integral_sq`,
  `Papers.arxiv_2605_09337.integral_l1Norm_le_sqrt_mul_sqrt_integral_norm_sq`,
  `Papers.arxiv_2605_09337.stepPartialSum_add_comm`,
  `Papers.arxiv_2605_09337.ergodic_ratio_const_mul`,
  `Papers.arxiv_2605_09337.exists_weighted_tracking_error_sum_bound`,
  `Papers.arxiv_2605_09337.exists_uniform_weighted_tracking_error_sum_bound`.
* `Papers.arxiv_2605_09337.ergodic_gradient_norm_bound`,
  `Papers.arxiv_2605_09337.ergodic_gradient_norm_rate_constants`.
* `Papers.arxiv_2605_09337.firstOrder_ergodic_convergence_rate`,
  `Papers.arxiv_2605_09337.zerothOrder_decoupled_ergodic_convergence_rate`,
  `Papers.arxiv_2605_09337.zerothOrder_coupled_ergodic_convergence_rate`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Proposition C.3: `ergodic_gradient_norm_bound`.
  * Corollary C.2: `ergodic_gradient_norm_rate_constants`.
  * Theorem 2.2: `firstOrder_ergodic_convergence_rate`.
  * Theorem 2.3: `zerothOrder_decoupled_ergodic_convergence_rate`,
    `zerothOrder_coupled_ergodic_convergence_rate`.

## Formalization notes

* Proposition C.3 remarks that $\widetilde{C}_1$ is
  "independent of $n$, $m$, and $N$", whereas $\widetilde{C}_1$ generally depends on $(m, N)$
  (and Remark C.1 explicitly tracks $\widetilde{C}_1 = \mathcal{O}(m^2 N^2)$ when
  $\alpha = \beta = \frac{1}{mN}$). Here $\widetilde{C}_1 > 0$ is obtained uniformly in $n$ and
  honest workers $w \in \mathcal{A}^c$.
* Although the per-step delay inequality  (line 5520) requires
  stronger staleness moments (`counterexample_delay_expectation_order` in
  `ErrataCounterexamples.lean`), splitting the tracking-error recurrence into deterministic and
  delay components and applying Cauchy–Schwarz with Lemma B.7 (`tsum_integral_trackingDelaySum_le`)
  establishes Proposition C.3, Corollary C.2, Theorem 2.2, and Theorem 2.3 directly under the
  paper's exact Assumption 5 (`IsL2DominatedStaleness`, $\mathbb{E}[\tau^2] < \infty$).
-/

public section

namespace Papers.arxiv_2605_09337

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

/-! ### 1. Expectation, Jensen, and Step-Size Ratio Helpers -/

/-- Jensen's inequality in $L^2(\mu)$ on a probability space:
$(\int g \, d\mu)^2 \le \int g^2 \, d\mu$. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, g ω ∂μ
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hg_sq : Integrable (fun ω ↦ g ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.norm.integrable_sq
  have hdiff_sq : Integrable (fun ω ↦ (g ω - c) ^ 2) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hg.sub (memLp_const c)).norm.integrable_sq
  have h0 : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * c * g ω) + c ^ 2 := by
    ext ω; ring
  have h2c : Integrable (fun ω ↦ 2 * c * g ω) μ := hg_int.const_mul (2 * c)
  have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * c * g ω) μ := hg_sq.sub h2c
  have hint_eq : ∫ ω, (g ω - c) ^ 2 ∂μ = (∫ ω, g ω ^ 2 ∂μ) - c ^ 2 := by
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)), integral_sub hg_sq h2c,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 = (∫ ω, g ω ^ 2 ∂μ) - c ^ 2
    ring
  linarith

private theorem integrable_l1Norm_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ}
    {v : Ω → EuclideanSpace ℝ (Fin k)} (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ l1Norm (v ω)) μ := by
  refine ((hv.norm.integrable one_le_two).const_mul (Real.sqrt k)).mono'
    (continuous_l1Norm.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (l1Norm_nonneg _)]
  exact l1Norm_le_sqrt_mul_norm (v ω)

/-- Expected $\ell^1$-norm bound for an $L^2$ random vector in $\mathbb{R}^m$:
$\mathbb{E}\|e\|_1 \le \sqrt{m} \sqrt{\mathbb{E}\|e\|^2}$. -/
theorem integral_l1Norm_le_sqrt_mul_sqrt_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {e : Ω → EuclideanSpace ℝ (Fin m)} (he : MemLp e 2 μ) :
    (∫ ω, l1Norm (e ω) ∂μ) ≤ Real.sqrt m * Real.sqrt (∫ ω, ‖e ω‖ ^ 2 ∂μ) := by
  have h1 : (∫ ω, l1Norm (e ω) ∂μ) ≤ Real.sqrt m * ∫ ω, ‖e ω‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_l1Norm_of_memLp he)
      ((he.norm.integrable one_le_two).const_mul _) fun ω ↦ l1Norm_le_sqrt_mul_norm (e ω)
  have h2 : ∫ ω, ‖e ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖e ω‖ ^ 2 ∂μ) :=
    Real.le_sqrt_of_sq_le (by simpa using sq_integral_le_integral_sq he.norm)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg m))

/-- Commutativity of `(1 + k)` and `(k + 1)` inside `stepPartialSum` for polynomial step-size
schedules. -/
theorem stepPartialSum_add_comm (α a : ℝ) (n : ℕ) :
    stepPartialSum (fun k ↦ α * (1 + (k : ℝ)) ^ (-a)) n =
      stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n := by
  simp only [stepPartialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (1 : ℝ) (k : ℝ)]

/-- Scalar cancellation in the ergodic step-size-weighted average: rescaling the step-size
sequence by `c ≠ 0` leaves the ergodic ratio unchanged. -/
theorem ergodic_ratio_const_mul {c : ℝ} (hc : c ≠ 0) (α_seq g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (c * α_seq k) * g k) / stepPartialSum (fun k ↦ c * α_seq k) n =
      (∑ k ∈ Finset.Icc 1 n, α_seq k * g k) / stepPartialSum α_seq n := by
  rw [stepPartialSum_def, stepPartialSum_def,
    show (∑ k ∈ Finset.Icc 1 n, (c * α_seq k) * g k) =
      c * ∑ k ∈ Finset.Icc 1 n, α_seq k * g k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.mul_sum, mul_div_mul_left _ _ hc]

private theorem sum_Icc_sub_succ_eq (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (g k - g (k + 1)) = g 1 - g (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

private def splitDetTracking (N₀ : ℕ) (E β_seq R_bar : ℕ → ℝ) : ℕ → ℝ
  | 0 => E 0
  | n + 1 =>
    if n < N₀ then E (n + 1)
    else (1 - β_seq n) * splitDetTracking N₀ E β_seq R_bar n + R_bar n

private def splitDelayTracking (N₀ : ℕ) (β_seq D : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n < N₀ then 0
    else (1 - β_seq n) * splitDelayTracking N₀ β_seq D n + D n

private theorem splitDetTracking_nonneg {N₀ : ℕ} {E β_seq R_bar : ℕ → ℝ}
    (hE : ∀ n, 0 ≤ E n) (hβ : ∀ n ≥ N₀, β_seq n ≤ 1) (hR : ∀ n, 0 ≤ R_bar n) (n : ℕ) :
    0 ≤ splitDetTracking N₀ E β_seq R_bar n := by
  induction n with
  | zero => exact hE 0
  | succ n ih =>
    dsimp [splitDetTracking]
    split_ifs with hlt
    · exact hE (n + 1)
    · have h1 : 0 ≤ 1 - β_seq n := sub_nonneg.mpr (hβ n (not_lt.mp hlt))
      exact add_nonneg (mul_nonneg h1 ih) (hR n)

private theorem splitDelayTracking_nonneg {N₀ : ℕ} {β_seq D : ℕ → ℝ}
    (hβ : ∀ n ≥ N₀, β_seq n ≤ 1) (hD : ∀ n, 0 ≤ D n) (n : ℕ) :
    0 ≤ splitDelayTracking N₀ β_seq D n := by
  induction n with
  | zero => simp [splitDelayTracking]
  | succ n ih =>
    dsimp [splitDelayTracking]
    split_ifs with hlt
    · exact le_rfl
    · have h1 : 0 ≤ 1 - β_seq n := sub_nonneg.mpr (hβ n (not_lt.mp hlt))
      exact add_nonneg (mul_nonneg h1 ih) (hD n)

private theorem splitDetTracking_succ_of_le {N₀ : ℕ} {E β_seq R_bar : ℕ → ℝ}
    {n : ℕ} (hn : N₀ ≤ n) :
    splitDetTracking N₀ E β_seq R_bar (n + 1) =
      (1 - β_seq n) * splitDetTracking N₀ E β_seq R_bar n + R_bar n := by
  simp [splitDetTracking, not_lt_of_ge hn]

private theorem splitDelayTracking_succ_of_le {N₀ : ℕ} {β_seq D : ℕ → ℝ}
    {n : ℕ} (hn : N₀ ≤ n) :
    splitDelayTracking N₀ β_seq D (n + 1) =
      (1 - β_seq n) * splitDelayTracking N₀ β_seq D n + D n := by
  simp [splitDelayTracking, not_lt_of_ge hn]

private theorem splitDetTracking_at_N0 (N₀ : ℕ) (E β_seq R_bar : ℕ → ℝ) :
    splitDetTracking N₀ E β_seq R_bar N₀ = E N₀ := by
  cases N₀ with
  | zero => rfl
  | succ m => simp [splitDetTracking]

private theorem splitDelayTracking_at_N0 (N₀ : ℕ) (β_seq D : ℕ → ℝ) :
    splitDelayTracking N₀ β_seq D N₀ = 0 := by
  cases N₀ with
  | zero => rfl
  | succ m => simp [splitDelayTracking]

private theorem le_splitDet_add_splitDelay {N₀ : ℕ} {E β_seq R_bar D : ℕ → ℝ}
    (hβ : ∀ n ≥ N₀, β_seq n ≤ 1)
    (hrec : ∀ n ≥ N₀, E (n + 1) ≤ (1 - β_seq n) * E n + R_bar n + D n)
    {n : ℕ} (hn : N₀ ≤ n) :
    E n ≤ splitDetTracking N₀ E β_seq R_bar n + splitDelayTracking N₀ β_seq D n := by
  induction n, hn using Nat.le_induction with
  | base => rw [splitDetTracking_at_N0, splitDelayTracking_at_N0, add_zero]
  | succ m hm ih =>
    rw [splitDetTracking_succ_of_le hm, splitDelayTracking_succ_of_le hm]
    have h1 : 0 ≤ 1 - β_seq m := sub_nonneg.mpr (hβ m hm)
    have hmul := mul_le_mul_of_nonneg_left ih h1
    linarith [hrec m hm]

private theorem sum_Ico_mul_splitDelayTracking_le {N₀ : ℕ} {β_seq D : ℕ → ℝ}
    (hβ : ∀ n ≥ N₀, β_seq n ≤ 1) (hD : ∀ n, 0 ≤ D n) (n : ℕ) :
    ∑ k ∈ Finset.Ico N₀ (n + 1), β_seq k * splitDelayTracking N₀ β_seq D k ≤
      ∑ k ∈ Finset.Ico N₀ (n + 1), D k := by
  by_cases hn : N₀ ≤ n
  · have htel : ∑ k ∈ Finset.Ico N₀ (n + 1), β_seq k * splitDelayTracking N₀ β_seq D k =
        splitDelayTracking N₀ β_seq D N₀ - splitDelayTracking N₀ β_seq D (n + 1) +
          ∑ k ∈ Finset.Ico N₀ (n + 1), D k := by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton,
          splitDelayTracking_succ_of_le le_rfl]
        ring
      | succ m hm ih =>
        have hm1 : N₀ ≤ m + 1 := Nat.le_succ_of_le hm
        rw [Finset.sum_Ico_succ_top hm1, Finset.sum_Ico_succ_top hm1, ih,
          splitDelayTracking_succ_of_le hm1]
        ring
    have hnn := splitDelayTracking_nonneg hβ hD (n + 1)
    rw [htel, splitDelayTracking_at_N0]
    linarith
  · have hle : n + 1 ≤ N₀ := Nat.lt_of_not_ge hn
    simp [Finset.Ico_eq_empty_of_le hle]

private theorem summable_rpow_neg_of_one_lt {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    Summable (fun k : ℕ ↦ c * (1 + (k : ℝ)) ^ (-q)) := by
  have heq : (fun k : ℕ ↦ c * (1 + (k : ℝ)) ^ (-q)) = ProbabilityTheory.polyStepSize c 1 q := by
    ext k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp [ProbabilityTheory.polyStepSize_apply, div_eq_mul_inv, Real.rpow_neg hk.le,
      add_comm (1 : ℝ) (k : ℝ)]
  rw [heq]
  exact (ProbabilityTheory.summable_polyStepSize_iff hc one_pos).mpr hq

private theorem sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hxy : 0 ≤ 2 * (Real.sqrt x * Real.sqrt y) := by positivity
  calc x + y
      = Real.sqrt x ^ 2 + Real.sqrt y ^ 2 := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    _ ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
        linarith [show (Real.sqrt x + Real.sqrt y) ^ 2 =
          Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) by ring]

/-- Weighted $\ell^2$-norm tracking-error sum bound for an honest worker $w \in \mathcal{A}^c$
under $L^2$-dominated staleness (`IsL2DominatedStaleness`, Assumption 5) alone whenever
$2a - b > 1$. -/
theorem exists_weighted_tracking_error_sum_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam a b p γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hγ : 0 < γ) (h2ab : 1 < 2 * a - b)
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
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w'))
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ C_w > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) *
        Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ)) ≤
        Real.sqrt C_w *
          ∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2) := by
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  let β_seq : ℕ → ℝ := fun k ↦ β * (1 + (k : ℝ)) ^ (-b)
  let E : ℕ → ℝ := fun k ↦ ∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ
  let D : ℕ → ℝ := fun k ↦
    ∫ ω, trackingDelayTermD K2 L A_bar K5 α_seq (β_seq k) k (τ_w k ω w) ∂μ
  let E_tau_sq : ℝ := ∫ ω, (τ ω : ℝ) ^ 2 ∂μ
  let C_det : Fin 5 → ℝ := trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4))
    K3 K4 K5 L A_bar (1 / 4) 0 0 α β lam
  let q_vec : Fin 5 → ℝ := trackingExponent a b p
  let R_bar : ℕ → ℝ := fun k ↦ ∑ j : Fin 5, C_det j * (1 + (k : ℝ)) ^ (-q_vec j)
  have hα_pos : ∀ k, 0 < α_seq k := fun k ↦ mul_pos hα (Real.rpow_pos_of_pos (by positivity) _)
  have hβ_pos : ∀ k, 0 < β_seq k := fun k ↦ mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)
  have hE_nn : ∀ k, 0 ≤ E k := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : ∀ k, 0 ≤ D k := fun k ↦
    integral_nonneg fun ω ↦ trackingDelayTermD_nonneg hp.K2_nonneg L A_bar K5 α_seq (β_seq k) k
      (τ_w k ω w)
  have hE_tau_nn : 0 ≤ E_tau_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hC_nn : ∀ j : Fin 5, 0 ≤ C_det j := fun j ↦
    trackingConstant_nonneg hp.K3_nonneg hp.K4_nonneg (by norm_num) le_rfl le_rfl hβ j
  have hγ_det : ∀ j : Fin 5, 0 < C_det j → γ ≤ q_vec j - b := fun j hj ↦ by
    refine hγ_active 1 one_pos j ?_
    rw [isActiveTrackingIndex_iff]
    fin_cases j
    · simpa [C_det] using hj
    · simpa [C_det] using hj
    · change 0 < trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4))
        K3 K4 K5 L A_bar (1 / 4) 0 0 α β lam 2 at hj
      change 0 < trackingConstant (effectiveBiasK1 K1 K4_lam β (1 / 4))
        K3 K4 K5 L A_bar (1 / 4) 1 E_tau_sq α β lam 2
      rw [trackingConstant_two] at hj ⊢
      have h1 : 0 ≤ E_tau_sq * α ^ 2 := mul_nonneg hE_tau_nn (sq_nonneg α)
      linarith
    · simpa [C_det] using hj
    · simpa [C_det] using hj
  have hq_active : ∀ j : Fin 5, 0 < C_det j → 0 < q_vec j := fun j hj ↦ by
    have := hγ_det j hj; linarith
  obtain ⟨N₀, hN₀⟩ := exists_threshold_beta_contraction hp.K2_nonneg hb0
  let u : ℕ → ℝ := splitDetTracking N₀ E β_seq R_bar
  let v : ℕ → ℝ := splitDelayTracking N₀ β_seq D
  have hE_rec : ∀ n ≥ N₀, E (n + 1) ≤ (1 - β_seq n) * E n + R_bar n + D n := fun n hn ↦ by
    have hstep := integral_norm_sq_trackingError_contraction_le hf hA hp hx₀ hw hy₀
      (fun k ↦ (hα_pos k).le) (hβ_pos n) (hN₀ n hn).1
    have hsum_n := trackingResidualR_plus_delay_le_sum_five
      (K1 := K1) (K3 := K3) (K4 := K4) (K4_lam := K4_lam) (K5 := K5) (L := L) (A_bar := A_bar)
      (C_D := 0) (E_tau_sq := 0) (α := α) (β := β) (lam := lam)
      (a := a) (b := b) (p := p) hp.K4_lam_nonneg hβ hb0.le n
    dsimp only [E, D, R_bar, C_det, q_vec, α_seq, β_seq] at hstep hsum_n ⊢
    linarith
  have hu_rec : ∀ n ≥ N₀,
      u (n + 1) ≤ (1 - β * (1 + (n : ℝ)) ^ (-b)) * u n +
        ∑ j : Fin 5, C_det j * (1 + (n : ℝ)) ^ (-q_vec j) := fun n hn ↦ by
    dsimp only [u, R_bar, β_seq]
    rw [splitDetTracking_succ_of_le hn]
  obtain ⟨C_det1, hC_det1, hu_rate⟩ := exists_rate_of_eventual_contraction (u := u) le_rfl
    (hE_nn 0) hβ hb0 hb1 hγ hC_nn hq_active hγ_det (fun n hn ↦ (hN₀ n hn).2) hu_rec
  have hR_nn : ∀ k, 0 ≤ R_bar k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_nn j) (by positivity)
  have hu_nn : ∀ k, 0 ≤ u k :=
    splitDetTracking_nonneg hE_nn (fun n hn ↦ (hN₀ n hn).2) hR_nn
  have hle_uv : ∀ {k : ℕ}, N₀ ≤ k → E k ≤ u k + v k :=
    le_splitDet_add_splitDelay (fun n hn ↦ (hN₀ n hn).2) hE_rec
  have hv_nn : ∀ k : ℕ, 0 ≤ v k := splitDelayTracking_nonneg (fun n hn ↦ (hN₀ n hn).2) hD_nn
  have hα_sq_sum : Summable (fun k : ℕ ↦ α_seq k ^ 2) := by
    have heq : (fun k : ℕ ↦ α_seq k ^ 2) = fun k : ℕ ↦ α ^ 2 * (1 + (k : ℝ)) ^ (-(2 * a)) := by
      ext k
      have hk : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      dsimp only [α_seq]
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-a)) 2, ← Real.rpow_mul hk.le]
      congr 2; ring
    rw [heq]
    exact summable_rpow_neg_of_one_lt (sq_pos_of_pos hα) (by linarith)
  have hαβ_sum : Summable (fun k : ℕ ↦ α_seq k ^ 2 / β_seq k) := by
    have heq : (fun k : ℕ ↦ α_seq k ^ 2 / β_seq k) =
        fun k : ℕ ↦ (α ^ 2 / β) * (1 + (k : ℝ)) ^ (-(2 * a - b)) := by
      ext k
      have hk : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      dsimp only [α_seq, β_seq]
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-a)) 2, ← Real.rpow_mul hk.le]
      calc (α ^ 2 * (1 + (k : ℝ)) ^ (-a * 2)) / (β * (1 + (k : ℝ)) ^ (-b))
          = (α ^ 2 / β) * ((1 + (k : ℝ)) ^ (-a * 2) / (1 + (k : ℝ)) ^ (-b)) := by ring
        _ = (α ^ 2 / β) * (1 + (k : ℝ)) ^ (-(2 * a - b)) := by
            rw [← Real.rpow_sub hk]; congr 2; ring
    rw [heq]
    exact summable_rpow_neg_of_one_lt (by positivity) h2ab
  obtain ⟨hI_sum, hI_tsum⟩ := tsum_integral_trackingDelaySum_le hτ hτ_meas hp.τ_le hα_sq_sum w
  let M_pref : ℝ := delayPrefactorBound K2 L A_bar K5 β
  have hM_pref_nn : 0 ≤ M_pref := by
    dsimp only [M_pref]; rw [delayPrefactorBound_apply]; have := hp.K2_nonneg; positivity
  have hD_le_pref : ∀ k : ℕ,
      D (k + 1) ≤ M_pref * ∫ ω, trackingDelaySum α_seq (k + 1) (τ_w (k + 1) ω w) ∂μ := fun k ↦ by
    have hn1 : (1 : ℝ) ≤ 1 + ((k + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hrpow : (1 + ((k + 1 : ℕ) : ℝ)) ^ (-b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hβ_le : β_seq (k + 1) ≤ β := by
      dsimp only [β_seq]
      exact mul_le_of_le_one_right hβ.le hrpow
    have hβ_sq : β_seq (k + 1) ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (hβ_pos (k + 1)).le hβ_le 2
    have hcoeff : 4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β_seq (k + 1) ^ 2 +
        L ^ 2 * A_bar ^ 2 * K5 ^ 2 ≤ M_pref := by
      have hc0 : 0 ≤ 4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.K2_nonneg)
          (sq_nonneg L)) (sq_nonneg A_bar)) (sq_nonneg K5)
      have h4 := mul_le_mul_of_nonneg_left hβ_sq hc0
      dsimp only [M_pref]; rw [delayPrefactorBound_apply]; linarith
    have heq : (fun ω ↦ trackingDelayTermD K2 L A_bar K5 α_seq (β_seq (k + 1)) (k + 1)
          (τ_w (k + 1) ω w)) =
        fun ω ↦ (4 * K2 * L ^ 2 * A_bar ^ 2 * K5 ^ 2 * β_seq (k + 1) ^ 2 +
          L ^ 2 * A_bar ^ 2 * K5 ^ 2) * trackingDelaySum α_seq (k + 1) (τ_w (k + 1) ω w) := by
      ext ω; exact trackingDelayTermD_apply K2 L A_bar K5 α_seq _ (k + 1) _
    dsimp only [D]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_right hcoeff
      (integral_nonneg fun ω ↦ trackingDelaySum_nonneg α_seq (k + 1) (τ_w (k + 1) ω w))
  have hD_succ_sum : Summable (fun k ↦ D (k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hD_nn (k + 1)) hD_le_pref (hI_sum.mul_left M_pref)
  have hD_sum : Summable D := (summable_nat_add_iff 1).mp hD_succ_sum
  let M_D : ℝ := M_pref * (E_tau_sq * ∑' k, α_seq k ^ 2)
  have hM_D_nn : 0 ≤ M_D := mul_nonneg hM_pref_nn
    (mul_nonneg hE_tau_nn (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hD_tsum : ∑' k, D k ≤ M_D := by
    have hD0 : D 0 = 0 := by simp [D, trackingDelayTermD_apply]
    have hts1 : ∑' k, D (k + 1) ≤
        M_pref * ∑' k, ∫ ω, trackingDelaySum α_seq (k + 1) (τ_w (k + 1) ω w) ∂μ := by
      have h1 := hD_succ_sum.tsum_le_tsum hD_le_pref (hI_sum.mul_left M_pref)
      simpa only [tsum_mul_left] using h1
    have hts2 : M_pref * ∑' k, ∫ ω, trackingDelaySum α_seq (k + 1) (τ_w (k + 1) ω w) ∂μ ≤ M_D :=
      mul_le_mul_of_nonneg_left hI_tsum hM_pref_nn
    rw [hD_sum.tsum_eq_zero_add, hD0, zero_add]
    exact hts1.trans hts2
  let M_αβ : ℝ := ∑' k, α_seq k ^ 2 / β_seq k
  have hM_αβ_nn : 0 ≤ M_αβ := tsum_nonneg fun k ↦ by positivity
  have hv_tail_sum : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico N₀ (n + 1), α_seq k * Real.sqrt (v k) ≤ Real.sqrt (M_αβ * M_D) := by
    intro n
    let s := Finset.Ico N₀ (n + 1)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k ↦ α_seq k / Real.sqrt (β_seq k)) (fun k ↦ Real.sqrt (β_seq k * v k))
    have hlhs : ∑ k ∈ s, (α_seq k / Real.sqrt (β_seq k)) * Real.sqrt (β_seq k * v k) =
        ∑ k ∈ s, α_seq k * Real.sqrt (v k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.sqrt_mul (hβ_pos k).le, ← mul_assoc, div_mul_eq_mul_div,
        mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (hβ_pos k))]
    have hrhs1 : ∑ k ∈ s, (α_seq k / Real.sqrt (β_seq k)) ^ 2 ≤ M_αβ := by
      have heq : ∑ k ∈ s, (α_seq k / Real.sqrt (β_seq k)) ^ 2 =
          ∑ k ∈ s, α_seq k ^ 2 / β_seq k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (hβ_pos k).le]
      rw [heq]
      exact hαβ_sum.sum_le_tsum s (fun k _ ↦ by positivity)
    have hrhs2 : ∑ k ∈ s, Real.sqrt (β_seq k * v k) ^ 2 ≤ M_D := by
      have heq : ∑ k ∈ s, Real.sqrt (β_seq k * v k) ^ 2 = ∑ k ∈ s, β_seq k * v k :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (mul_nonneg (hβ_pos k).le (hv_nn k))
      rw [heq]
      calc ∑ k ∈ s, β_seq k * v k
          ≤ ∑ k ∈ s, D k := sum_Ico_mul_splitDelayTracking_le (fun m hm ↦ (hN₀ m hm).2) hD_nn n
        _ ≤ ∑ k ∈ Finset.range (n + 1), D k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k _ _ ↦ hD_nn k)
        _ ≤ ∑' k, D k := hD_sum.sum_le_tsum (Finset.range (n + 1)) (fun k _ ↦ hD_nn k)
        _ ≤ M_D := hD_tsum
    rw [hlhs] at hcs
    have hprod : (∑ k ∈ s, α_seq k * Real.sqrt (v k)) ^ 2 ≤ M_αβ * M_D :=
      hcs.trans (mul_le_mul hrhs1 hrhs2 (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hM_αβ_nn)
    exact Real.le_sqrt_of_sq_le hprod
  let C_init : ℝ := (N₀ : ℝ) * (α * Real.sqrt (∑ j ∈ Finset.range N₀, E j))
  have hC_init_nn : 0 ≤ C_init := by positivity
  let C_delay : ℝ := C_init + Real.sqrt (M_αβ * M_D)
  have hC_delay_nn : 0 ≤ C_delay := add_nonneg hC_init_nn (Real.sqrt_nonneg _)
  let c_low : ℝ := α_seq 1 * (1 + (1 : ℝ)) ^ (-γ / 2)
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  let r_w : ℝ := Real.sqrt C_det1 + C_delay / c_low
  have hr_w_pos : 0 < r_w := by positivity
  refine ⟨r_w ^ 2, sq_pos_of_pos hr_w_pos, fun {n} hn ↦ ?_⟩
  let S_all := Finset.Icc 1 n
  have hsplit_sum :
      (∑ k ∈ S_all, α_seq k * Real.sqrt (E k)) =
        (∑ k ∈ S_all.filter (fun k ↦ k < N₀), α_seq k * Real.sqrt (E k)) +
          (∑ k ∈ S_all.filter (fun k ↦ ¬ k < N₀), α_seq k * Real.sqrt (E k)) :=
    (Finset.sum_filter_add_sum_filter_not S_all (fun k ↦ k < N₀)
      (fun k ↦ α_seq k * Real.sqrt (E k))).symm
  have hpart1 : (∑ k ∈ S_all.filter (fun k ↦ k < N₀), α_seq k * Real.sqrt (E k)) ≤ C_init := by
    have hterm : ∀ k ∈ S_all.filter (fun k ↦ k < N₀),
        α_seq k * Real.sqrt (E k) ≤ α * Real.sqrt (∑ j ∈ Finset.range N₀, E j) := fun k hk ↦ by
      have hkN₀ : k < N₀ := (Finset.mem_filter.mp hk).2
      have hα_le : α_seq k ≤ α := by
        have hk1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hrp := Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith : -a ≤ 0)
        dsimp [α_seq]; nlinarith
      have hE_le : E k ≤ ∑ j ∈ Finset.range N₀, E j :=
        Finset.single_le_sum (fun j _ ↦ hE_nn j) (Finset.mem_range.mpr hkN₀)
      exact mul_le_mul hα_le (Real.sqrt_le_sqrt hE_le) (Real.sqrt_nonneg _) hα.le
    have hcard : ((S_all.filter (fun k ↦ k < N₀)).card : ℝ) ≤ (N₀ : ℝ) := by
      have hsub : S_all.filter (fun k ↦ k < N₀) ⊆ Finset.range N₀ := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N₀)
    calc (∑ k ∈ S_all.filter (fun k ↦ k < N₀), α_seq k * Real.sqrt (E k))
        ≤ ∑ _k ∈ S_all.filter (fun k ↦ k < N₀), α * Real.sqrt (∑ j ∈ Finset.range N₀, E j) :=
          Finset.sum_le_sum hterm
      _ = ((S_all.filter (fun k ↦ k < N₀)).card : ℝ) *
            (α * Real.sqrt (∑ j ∈ Finset.range N₀, E j)) := by simp
      _ ≤ C_init :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hpart2 :
      (∑ k ∈ S_all.filter (fun k ↦ ¬ k < N₀), α_seq k * Real.sqrt (E k)) ≤
        Real.sqrt C_det1 * (∑ k ∈ S_all, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
          Real.sqrt (M_αβ * M_D) := by
    let S2 := S_all.filter (fun k ↦ ¬ k < N₀)
    have hterm : ∀ k ∈ S2,
        α_seq k * Real.sqrt (E k) ≤
          Real.sqrt C_det1 * (α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
            α_seq k * Real.sqrt (v k) := fun k hk ↦ by
      have hkN₀ : N₀ ≤ k := not_lt.mp (Finset.mem_filter.mp hk).2
      have h1 : Real.sqrt (E k) ≤ Real.sqrt (u k + v k) := Real.sqrt_le_sqrt (hle_uv hkN₀)
      have h2 : Real.sqrt (u k + v k) ≤ Real.sqrt (u k) + Real.sqrt (v k) :=
        sqrt_add_le_sqrt_add_sqrt (hu_nn k) (hv_nn k)
      have h3 : Real.sqrt (u k) ≤ Real.sqrt C_det1 * (1 + (k : ℝ)) ^ (-γ / 2) := by
        have hs := Real.sqrt_le_sqrt (hu_rate k).1
        rw [Real.sqrt_mul hC_det1.le] at hs
        refine hs.trans_eq ?_
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + (k : ℝ))]
        congr 1; ring
      have h4 := mul_le_mul_of_nonneg_left
        (h1.trans (h2.trans (add_le_add h3 le_rfl))) (hα_pos k).le
      linarith
    have hsub_all : S2 ⊆ S_all := Finset.filter_subset _ _
    have hsub_ico : S2 ⊆ Finset.Ico N₀ (n + 1) := fun k hk ↦ by
      have hk' := Finset.mem_filter.mp hk
      exact Finset.mem_Ico.mpr ⟨not_lt.mp hk'.2, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk'.1).2⟩
    have hs1 : ∑ k ∈ S2, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) ≤
        ∑ k ∈ S_all, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun k _ _ ↦ by positivity
    have hs2 : ∑ k ∈ S2, α_seq k * Real.sqrt (v k) ≤
        ∑ k ∈ Finset.Ico N₀ (n + 1), α_seq k * Real.sqrt (v k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun k _ _ ↦
        mul_nonneg (hα_pos k).le (Real.sqrt_nonneg _)
    calc ∑ k ∈ S2, α_seq k * Real.sqrt (E k)
        ≤ ∑ k ∈ S2, (Real.sqrt C_det1 * (α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
            α_seq k * Real.sqrt (v k)) := Finset.sum_le_sum hterm
      _ = Real.sqrt C_det1 * (∑ k ∈ S2, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
            ∑ k ∈ S2, α_seq k * Real.sqrt (v k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ Real.sqrt C_det1 * (∑ k ∈ S_all, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
            Real.sqrt (M_αβ * M_D) :=
          add_le_add (mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _))
            (hs2.trans (hv_tail_sum n))
  have hc_low_le : c_low ≤ ∑ k ∈ S_all, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) := by
    simpa only [c_low, Nat.cast_one] using
      Finset.single_le_sum (f := fun k ↦ α_seq k * (1 + (k : ℝ)) ^ (-γ / 2))
        (fun k _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  have hdelay_abs : C_delay ≤
    (C_delay / c_low) * ∑ k ∈ S_all, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hc_low_le (div_nonneg hC_delay_nn hc_low_pos.le)
    rwa [div_mul_cancel₀ _ hc_low_pos.ne'] at hmul
  rw [Real.sqrt_sq hr_w_pos.le]
  dsimp only [r_w, C_delay, S_all] at hsplit_sum hpart1 hpart2 hdelay_abs ⊢
  linarith

/-- Uniform weighted $\ell^2$-norm tracking-error sum bound over all honest workers
$w \in \mathcal{A}^c$ under $L^2$-dominated staleness (`IsL2DominatedStaleness`) whenever
$2a - b > 1$. -/
theorem exists_uniform_weighted_tracking_error_sum_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} {α β lam a b p γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hγ : 0 < γ) (h2ab : 1 < 2 * a - b)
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
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w'))
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ C_tilde > 0, ∀ w ∈ A_advᶜ, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) *
        Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ)) ≤
        Real.sqrt C_tilde *
          ∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2) := by
  classical
  have hper : ∀ w : Fin N, ∃ C_w > 0, w ∈ A_advᶜ → ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) *
        Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ)) ≤
        Real.sqrt C_w *
          ∑ k ∈ Finset.Icc 1 n, (α * (1 + (k : ℝ)) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2) := fun w ↦ by
    by_cases hw : w ∈ A_advᶜ
    · obtain ⟨C_w, hC_w, hbd⟩ := exists_weighted_tracking_error_sum_bound hf hA hα hβ hb0 hb1
        hγ h2ab hp hx₀ hw (hy₀ w hw) hτ hτ_meas hγ_active
      exact ⟨C_w, hC_w, fun _ {n} hn ↦ hbd hn⟩
    · exact ⟨1, one_pos, fun hcontra ↦ False.elim (hw hcontra)⟩
  choose C_w hC_w_pos hbd_w using hper
  let C_tilde : ℝ := 1 + ∑ w : Fin N, C_w w
  have hsum_nn : 0 ≤ ∑ w : Fin N, C_w w := Finset.sum_nonneg fun w _ ↦ (hC_w_pos w).le
  refine ⟨C_tilde, by linarith, fun w hw {n} hn ↦ ?_⟩
  have hle : C_w w ≤ C_tilde := by
    have := Finset.single_le_sum (f := C_w) (fun u _ ↦ (hC_w_pos u).le) (Finset.mem_univ w)
    dsimp only [C_tilde]; linarith
  exact (hbd_w w hw hn).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle)
      (Finset.sum_nonneg fun k _ ↦ by positivity))

/-! ### 2. Proposition C.3 and Corollary C.2 -/

/-- **Proposition C.3**: ergodic gradient-norm upper bound
in terms of the objective gap, uniform tracking-error decay `(1 + k)^(-γ/2)`, and squared slow
step sizes under Assumption 5 (`IsL2DominatedStaleness`) and `1 < 2 * a - b`. Here `C_tilde > 0`
is uniform in `n` and honest workers `w ∈ A_advᶜ`. -/
theorem ergodic_gradient_norm_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam a b p γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb0 : 0 < b) (hb1 : b < 1)
    (hγ : 0 < γ) (h2ab : 1 < 2 * a - b)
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
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ η > 0, ∃ C_tilde > 0, ∀ {n : ℕ}, 1 ≤ n →
      let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
      let S_n := stepPartialSum α_seq n
      (∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) / S_n ≤
        ((∫ ω, f (x 1 ω) ∂μ) - sInf (Set.range f)) / (η * S_n) +
          (2 * (A_advᶜ.card : ℝ) / η) *
            ((Real.sqrt C_tilde * Real.sqrt m *
              ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) / S_n) +
          (L * K5 ^ 2 / (2 * η)) * ((∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2) / S_n) := by
  obtain ⟨η, hη, hcond⟩ := condExp_f_succ_le_of_robust hf hrob hp hx₀
  have hτ_meas : ∀ n w', Measurable (fun ω ↦ τ_w n ω w') := fun n w' ↦
    ((hp.adapted_τ w' n).mono (ℱ.le n)).measurable
  obtain ⟨C_tilde, hC_tilde, htrack⟩ := exists_uniform_weighted_tracking_error_sum_bound hf hA
    hα hβ hb0 hb1 hγ h2ab hp hx₀ hy₀ hτ hτ_meas hγ_active
  refine ⟨η, hη, C_tilde, hC_tilde, fun {n} hn ↦ ?_⟩
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  let S_n : ℝ := stepPartialSum α_seq n
  have hα_pos : ∀ k, 0 < α_seq k := fun k ↦ mul_pos hα (Real.rpow_pos_of_pos (by positivity) _)
  have hS_pos : 0 < S_n := stepPartialSum_pos (fun k _ ↦ hα_pos k) hn
  let E_f : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) ∂μ
  have hstep_int : ∀ k : ℕ,
      η * (α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) ≤
        (E_f k - E_f (k + 1)) +
          2 * ∑ w ∈ A_advᶜ,
            α_seq k * ∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ +
          (L * K5 ^ 2 / 2) * α_seq k ^ 2 := by
    intro k
    have hf_int : Integrable (fun ω ↦ f (x k ω)) μ := hp.integrable_f_x hf hx₀ k
    have hgrad_int : Integrable (fun ω ↦ l1Norm (gradf (x k ω))) μ :=
      integrable_l1Norm_of_memLp (hp.memLp_gradf_x hf hx₀ k)
    have herr_int : ∀ w ∈ A_advᶜ,
        Integrable (fun ω ↦ l1Norm (trackingError A gradf (x k ω) (y k ω) w)) μ := fun w hw ↦
      integrable_l1Norm_of_memLp (hp.memLp_trackingError hf hx₀ hw (hy₀ w hw) k)
    let rhs1 : Ω → ℝ := fun ω ↦ f (x k ω) - α_seq k * η * l1Norm (gradf (x k ω))
    let rhs2 : Ω → ℝ :=
      fun ω ↦ 2 * α_seq k * ∑ w ∈ A_advᶜ, l1Norm (trackingError A gradf (x k ω) (y k ω) w)
    let c_const : ℝ := (L / 2) * α_seq k ^ 2 * K5 ^ 2
    have hrhs1_int : Integrable rhs1 μ := hf_int.sub (hgrad_int.const_mul (α_seq k * η))
    have hrhs2_int : Integrable rhs2 μ :=
      (integrable_finsetSum A_advᶜ herr_int).const_mul (2 * α_seq k)
    have hrhs12_int : Integrable (fun ω ↦ rhs1 ω + rhs2 ω) μ := hrhs1_int.add hrhs2_int
    have hrhs_int : Integrable (fun ω ↦ rhs1 ω + rhs2 ω + c_const) μ :=
      hrhs12_int.add (integrable_const c_const)
    have hmono := integral_mono_ae integrable_condExp hrhs_int (hcond (hα_pos k).le)
    rw [integral_condExp (ℱ.le k), integral_add hrhs12_int (integrable_const c_const),
      integral_add hrhs1_int hrhs2_int] at hmono
    have hrhs1_eq : ∫ ω, rhs1 ω ∂μ =
        E_f k - α_seq k * η * ∫ ω, l1Norm (gradf (x k ω)) ∂μ := by
      dsimp only [rhs1, E_f]
      rw [integral_sub hf_int (hgrad_int.const_mul _), integral_const_mul]
    have hrhs2_eq : ∫ ω, rhs2 ω ∂μ = 2 * ∑ w ∈ A_advᶜ,
        α_seq k * ∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ := by
      dsimp only [rhs2]
      rw [integral_const_mul, integral_finsetSum A_advᶜ herr_int, mul_assoc, ← Finset.mul_sum]
    have hconst_eq : (∫ _ : Ω, c_const ∂μ) = c_const := by simp [probReal_univ]
    rw [hrhs1_eq, hrhs2_eq, hconst_eq] at hmono
    dsimp only [c_const] at hmono
    change E_f (k + 1) ≤ _ at hmono
    linarith
  have herr_double :
      (∑ k ∈ Finset.Icc 1 n, ∑ w ∈ A_advᶜ,
          α_seq k * ∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ) ≤
        (A_advᶜ.card : ℝ) * (Real.sqrt C_tilde * Real.sqrt m *
          ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) := by
    rw [Finset.sum_comm]
    have hworker : ∀ w ∈ A_advᶜ,
        (∑ k ∈ Finset.Icc 1 n,
            α_seq k * ∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ) ≤
          Real.sqrt C_tilde * Real.sqrt m *
            ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) := fun w hw ↦ by
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          α_seq k * (∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ) ≤
            Real.sqrt m * (α_seq k *
              Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ)) := fun k _ ↦ by
        have h1 := integral_l1Norm_le_sqrt_mul_sqrt_integral_norm_sq
          (hp.memLp_trackingError hf hx₀ hw (hy₀ w hw) k)
        exact (mul_le_mul_of_nonneg_left h1 (hα_pos k).le).trans_eq (by ring)
      calc (∑ k ∈ Finset.Icc 1 n,
              α_seq k * ∫ ω, l1Norm (trackingError A gradf (x k ω) (y k ω) w) ∂μ)
          ≤ ∑ k ∈ Finset.Icc 1 n, Real.sqrt m * (α_seq k *
              Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ)) :=
            Finset.sum_le_sum hterm
        _ = Real.sqrt m * ∑ k ∈ Finset.Icc 1 n, α_seq k *
              Real.sqrt (∫ ω, ‖trackingError A gradf (x k ω) (y k ω) w‖ ^ 2 ∂μ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt m * (Real.sqrt C_tilde *
              ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) :=
            mul_le_mul_of_nonneg_left (htrack w hw hn) (Real.sqrt_nonneg m)
        _ = Real.sqrt C_tilde * Real.sqrt m *
              ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2) := by ring
    exact (Finset.sum_le_sum hworker).trans (by simp)
  have hsum_le :
      η * ∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ ≤
        (E_f 1 - E_f (n + 1)) +
          2 * (A_advᶜ.card : ℝ) *
            (Real.sqrt C_tilde * Real.sqrt m *
              ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
          (L * K5 ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.Icc 1 n) fun k _ ↦ hstep_int k
    simp only [Finset.sum_add_distrib, sum_Icc_sub_succ_eq E_f hn] at h1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  have hlow : sInf (Set.range f) ≤ E_f (n + 1) := by
    have h1 := integral_mono (integrable_const (sInf (Set.range f)))
      (hp.integrable_f_x hf hx₀ (n + 1)) (fun ω ↦ hf.sInf_range_le (x (n + 1) ω))
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hdiv := div_le_div_of_nonneg_right (by linarith :
      η * ∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ ≤
        (E_f 1 - sInf (Set.range f)) +
          2 * (A_advᶜ.card : ℝ) * (Real.sqrt C_tilde * Real.sqrt m *
            ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) +
          (L * K5 ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2) (mul_pos hη hS_pos).le
  rw [mul_div_mul_left _ _ hη.ne'] at hdiv
  exact hdiv.trans_eq (by ring)

/-- **Corollary C.2**: explicit summation constants
$K_{M1}, K_{M2} > 0$ in the three-term ergodic gradient bound together with the unified
bottleneck decay rate $\mathcal{O}((n+1)^{-\min\{\gamma/2, a, 1-a\}})$ under Assumption 5
(`IsL2DominatedStaleness`) and `1 < 2 * a - b`. -/
theorem ergodic_gradient_norm_rate_constants {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    {α β lam a b p γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hγ : 0 < γ) (h2ab : 1 < 2 * a - b)
    (ha_gamma : a + γ / 2 ≠ 1) (h2a : 2 * a ≠ 1)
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
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) α β lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ η > 0, ∃ C_tilde > 0, ∃ K_M1 > 0, ∃ K_M2 > 0, ∃ C_tot > 0, ∀ {n : ℕ}, 1 ≤ n →
      let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
      let S_n := stepPartialSum α_seq n
      ((∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) / S_n ≤
        ((∫ ω, f (x 1 ω) ∂μ) - sInf (Set.range f)) / (η * S_n) +
          (K_M1 * (2 * (A_advᶜ.card : ℝ) / η * Real.sqrt C_tilde)) * Real.sqrt m *
            (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) +
          (K_M2 * (L * K5 ^ 2 * α / (2 * η))) * (1 + (n : ℝ)) ^ (-min a (1 - a))) ∧
      ((∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) / S_n ≤
        C_tot * ((n : ℝ) + 1) ^ (-min (γ / 2) (min a (1 - a)))) := by
  obtain ⟨η, hη, C_tilde, hC_tilde, hprop⟩ :=
    ergodic_gradient_norm_bound hf hA hrob hα hβ hb0 hb1 hγ h2ab hp hx₀ hy₀ hτ hγ_active
  obtain ⟨K_M1, hK_M1, hM1⟩ := exists_ergodic_tracking_ratio_bound ha ha1 hγ ha_gamma
  obtain ⟨K_M2, hK_M2, hM2⟩ := exists_ergodic_sq_step_ratio_bound ha ha1 h2a
  obtain ⟨c_a, hc_a, hS_low⟩ := exists_stepPartialSum_lower_bound ha ha1
  let I₁ : ℝ := (∫ ω, f (x 1 ω) ∂μ) - sInf (Set.range f)
  have hI₁_nn : 0 ≤ I₁ := by
    have h1 := integral_mono (integrable_const (sInf (Set.range f)))
      (hp.integrable_f_x hf hx₀ 1) (fun ω ↦ hf.sInf_range_le (x 1 ω))
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    dsimp only [I₁]; linarith
  let D₁ : ℝ := K_M1 * (2 * (A_advᶜ.card : ℝ) / η * Real.sqrt C_tilde) * Real.sqrt m
  let D₂ : ℝ := K_M2 * (L * K5 ^ 2 * α / (2 * η))
  let C_tot : ℝ := I₁ / (η * c_a * α) + D₁ + D₂ + 1
  have hD₁_nn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hD₂_nn : 0 ≤ D₂ := by have := hf.L_pos.le; dsimp only [D₂]; positivity
  have hC_tot : 0 < C_tot := by dsimp only [C_tot]; positivity
  refine ⟨η, hη, C_tilde, hC_tilde, K_M1, hK_M1, K_M2, hK_M2, C_tot, hC_tot, fun {n} hn ↦ ?_⟩
  let α_seq : ℕ → ℝ := fun k ↦ α * (1 + (k : ℝ)) ^ (-a)
  let S_n : ℝ := stepPartialSum α_seq n
  have hbd := hprop hn
  have hm1 :
      (∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) / S_n ≤
        K_M1 * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) := by
    have heq_num : (∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) =
        ∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) * (1 + (k : ℝ)) ^ (-γ / 2) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [α_seq]; rw [add_comm (1 : ℝ) (k : ℝ)]
    rw [heq_num, show S_n = stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n from
      stepPartialSum_add_comm α a n]
    exact hM1 α hα hn
  have hm2 : (∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2) / S_n ≤
      K_M2 * α * (1 + (n : ℝ)) ^ (-min a (1 - a)) := by
    have heq_num : (∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2) =
        ∑ k ∈ Finset.Icc 1 n, (α * ((k : ℝ) + 1) ^ (-a)) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [α_seq]; rw [add_comm (1 : ℝ) (k : ℝ)]
    rw [heq_num, show S_n = stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n from
      stepPartialSum_add_comm α a n]
    exact hM2 α hα hn
  have hterm2 :
      (2 * (A_advᶜ.card : ℝ) / η) * ((Real.sqrt C_tilde * Real.sqrt m *
          ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) / S_n) ≤
        D₁ * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) := by
    rw [show (2 * (A_advᶜ.card : ℝ) / η) * ((Real.sqrt C_tilde * Real.sqrt m *
        ∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) / S_n) =
      (2 * (A_advᶜ.card : ℝ) / η) * (Real.sqrt C_tilde * Real.sqrt m) *
        ((∑ k ∈ Finset.Icc 1 n, α_seq k * (1 + (k : ℝ)) ^ (-γ / 2)) / S_n) by ring]
    exact (mul_le_mul_of_nonneg_left hm1 (by positivity)).trans_eq (by dsimp only [D₁]; ring)
  have hterm3 :
      (L * K5 ^ 2 / (2 * η)) * ((∑ k ∈ Finset.Icc 1 n, α_seq k ^ 2) / S_n) ≤
        D₂ * (1 + (n : ℝ)) ^ (-min a (1 - a)) :=
    (mul_le_mul_of_nonneg_left hm2 (by have := hf.L_pos.le; positivity)).trans_eq
      (by dsimp only [D₂]; ring)
  have h3term :
      (∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) / S_n ≤
        I₁ / (η * S_n) + D₁ * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) +
          D₂ * (1 + (n : ℝ)) ^ (-min a (1 - a)) := by
    dsimp only [I₁]; linarith
  refine ⟨by simpa only [D₁, D₂, I₁] using h3term, ?_⟩
  let s : ℝ := min (γ / 2) (min a (1 - a))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hS_bd : c_a * α * ((n : ℝ) + 1) ^ (1 - a) ≤ S_n := by
    rw [show S_n = stepPartialSum (fun k ↦ α * ((k : ℝ) + 1) ^ (-a)) n from
      stepPartialSum_add_comm α a n]
    exact hS_low α hα hn
  have hterm1 : I₁ / (η * S_n) ≤ (I₁ / (η * c_a * α)) * ((n : ℝ) + 1) ^ (-s) := by
    have hdiv := div_le_div_of_nonneg_left hI₁_nn
      (by positivity : 0 < η * (c_a * α * ((n : ℝ) + 1) ^ (1 - a)))
      (mul_le_mul_of_nonneg_left hS_bd hη.le)
    have hrpow : (((n : ℝ) + 1) ^ (1 - a))⁻¹ ≤ ((n : ℝ) + 1) ^ (-s) := by
      rw [← Real.rpow_neg hn_pos.le (1 - a)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ((min_le_right _ _).trans
        (min_le_right _ _)))
    calc I₁ / (η * S_n)
        ≤ I₁ / (η * (c_a * α * ((n : ℝ) + 1) ^ (1 - a))) := hdiv
      _ = (I₁ / (η * c_a * α)) * (((n : ℝ) + 1) ^ (1 - a))⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
      _ ≤ (I₁ / (η * c_a * α)) * ((n : ℝ) + 1) ^ (-s) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hpow2 : (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) ≤ ((n : ℝ) + 1) ^ (-s) := by
    rw [add_comm (1 : ℝ) (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_min (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hpow3 : (1 + (n : ℝ)) ^ (-min a (1 - a)) ≤ ((n : ℝ) + 1) ^ (-s) := by
    rw [add_comm (1 : ℝ) (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
  have hnonneg_tail : 0 ≤ 1 * ((n : ℝ) + 1) ^ (-s) := by positivity
  calc (∑ k ∈ Finset.Icc 1 n, α_seq k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) / S_n
      ≤ I₁ / (η * S_n) + D₁ * (1 + (n : ℝ)) ^ (-min (γ / 2) (1 - a)) +
          D₂ * (1 + (n : ℝ)) ^ (-min a (1 - a)) := h3term
    _ ≤ (I₁ / (η * c_a * α)) * ((n : ℝ) + 1) ^ (-s) + D₁ * ((n : ℝ) + 1) ^ (-s) +
          D₂ * ((n : ℝ) + 1) ^ (-s) :=
        add_le_add (add_le_add hterm1 (mul_le_mul_of_nonneg_left hpow2 hD₁_nn))
          (mul_le_mul_of_nonneg_left hpow3 hD₂_nn)
    _ ≤ C_tot * ((n : ℝ) + 1) ^ (-s) := by
        have := hnonneg_tail; dsimp only [C_tot]; linarith

/-! ### 3. Main Ergodic Rates: Theorems 2.2 and 2.3 -/

private theorem div_mN_schedule_eq (m N : ℕ) (e : ℝ) (s : ℕ → ℝ)
    (hs : ∀ k, s k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-e)) :
    (fun k ↦ s k / ((m : ℝ) * (N : ℝ))) =
      fun k : ℕ ↦ (1 / ((m : ℝ) * (N : ℝ)) ^ 2) * (1 + (k : ℝ)) ^ (-e) := by
  ext k; rw [hs k, add_comm (1 : ℝ) (k : ℝ)]; ring

private theorem lam_schedule_eq {lam p : ℝ} (s : ℕ → ℝ)
    (hs : ∀ k, s k = lam * ((k : ℝ) + 1) ^ (-p)) :
    s = fun k : ℕ ↦ lam * (1 + (k : ℝ)) ^ (-p) :=
  funext fun k ↦ by rw [hs k, add_comm (1 : ℝ) (k : ℝ)]

private theorem neg_min_eq_of_le (γ : ℝ) {a r : ℝ} (h1 : 1 - a ≤ a) (h2 : 1 - a ≤ γ / 2)
    (hr : -(1 - a) = r) : -min (γ / 2) (min a (1 - a)) = r := by
  rw [min_eq_right h1, min_eq_right h2, hr]

private theorem ergodic_rate_from_driftProcess {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    (hm : 0 < m) (hN : 0 < N)
    {lam a b p γ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hγ : 0 < γ) (h2ab : 1 < 2 * a - b) (ha_gamma : a + γ / 2 ≠ 1) (h2a : 2 * a ≠ 1)
    (hr : -min (γ / 2) (min a (1 - a)) = r)
    {α_alg : ℕ → ℝ}
    (hα_alg : ∀ k, α_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-a))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {τ_w : ℕ → Ω → Fin N → ℕ} {τ : Ω → ℕ}
    {g_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {h_tilde B_bias : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m)}
    {K1 K2 K3 K4 K4_lam K5 : ℝ}
    (hp : IsTwoTimescaleDriftProcess μ ℱ A A_adv gradf
      (fun k : ℕ ↦ (1 / ((m : ℝ) * (N : ℝ)) ^ 2) * (1 + (k : ℝ)) ^ (-a))
      (fun k : ℕ ↦ (1 / ((m : ℝ) * (N : ℝ)) ^ 2) * (1 + (k : ℝ)) ^ (-b))
      (fun k : ℕ ↦ lam * (1 + (k : ℝ)) ^ (-p))
      x y τ_w g_tilde h_tilde B_bias K1 K2 K3 K4 K4_lam K5)
    (hx₀ : MemLp (x 0) 2 μ)
    (hy₀ : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex K1 K3 K4 K4_lam K5 L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ)
        (1 / ((m : ℝ) * (N : ℝ)) ^ 2) (1 / ((m : ℝ) * (N : ℝ)) ^ 2) lam j →
        γ ≤ trackingExponent a b p j - b) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, α_alg k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) /
          stepPartialSum α_alg n ≤
        C * (m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) * ((n : ℝ) + 1) ^ r := by
  have hc : 0 < (m : ℝ) * (N : ℝ) := by positivity
  have hα_pos : 0 < 1 / ((m : ℝ) * (N : ℝ)) ^ 2 := by positivity
  obtain ⟨η, _, C_tilde, _, K_M1, _, K_M2, _, C_tot, hC_tot, hbd⟩ :=
    ergodic_gradient_norm_rate_constants hf hA hrob hα_pos hα_pos ha0 ha1 hb0 hb1 hγ h2ab
      ha_gamma h2a hp hx₀ hy₀ hτ hγ_active
  have hmN_pow : 0 < (m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) := by positivity
  refine ⟨C_tot / ((m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ)), div_pos hC_tot hmN_pow, fun {n} hn ↦ ?_⟩
  let α_p : ℕ → ℝ := fun k ↦ (1 / ((m : ℝ) * (N : ℝ)) ^ 2) * (1 + (k : ℝ)) ^ (-a)
  have hα_eq : α_alg = fun k ↦ ((m : ℝ) * (N : ℝ)) * α_p k := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    ext k; rw [hα_alg k, add_comm (k : ℝ) 1]; dsimp only [α_p]; field_simp [hm_ne, hN_ne]
  rw [hα_eq, ergodic_ratio_const_mul hc.ne']
  have hmain := (hbd hn).2
  rw [hr] at hmain
  refine hmain.trans_eq ?_
  rw [mul_assoc (C_tot / _), div_mul_cancel₀ _ hmN_pow.ne']

/-- **Theorem 2.2** (`\label{thm:rate_optimalfirstorder}`, lines 754–766): under smooth coercive
$f$, bounded dictionaries, directional robustness, $L^2$-dominated staleness
(`IsL2DominatedStaleness`, Assumption 5), uniform arrivals, and unbiased finite-variance first-order
gradient estimates, Algorithm 1 with $\alpha_n = \frac{1}{mN}(n+1)^{-3/4-\epsilon}$ and
$\beta_n = \frac{1}{mN}(n+1)^{-1/2}$ ($0 < \epsilon < 1/4$) achieves the ergodic convergence rate
$\mathcal{O}(m^{3/2} N (n+1)^{-1/4 + \epsilon})$. -/
theorem firstOrder_ergodic_convergence_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg : ℕ → ℝ)
    (hα_alg : ∀ k, α_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-((3 : ℝ) / 4 + ε)))
    (hβ_alg : ∀ k, β_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m) (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) {τ : Ω → ℕ}
    (gradEst : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin d))
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hgradEst_meas : ∀ n, ∀ w ∈ A_advᶜ, StronglyMeasurable[𝒢 n] (fun ω ↦ gradEst n ω w))
    (hgradEst_L2 : ∀ n, ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ gradEst n ω w) 2 μ)
    (hgradEst_mean : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ gradEst n ω w | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x (n - τ_w n ω w) ω))
    (hgradEst_var : ∀ n, ∀ w ∈ A_advᶜ,
      μ[fun ω ↦ ‖gradEst n ω w - gradf (x (n - τ_w n ω w) ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignFirstOrderResp A A_adv (gradEst n ω) (Y_adv n ω)) w) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, α_alg k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) /
          stepPartialSum α_alg n ≤
        C * (m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) * ((n : ℝ) + 1) ^ (-1 / 4 + ε) := by
  let a : ℝ := (3 : ℝ) / 4 + ε
  let b : ℝ := (1 : ℝ) / 2
  let p : ℝ := 0
  let γ : ℝ := (1 : ℝ) / 2
  have hp0 := IsTwoTimescaleDriftProcess.ofFirstOrder hf hA A_adv hFG hGF α_alg β_alg (fun _ ↦ 1)
    l i hunif hl_meas hi_meas x y τ_w gradEst Y_adv hσ hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
    hτ_adp hτ_le hgradEst_meas hgradEst_L2 hgradEst_mean hgradEst_var hYadv_meas hstepX hstepY
  rw [div_mN_schedule_eq m N a α_alg hα_alg, div_mN_schedule_eq m N b β_alg hβ_alg,
    show (fun _ : ℕ ↦ (1 : ℝ)) = fun k : ℕ ↦ (1 : ℝ) * (1 + (k : ℝ)) ^ (-p) by
      ext k; simp [p]] at hp0
  obtain ⟨hb0, hba, ha1, _, _, _, _, _, h1a', _, _⟩ := firstOrder_rate_exponents hε0 hε1
  have hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex 0 0 (2 * (m : ℝ) * (N : ℝ) * A_bar ^ 2 * σ ^ 2) 0
        ((m : ℝ) * (N : ℝ) * A_bar) L A_bar C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ)
        (1 / ((m : ℝ) * (N : ℝ)) ^ 2) (1 / ((m : ℝ) * (N : ℝ)) ^ 2) 1 j →
        γ ≤ trackingExponent a b p j - b := by
    intro C_D _ j hj
    fin_cases j
    · rw [isActiveTrackingIndex_iff] at hj
      change 0 < trackingConstant _ _ _ _ _ _ _ _ _ _ _ _ 0 at hj
      rw [trackingConstant_zero] at hj; simp at hj
    · rw [isActiveTrackingIndex_iff] at hj
      change 0 < trackingConstant _ _ _ _ _ _ _ _ _ _ _ _ 1 at hj
      rw [trackingConstant_one, effectiveBiasK1_zero] at hj; simp at hj
    · change γ ≤ trackingExponent a b p 2 - b
      rw [trackingExponent_two]; dsimp only [γ, a, b]; linarith
    · change γ ≤ trackingExponent a b p 3 - b
      rw [trackingExponent_three]; dsimp only [γ, b]; linarith
    · change γ ≤ trackingExponent a b p 4 - b
      rw [trackingExponent_four]; dsimp only [γ, a, b]; linarith
  have hs_eq := neg_min_eq_of_le γ (by dsimp only [a]; linarith) (by dsimp only [γ, a]; linarith)
    (by rw [h1a']; ring : -(1 - a) = -1 / 4 + ε)
  exact ergodic_rate_from_driftProcess hf hA hrob hunif.m_pos hunif.N_pos (hb0.trans hba) ha1
    hb0 (hba.trans ha1) (by norm_num [γ]) (by linarith) (by linarith) (by linarith)
    hs_eq hα_alg hp0 hx₀_L2 hy₀_L2 hτ hγ_active

/-- **Theorem 2.3 (1): Decoupled Zeroth-Order Rate** (`\label{thm:rate_optimal}`, lines 798–812):
under independent additive evaluation noises $(\zeta^{(1)}, \zeta^{(2)})$ with bounded second
moments and $L^2$-dominated staleness (`IsL2DominatedStaleness`, Assumption 5), Algorithm 1 with
$\alpha_n = \frac{1}{mN}(n+1)^{-5/6-\epsilon}$, $\beta_n = \frac{1}{mN}(n+1)^{-2/3}$, and
$\lambda_n = \lambda (n+1)^{-1/6}$ ($0 < \epsilon < 1/6$, $\lambda > 0$) achieves the ergodic
convergence rate $\mathcal{O}(m^{3/2} N (n+1)^{-1/6 + \epsilon})$. -/
theorem zerothOrder_decoupled_ergodic_convergence_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 6) (hlam : 0 < lam)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg lam_seq : ℕ → ℝ)
    (hα_alg : ∀ k, α_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-((5 : ℝ) / 6 + ε)))
    (hβ_alg : ∀ k, β_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
    (hlam_seq : ∀ k, lam_seq k = lam * ((k : ℝ) + 1) ^ (-(1 / 6 : ℝ)))
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m) (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) {τ : Ω → ℕ}
    (ζ₁ ζ₂ : ℕ → Ω → Fin N → Fin m → ℝ)
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hζ₁_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₁ n ω w j))
    (hζ₂_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₂ n ω w j))
    (hζ₁_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₁ n ω w j) 2 μ)
    (hζ₂_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ₂ n ω w j) 2 μ)
    (hζ₁_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₁ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₂_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ₂ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ₁_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₁ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hζ₂_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ₂ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam_seq n)
          (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)) w) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, α_alg k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) /
          stepPartialSum α_alg n ≤
        C * (m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) * ((n : ℝ) + 1) ^ (-1 / 6 + ε) := by
  let a : ℝ := (5 : ℝ) / 6 + ε
  let b : ℝ := (2 : ℝ) / 3
  let p : ℝ := (1 : ℝ) / 6
  let γ : ℝ := (1 : ℝ) / 3
  have hlam_pos : ∀ k, 0 < lam_seq k := fun k ↦ by
    rw [hlam_seq k]; exact mul_pos hlam (Real.rpow_pos_of_pos (by positivity) _)
  have hp0 := IsTwoTimescaleDriftProcess.ofZerothOrder hf hA A_adv hFG hGF α_alg β_alg lam_seq
    hlam_pos l i hunif hl_meas hi_meas x y τ_w ζ₁ ζ₂ Y_adv hK hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
    hτ_adp hτ_le hζ₁_meas hζ₂_meas hζ₁_L2 hζ₂_L2 hζ₁_mean hζ₂_mean hζ₁_var hζ₂_var hYadv_meas
    hstepX hstepY
  rw [div_mN_schedule_eq m N a α_alg hα_alg, div_mN_schedule_eq m N b β_alg hβ_alg,
    lam_schedule_eq lam_seq hlam_seq] at hp0
  obtain ⟨_, _, hba, ha1, _, _, _, _, _, h1a', _, _⟩ := zerothOrder_decoupled_rate_exponents hε0 hε1
  have hb0 : 0 < b := by norm_num [b]
  have hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex (Real.sqrt m * L * A_bar ^ 2) (2 * K * (m : ℝ) ^ 2 * (N : ℝ)) 0
        (4 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4) ((m : ℝ) * (N : ℝ) * A_bar) L A_bar
        C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) (1 / ((m : ℝ) * (N : ℝ)) ^ 2)
        (1 / ((m : ℝ) * (N : ℝ)) ^ 2) lam j →
        γ ≤ trackingExponent a b p j - b := by
    intro C_D _ j hj
    fin_cases j
    · change γ ≤ trackingExponent a b p 0 - b
      rw [trackingExponent_zero]; dsimp only [γ, b, p]; linarith
    · change γ ≤ trackingExponent a b p 1 - b
      rw [trackingExponent_one]; dsimp only [γ, p]; linarith
    · change γ ≤ trackingExponent a b p 2 - b
      rw [trackingExponent_two]; dsimp only [γ, a, b]; linarith
    · rw [isActiveTrackingIndex_iff] at hj
      change 0 < trackingConstant _ _ _ _ _ _ _ _ _ _ _ _ 3 at hj
      rw [trackingConstant_three] at hj; simp at hj
    · change γ ≤ trackingExponent a b p 4 - b
      rw [trackingExponent_four]; dsimp only [γ, a, b]; linarith
  have hs_eq := neg_min_eq_of_le γ (by dsimp only [a]; linarith) (by dsimp only [γ, a]; linarith)
    (by rw [h1a']; ring : -(1 - a) = -1 / 6 + ε)
  exact ergodic_rate_from_driftProcess hf hA hrob hunif.m_pos hunif.N_pos (hb0.trans hba) ha1
    hb0 (hba.trans ha1) (by norm_num [γ]) (by linarith) (by linarith) (by linarith)
    hs_eq hα_alg hp0 hx₀_L2 hy₀_L2 hτ hγ_active

/-- **Theorem 2.3 (2): Coupled Zeroth-Order Rate** (`\label{thm:rate_optimal}`, lines 814–826):
when both function evaluations share the same noise $\zeta_{n+1}^{(1)} = \zeta_{n+1}^{(2)}$
under $L^2$-dominated staleness (`IsL2DominatedStaleness`, Assumption 5), Algorithm 1 with
$\alpha_n = \frac{1}{mN}(n+1)^{-1/2-\epsilon_1}$, $\beta_n = \frac{1}{mN}(n+1)^{-\epsilon_2}$,
and $\lambda_n = \lambda (n+1)^{-1/2}$ ($0 < \epsilon_2 < \epsilon_1 < 1/2$, $\lambda > 0$)
achieves the faster ergodic convergence rate $\mathcal{O}(m^{3/2} N (n+1)^{-1/2 + \epsilon_1})$. -/
theorem zerothOrder_coupled_ergodic_convergence_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    {A_adv : Finset (Fin N)} (hrob : SatisfiesDirectionalRobustness A A_adv)
    {ε₁ ε₂ lam : ℝ} (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ε₁) (hε₁ : ε₁ < 1 / 2) (hlam : 0 < lam)
    (hFG : ∀ n, ℱ n ≤ 𝒢 n) (hGF : ∀ n, 𝒢 n ≤ ℱ (n + 1))
    (α_alg β_alg lam_seq : ℕ → ℝ)
    (hα_alg : ∀ k, α_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-((1 : ℝ) / 2 + ε₁)))
    (hβ_alg : ∀ k, β_alg k = (1 / ((m : ℝ) * (N : ℝ))) * ((k : ℝ) + 1) ^ (-ε₂))
    (hlam_seq : ∀ k, lam_seq k = lam * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
    (l : ℕ → Ω → Fin N) (i : ℕ → Ω → Fin m) (hunif : HasUniformArrival μ 𝒢 l i)
    (hl_meas : ∀ n, Measurable[ℱ (n + 1)] (l n))
    (hi_meas : ∀ n, Measurable[ℱ (n + 1)] (i n))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (y : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (τ_w : ℕ → Ω → Fin N → ℕ) {τ : Ω → ℕ}
    (ζ : ℕ → Ω → Fin N → Fin m → ℝ)
    (Y_adv : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin m))
    {K : ℝ} (hK : 0 < K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hy₀_meas : ∀ w, StronglyMeasurable[ℱ 0] (fun ω ↦ y 0 ω w))
    (hx₀_L2 : MemLp (x 0) 2 μ)
    (hy₀_L2 : ∀ w ∈ A_advᶜ, MemLp (fun ω ↦ y 0 ω w) 2 μ)
    (hτ_adp : ∀ w, StronglyAdapted ℱ (fun n ω ↦ τ_w n ω w))
    (hτ_le : ∀ n ω w, τ_w n ω w ≤ n)
    (hτ : IsL2DominatedStaleness μ τ_w τ)
    (hζ_meas : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ n ω w j))
    (hζ_L2 : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, MemLp (fun ω ↦ ζ n ω w j) 2 μ)
    (hζ_mean : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ ζ n ω w j | ℱ n] =ᵐ[μ] 0)
    (hζ_var : ∀ n, ∀ w ∈ A_advᶜ, ∀ j, μ[fun ω ↦ (ζ n ω w j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K)
    (hYadv_meas : ∀ n, ∀ w ∈ A_adv, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y_adv n ω w))
    (hstepX : ∀ n ω, x (n + 1) ω =
      farSignStepX A {l n ω} (fun _ ↦ {i n ω}) (α_alg n) (x n ω) (y n ω))
    (hstepY : ∀ n ω w, y (n + 1) ω w =
      farSignStepY {l n ω} (fun _ ↦ {i n ω}) (β_alg n) (y n ω)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam_seq n)
          (ζ n ω) (ζ n ω) (Y_adv n ω)) w) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, α_alg k * ∫ ω, l1Norm (gradf (x k ω)) ∂μ) /
          stepPartialSum α_alg n ≤
        C * (m : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) * ((n : ℝ) + 1) ^ (-1 / 2 + ε₁) := by
  let a : ℝ := (1 : ℝ) / 2 + ε₁
  let b : ℝ := ε₂
  let p : ℝ := (1 : ℝ) / 2
  let γ : ℝ := 1
  have hlam_pos : ∀ k, 0 < lam_seq k := fun k ↦ by
    rw [hlam_seq k]; exact mul_pos hlam (Real.rpow_pos_of_pos (by positivity) _)
  have hp0 := IsTwoTimescaleDriftProcess.ofZerothOrderCoupled hf hA A_adv hFG hGF α_alg β_alg
    lam_seq hlam_pos l i hunif hl_meas hi_meas x y τ_w ζ Y_adv hK hx₀_meas hy₀_meas hx₀_L2 hy₀_L2
    hτ_adp hτ_le hζ_meas hζ_L2 hζ_mean hζ_var hYadv_meas hstepX hstepY
  rw [div_mN_schedule_eq m N a α_alg hα_alg, div_mN_schedule_eq m N b β_alg hβ_alg,
    lam_schedule_eq lam_seq hlam_seq] at hp0
  obtain ⟨hb0, hba, ha1, _, _, _, _, _, h1a', _, _⟩ :=
    zerothOrder_coupled_rate_exponents hε₂ hε₂₁ hε₁
  have hγ_active : ∀ (C_D : ℝ), 0 < C_D → ∀ j : Fin 5,
      isActiveTrackingIndex (Real.sqrt m * L * A_bar ^ 2) 0 0
        (2 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4) ((m : ℝ) * (N : ℝ) * A_bar) L A_bar
        C_D (∫ ω, (τ ω : ℝ) ^ 2 ∂μ) (1 / ((m : ℝ) * (N : ℝ)) ^ 2)
        (1 / ((m : ℝ) * (N : ℝ)) ^ 2) lam j →
        γ ≤ trackingExponent a b p j - b := by
    intro C_D _ j hj
    fin_cases j
    · rw [isActiveTrackingIndex_iff] at hj
      change 0 < trackingConstant _ _ _ _ _ _ _ _ _ _ _ _ 0 at hj
      rw [trackingConstant_zero] at hj; simp at hj
    · change γ ≤ trackingExponent a b p 1 - b
      rw [trackingExponent_one]; dsimp only [γ, p]; linarith
    · change γ ≤ trackingExponent a b p 2 - b
      rw [trackingExponent_two]; dsimp only [γ, a, b]; linarith
    · rw [isActiveTrackingIndex_iff] at hj
      change 0 < trackingConstant _ _ _ _ _ _ _ _ _ _ _ _ 3 at hj
      rw [trackingConstant_three] at hj; simp at hj
    · change γ ≤ trackingExponent a b p 4 - b
      rw [trackingExponent_four]; dsimp only [γ, a, b]; linarith
  have hs_eq := neg_min_eq_of_le γ (by dsimp only [a]; linarith) (by dsimp only [γ, a]; linarith)
    (by rw [h1a']; ring : -(1 - a) = -1 / 2 + ε₁)
  exact ergodic_rate_from_driftProcess hf hA hrob hunif.m_pos hunif.N_pos (hb0.trans hba) ha1
    hb0 (hba.trans ha1) (by norm_num [γ]) (by linarith) (by linarith) (by linarith)
    hs_eq hα_alg hp0 hx₀_L2 hy₀_L2 hτ hγ_active

end Papers.arxiv_2605_09337
