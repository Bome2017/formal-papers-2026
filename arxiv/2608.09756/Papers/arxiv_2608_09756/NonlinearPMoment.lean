module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Papers.arxiv_2608_09756.NonlinearLyapunov

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Nonlinear $p$-Moment Lyapunov Bounds and Conditional Tower Factorization

Complete formalization under standard Lean axioms of the conditional tower factorization and
two-sided $p$-moment ($p \in (0, 1)$) discrete Lyapunov exponent estimates (`Thm4`) of Hue, Tang,
and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.integrable_abs_nonlinearMilsteinGrid_rpow`: $L^p$ integrability of
  the nonlinear Milstein trajectory for $p \in [0, 1]$.
* `Papers.arxiv_2608_09756.condExp_abs_nonlinearMilsteinGrid_rpow_succ` and
  `Papers.arxiv_2608_09756.integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds`: one-step
  $\mathcal{G}_k$-conditional expectation identity for $|X_h(t_{k+1})|^p$ and iterated conditional
  tower product sandwich $|x_0|^p \prod L_k \le \mathbb{E}|X_h(t_n)|^p \le |x_0|^p \prod U_k$.
* `Papers.arxiv_2608_09756.thm4_nonlinear_pmoment_lyapunov_bounds`: two-sided $p$-moment
  ($p \in (0, 1)$) discrete Lyapunov exponent bounds (`Thm4`) with explicit positivity of all
  logarithmic arguments and denominators.

## Source correspondence

* `\label{Thm4}` (`HTT_ArXiv.tex`, lines 359–374, 1621–1787):
  `integrable_abs_nonlinearMilsteinGrid_rpow`,
  `condExp_abs_nonlinearMilsteinGrid_rpow_succ`,
  `integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds`,
  `thm4_nonlinear_pmoment_lyapunov_bounds`.

## Formalization Notes

* Under two-sided `\eqref{lowerbound_a}` (`SatisfiesDriftBound`), `\eqref{finiteness_a}`
  (`HasFiniteDriftLyapunov`) holds automatically (`SatisfiesDriftBound.hasFiniteDriftLyapunov`).
* In Section 4 (`HTT_ArXiv.tex`, lines 1624–1627), the proof writes
  $\mathbb{E}|X_h(t_n)|^p = |x_0|^p \prod_{k=0}^{n-1} \mathbb{E}[((1+\Delta A_k)^2 +
  \mathcal{N}_k)^{p/2}]$. Because $\mathcal{N}_k$ depends on $X_h(t_k)$, unconditional product
  factorization fails on filtered Brownian space (`NonlinearBenchmarks.lean`), whereas iterated
  conditioning on $\mathcal{G}_k = \mathcal{F}_{kh}$
  (`integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds`) establishes `\label{Thm4}` unchanged.
  See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Conditional Tower Factorization for $|X_h(t_n)|^p$ -/

section ConditionalTower

private lemma step_rpow_envelope_of_bounds {A w h f_high M₂ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hBA : 0 ≤ A) (hf_nn : 0 ≤ f_high) (hM2_nn : 0 ≤ M₂)
    {a_k g1 g2 : ℝ} (ha_k : |a_k| ≤ A) (hg1 : 0 ≤ g1 ∧ g1 ≤ f_high)
    (hg2 : 0 ≤ g2 ∧ g2 ≤ M₂) :
    |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))| ^ p ≤
      2 * (1 + A + f_high + M₂) * (1 + w ^ 2) := by
  let C : ℝ := 1 + A + f_high + M₂
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hw_le : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (|w| - 1), sq_abs w]
  have h1 : |g1 * w| ≤ f_high * (1 + w ^ 2) := by
    rw [abs_mul, abs_of_nonneg hg1.1]
    exact mul_le_mul hg1.2 hw_le (abs_nonneg w) hf_nn
  have h2 : |(1 / 2 : ℝ) * g2 * (w ^ 2 - h)| ≤ M₂ * (1 + w ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hg2.1]
    have hw2h : |w ^ 2 - h| ≤ w ^ 2 + 1 := by
      calc |w ^ 2 - h| ≤ |w ^ 2| + |h| := abs_sub _ _
        _ = w ^ 2 + h := by rw [abs_of_nonneg (sq_nonneg w), abs_of_nonneg hh0]
        _ ≤ w ^ 2 + 1 := by linarith
    nlinarith [hg2.2, sq_nonneg w]
  have h1w2 : 1 ≤ 1 + w ^ 2 := by linarith [sq_nonneg w]
  have hlin : |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))| ≤ C * (1 + w ^ 2) := by
    calc |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))|
        ≤ |a_k| + |g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h)| := abs_add_le _ _
      _ ≤ A + (|g1 * w| + |(1 / 2 : ℝ) * g2 * (w ^ 2 - h)|) :=
          add_le_add ha_k (abs_add_le _ _)
      _ ≤ A * (1 + w ^ 2) + (f_high * (1 + w ^ 2) + M₂ * (1 + w ^ 2)) := by
          nlinarith [mul_le_mul_of_nonneg_left h1w2 hBA]
      _ ≤ C * (1 + w ^ 2) := by dsimp only [C]; nlinarith [sq_nonneg w]
  have hr : |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))| ^ p ≤
      1 + |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))| := by
    set u := |a_k + (g1 * w + (1 / 2 : ℝ) * g2 * (w ^ 2 - h))|
    have hu_nn : 0 ≤ u := abs_nonneg _
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [Real.rpow_le_one hu_nn hu1 hp₀]
    · exact (Real.rpow_le_rpow_of_exponent_le hu1.le hp₁).trans (by rw [Real.rpow_one]; linarith)
  have hC1 : 1 ≤ C * (1 + w ^ 2) := by nlinarith
  linarith

/-- Integrability of $|X_h(t_n)|^p$ for all $p \in [0, 1]$, $h \in (0, \min(h_0, 1)]$, and
$n \in \mathbb{N}$ under `SatisfiesDriftBound` and `SatisfiesAssumptionF`. -/
theorem integrable_abs_nonlinearMilsteinGrid_rpow {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) (x₀ : ℝ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hh_h0 : h ∈ Set.Ioo 0 h₀) (n : ℕ) :
    Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := gridFiltration ℱ h hh0
  let B_A := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  let M₂ := nonlinearM2 f_high g_high
  let C₂ := 2 * (1 + B_A + f_high + M₂)
  induction n with
  | zero =>
    simp only [nonlinearMilsteinGrid_zero]
    exact integrable_const _
  | succ k ih =>
    have hX_meas : Measurable[𝒢 k]
        (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p) :=
      ((stronglyMeasurable_nonlinearMilsteinGrid hW a hf.measurable x₀ hh0 k).norm.measurable
        ).pow_const p
    have hdW_ind := (stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh0 k).2
    have hX_ind : (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p) ⟂ᵢ[P]
        (fun ω ↦ C₂ * (1 + brownianIncrement W h k ω ^ 2)) := by
      change Indep _ _ P
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hdW_ind.symm ?_)
        hX_meas.comap_le
      have hcomp : (fun ω ↦ C₂ * (1 + brownianIncrement W h k ω ^ 2)) =
          (fun x : ℝ ↦ C₂ * (1 + x ^ 2)) ∘ brownianIncrement W h k := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (by fun_prop : Measurable fun x : ℝ ↦ C₂ * (1 + x ^ 2)).comap_le
    have hW2_int : Integrable (fun ω ↦ C₂ * (1 + brownianIncrement W h k ω ^ 2)) P :=
      ((integrable_const (1 : ℝ)).add
        (integrable_brownianIncrement_pow hW.toIsPreBrownianReal hh0 k 2)).const_mul C₂
    have hprod_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
        (C₂ * (1 + brownianIncrement W h k ω ^ 2))) P :=
      hX_ind.integrable_mul ih hW2_int
    have hX1_sm : AEStronglyMeasurable
        (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p) P :=
      ((((stronglyMeasurable_nonlinearMilsteinGrid hW a hf.measurable x₀ hh0 (k + 1)).mono
        (𝒢.le (k + 1))).norm.measurable).pow_const p).aestronglyMeasurable
    refine hprod_int.mono' hX1_sm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    set x := nonlinearMilsteinGrid a f x₀ W h k ω
    set w := brownianIncrement W h k ω
    have hA_b := ha.2.2.2 h hh_h0 k
    have hA_abs : |1 + driftIncrement a h k| ≤ B_A := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (1 + γ_low), le_max_left |1 + γ_low| |1 + γ_high|, hA_b.1],
        by linarith [le_abs_self (1 + γ_high), le_max_right |1 + γ_low| |1 + γ_high|, hA_b.2]⟩
    rcases eq_or_ne x 0 with hx0 | hx
    · have hf0 : f (gridTime h k) 0 = 0 := hf.f_zero (gridTime h k)
      have hx1_0 : nonlinearMilsteinGrid a f x₀ W h (k + 1) ω = 0 := by
        rw [nonlinearMilsteinGrid_succ]
        change x + driftIncrement a h k * x + f (gridTime h k) x * w +
          (1 / 2 : ℝ) * f (gridTime h k) x * deriv (f (gridTime h k)) x * (w ^ 2 - h) = 0
        rw [hx0, hf0]; ring
      have hC₂_pos : 0 < C₂ := by
        dsimp only [C₂]
        linarith [hBA_nn, hf.f_high_pos, hf.nonlinearM2_pos]
      rcases hp₀.eq_or_lt with rfl | hp_pos
      · rw [Real.rpow_zero, Real.rpow_zero, one_mul]
        dsimp only [C₂]
        nlinarith [hBA_nn, hf.f_high_pos, hf.nonlinearM2_pos, sq_nonneg w]
      · rw [hx1_0, hx0, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    · have hsucc := nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero a f x₀ W h k hx
      rw [hsucc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg x) p)
      have hg := gamma1_and_gamma2_nonneg_le a hf x₀ W h k ω
      have hsf_eq : nonlinearStepFactor a f x₀ W h k ω =
          (1 + driftIncrement a h k) +
            (gamma1 a f x₀ W h k ω * w + (1 / 2 : ℝ) * gamma2 a f x₀ W h k ω * (w ^ 2 - h)) := by
        simp only [nonlinearStepFactor_apply, nonlinearY_apply, w]; ring
      rw [hsf_eq]
      exact step_rpow_envelope_of_bounds hp₀ hp₁ hh0 hh1 hBA_nn hf.f_high_pos.le
        hf.nonlinearM2_pos.le hA_abs hg.1 hg.2

/-- **One-step conditional tower identity** for $|X_h(t_{k+1})|^p$ along $\mathcal{G}_k =
\mathcal{F}_{kh}$: on every step with $X_h(t_k) \neq 0$ a.s. (and in particular whenever
$0 < h < \min(h_0, h_\ddagger)$), $\mathbb{E}[|X_h(t_{k+1})|^p \mid \mathcal{G}_k] =
|X_h(t_k)|^p \mathbb{E}[((1 + \Delta A_k)^2 + \mathcal{N}_k)^{p/2} \mid \mathcal{G}_k]$ almost
surely, and both integrate cleanly against $\mathcal{N}(0, h)$. -/
theorem condExp_abs_nonlinearMilsteinGrid_rpow_succ {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hh_h0 : h ∈ Set.Ioo 0 h₀) (k : ℕ) :
    let 𝒢 := gridFiltration ℱ h hh0
    let stepRpow := fun ω ↦ ((1 + driftIncrement a h k) ^ 2 +
      nonlinearN a f x₀ W h k ω) ^ (p / 2)
    Integrable stepRpow P ∧
      P[stepRpow | 𝒢 k] =ᵐ[P]
        (fun ω ↦ ∫ w, ((1 + driftIncrement a h k) ^ 2 +
          nonlinearStepPerturb (1 + driftIncrement a h k) h
            ((gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω), w)) ^ (p / 2)
          ∂gaussianReal 0 (Real.toNNReal h)) ∧
      P[fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p | 𝒢 k] =ᵐ[P]
        fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p * P[stepRpow | 𝒢 k] ω := by
  dsimp only
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := gridFiltration ℱ h hh0
  let B_A := max |1 + γ_low| |1 + γ_high|
  have hBA_nn : 0 ≤ B_A := (abs_nonneg _).trans (le_max_left _ _)
  let M₂ := nonlinearM2 f_high g_high
  let A := 1 + driftIncrement a h k
  have hA_b := ha.2.2.2 h hh_h0 k
  have hA_abs : |A| ≤ B_A := by
    dsimp only [A, B_A]; rw [abs_le]
    exact ⟨by linarith [neg_abs_le (1 + γ_low), le_max_left |1 + γ_low| |1 + γ_high|, hA_b.1],
      by linarith [le_abs_self (1 + γ_high), le_max_right |1 + γ_low| |1 + γ_high|, hA_b.2]⟩
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ (A ^ 2 + nonlinearStepPerturb A h q) ^ (p / 2)
  have hΦ_meas : Measurable Φ :=
    ((measurable_const.add (measurable_nonlinearStepPerturb A h)).pow_const (p / 2))
  let C₂ := 2 * (1 + B_A + f_high + M₂)
  have hΦ_eq_abs : ∀ q : (ℝ × ℝ) × ℝ,
      |A + nonlinearStepNoise h q| ^ p = (A ^ 2 + nonlinearStepPerturb A h q) ^ (p / 2) :=
    fun q ↦ by
      have hsq : A ^ 2 + nonlinearStepPerturb A h q = (A + nonlinearStepNoise h q) ^ 2 := by
        simp only [nonlinearStepPerturb_def]; ring
      rw [hsq, ← sq_abs (A + nonlinearStepNoise h q),
        ← Real.rpow_natCast |A + nonlinearStepNoise h q| 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * (p / 2) = p by ring]
  have hΦ_growth : ∀ (u : ℝ × ℝ) (w : ℝ), (0 ≤ u.1 ∧ u.1 ≤ f_high) → (0 ≤ u.2 ∧ u.2 ≤ M₂) →
      |Φ (u, w)| ≤ C₂ * (1 + |w| ^ 2) := fun u w hu1 hu2 ↦ by
    dsimp only [Φ]
    rw [← hΦ_eq_abs (u, w), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), sq_abs]
    exact step_rpow_envelope_of_bounds hp₀.le hp₁.le hh0 hh1 hBA_nn hf.f_high_pos.le
      hf.nonlinearM2_pos.le hA_abs hu1 hu2
  let U : Ω → ℝ × ℝ := fun ω ↦ (gamma1 a f x₀ W h k ω, gamma2 a f x₀ W h k ω)
  obtain ⟨hg1_sm, hg2_sm⟩ := stronglyMeasurable_gamma1_and_gamma2 hW a hf.measurable x₀ hh0 k
  have hU_meas : Measurable[𝒢 k] U := hg1_sm.measurable.prodMk hg2_sm.measurable
  have hU_bdd : ∀ ω, (0 ≤ (U ω).1 ∧ (U ω).1 ≤ f_high) ∧ (0 ≤ (U ω).2 ∧ (U ω).2 ≤ M₂) :=
    gamma1_and_gamma2_nonneg_le a hf x₀ W h k
  obtain ⟨hL2, hce⟩ := condExp_comp_gammaPair_ae_eq_integral_gaussianReal hW hh0 k hU_meas
    hU_bdd hΦ_meas hΦ_growth
  have heq_step : (fun ω ↦ Φ (U ω, brownianIncrement W h k ω)) =
      fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) := by
    ext ω; dsimp only [Φ, U, A]; rw [nonlinearStepPerturb_apply]
  rw [heq_step] at hL2 hce
  have hint_step : Integrable
      (fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2)) P :=
    hL2.integrable one_le_two
  have hX_sm : StronglyMeasurable[𝒢 k]
      (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p) :=
    (((stronglyMeasurable_nonlinearMilsteinGrid hW a hf.measurable x₀ hh0 k).norm.measurable
      ).pow_const p).stronglyMeasurable
  have hX_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p) P :=
    integrable_abs_nonlinearMilsteinGrid_rpow hW ha hf x₀ hp₀.le hp₁.le hh0 hh1 hh_h0 k
  have hX1_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p) P :=
    integrable_abs_nonlinearMilsteinGrid_rpow hW ha hf x₀ hp₀.le hp₁.le hh0 hh1 hh_h0 (k + 1)
  have hprod_ae : (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p) =ᵐ[P]
      (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
        ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2)) := by
    filter_upwards [ae_nonlinearMilsteinGrid_ne_zero hW a hf hx₀ hh0 k] with ω hx
    rw [nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero a f x₀ W h k hx,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ← nonlinearStepFactor_sq, ← sq_abs (nonlinearStepFactor a f x₀ W h k ω),
      ← Real.rpow_natCast |nonlinearStepFactor a f x₀ W h k ω| 2,
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2) = p by ring]
  have hprod_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
      ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2)) P :=
    hX1_int.congr hprod_ae
  have hpull := condExp_mul_of_stronglyMeasurable_left hX_sm hprod_int hint_step
  have hcongr := condExp_congr_ae (m := 𝒢 k) hprod_ae
  exact ⟨hint_step, hce, hcongr.trans hpull⟩

/-- **Iterated conditional tower product sandwich** for $\mathbb{E}|X_h(t_n)|^p$: whenever
deterministic nonnegative sequences `L k` and `U k` satisfy
`L k ≤ᵐ[P] P[stepRpow k | 𝒢 k]` and `P[stepRpow k | 𝒢 k] ≤ᵐ[P] U k`, we obtain
$|x_0|^p \prod_{k=0}^{n-1} L_k \le \mathbb{E}|X_h(t_n)|^p \le |x_0|^p \prod_{k=0}^{n-1} U_k$
for every $n \in \mathbb{N}$. -/
theorem integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hh_h0 : h ∈ Set.Ioo 0 h₀) {L U : ℕ → ℝ} (hL_nn : ∀ k, 0 ≤ L k)
    (hL_ae : ∀ k, (fun _ ↦ L k) ≤ᵐ[P]
      P[fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) |
        gridFiltration ℱ h hh0 k])
    (hU_ae : ∀ k,
      P[fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) |
        gridFiltration ℱ h hh0 k] ≤ᵐ[P] fun _ ↦ U k)
    (n : ℕ) :
    |x₀| ^ p * (∏ k ∈ Finset.range n, L k) ≤
        ∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P ∧
      ∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P ≤
        |x₀| ^ p * (∏ k ∈ Finset.range n, U k) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := gridFiltration ℱ h hh0
  induction n with
  | zero =>
    simp only [nonlinearMilsteinGrid_zero, Finset.range_zero, Finset.prod_empty, mul_one,
      integral_const, probReal_univ, one_smul]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hint_step, _, hce_succ⟩ :=
      condExp_abs_nonlinearMilsteinGrid_rpow_succ hW ha hf hx₀ hp₀ hp₁ hh0 hh1 hh_h0 k
    have hXk_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p) P :=
      integrable_abs_nonlinearMilsteinGrid_rpow hW ha hf x₀ hp₀.le hp₁.le hh0 hh1 hh_h0 k
    have hprod_int : Integrable (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
        P[fun ω' ↦ ((1 + driftIncrement a h k) ^ 2 +
          nonlinearN a f x₀ W h k ω') ^ (p / 2) | 𝒢 k] ω) P :=
      (integrable_condExp (μ := P) (m := 𝒢 k)
        (f := fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p)).congr hce_succ
    have htower : ∫ ω, |nonlinearMilsteinGrid a f x₀ W h (k + 1) ω| ^ p ∂P =
        ∫ ω, |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
          P[fun ω' ↦ ((1 + driftIncrement a h k) ^ 2 +
            nonlinearN a f x₀ W h k ω') ^ (p / 2) | 𝒢 k] ω ∂P := by
      rw [← integral_condExp (𝒢.le k)]
      exact integral_congr_ae hce_succ
    rw [htower, Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ← mul_assoc]
    have hlow_ae : (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p * L k) ≤ᵐ[P]
        fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
          P[fun ω' ↦ ((1 + driftIncrement a h k) ^ 2 +
            nonlinearN a f x₀ W h k ω') ^ (p / 2) | 𝒢 k] ω := by
      filter_upwards [hL_ae k] with ω hω
      exact mul_le_mul_of_nonneg_left hω (Real.rpow_nonneg (abs_nonneg _) _)
    have hup_ae : (fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p *
          P[fun ω' ↦ ((1 + driftIncrement a h k) ^ 2 +
            nonlinearN a f x₀ W h k ω') ^ (p / 2) | 𝒢 k] ω) ≤ᵐ[P]
        fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h k ω| ^ p * U k := by
      filter_upwards [hU_ae k] with ω hω
      exact mul_le_mul_of_nonneg_left hω (Real.rpow_nonneg (abs_nonneg _) _)
    have hlow_int := integral_mono_ae (hXk_int.mul_const (L k)) hprod_int hlow_ae
    have hup_int := integral_mono_ae hprod_int (hXk_int.mul_const (U k)) hup_ae
    rw [integral_mul_const] at hlow_int hup_int
    exact ⟨(mul_le_mul_of_nonneg_right ih.1 (hL_nn k)).trans hlow_int,
      hup_int.trans (mul_le_mul_of_nonneg_right ih.2 (by
        have hLU : L k ≤ U k := by
          obtain ⟨ω, hω1, hω2⟩ := ((hL_ae k).and (hU_ae k)).exists
          exact hω1.trans hω2
        exact (hL_nn k).trans hLU))⟩

end ConditionalTower

/-! ### 2. Two-Sided $p$-Moment Lyapunov Bounds (`Thm4`) -/

section NonlinearPMomentTheorem

private lemma pmoment_rho_and_den_bounds {γ_low p h A coef_up coef_low C_in D_in : ℝ}
    (hγ1_pos : 0 < 1 + γ_low) (hp : p ∈ Set.Ioo 0 1) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hCin_nn : 0 ≤ C_in) (hDin_nn : 0 ≤ D_in) (hA_ge : 1 + γ_low ≤ A)
    (hpb : h * ((p / 2) * (|coef_up| + |coef_low| + 1) / (1 + γ_low) ^ (2 - p) +
        (D_in + 1) / (1 + γ_low) ^ (3 - p)) < (1 + γ_low) ^ p / 4) :
    let ρ_up := A ^ p + (p / 2) * coef_up * h / A ^ (2 - p) + C_in * h ^ 2
    let ρ_low := A ^ p + (p / 2) * coef_low * h / A ^ (2 - p) -
      D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p)
    let den_up := 2 * A ^ 2 + p * coef_up * h + 2 * A ^ (2 - p) * C_in * h ^ 2
    let den_low := 2 * A ^ 3 + p * A * coef_low * h - 2 * D_in * h ^ (3 / 2 : ℝ)
    (1 + γ_low) ^ p / 2 ≤ ρ_up ∧ (1 + γ_low) ^ p / 2 ≤ ρ_low ∧
      den_up = 2 * A ^ (2 - p) * ρ_up ∧ den_low = 2 * A ^ (3 - p) * ρ_low ∧ 0 < den_low := by
  have hh0 : 0 ≤ h := hh_pos.le
  have hp_pos : 0 < p := hp.1
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  have hAp_ge : (1 + γ_low) ^ p ≤ A ^ p := Real.rpow_le_rpow hγ1_pos.le hA_ge hp.1.le
  have hA2p_inv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
    (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p))
  have hA3p_inv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
    (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 3 - p))
  have hh32_le_h : h ^ (3 / 2 : ℝ) ≤ h := by
    nth_rw 2 [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have ht_up : |(p / 2) * coef_up * h / A ^ (2 - p)| ≤
      (p / 2) * (|coef_up| + |coef_low| + 1) / (1 + γ_low) ^ (2 - p) * h := by
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hA_pos _), abs_mul, abs_mul,
      abs_of_pos (by linarith [hp.1] : 0 < p / 2), abs_of_pos hh_pos]
    have hcu : |coef_up| ≤ |coef_up| + |coef_low| + 1 := by linarith [abs_nonneg coef_low]
    refine (div_eq_mul_one_div _ _).trans_le ((mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcu (by linarith [hp.1])) hh0) hA2p_inv
      (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
      (by positivity)).trans_eq (by ring))
  have ht_low : |(p / 2) * coef_low * h / A ^ (2 - p)| ≤
      (p / 2) * (|coef_up| + |coef_low| + 1) / (1 + γ_low) ^ (2 - p) * h := by
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hA_pos _), abs_mul, abs_mul,
      abs_of_pos (by linarith [hp.1] : 0 < p / 2), abs_of_pos hh_pos]
    have hcl : |coef_low| ≤ |coef_up| + |coef_low| + 1 := by linarith [abs_nonneg coef_up]
    refine (div_eq_mul_one_div _ _).trans_le ((mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcl (by linarith [hp.1])) hh0) hA2p_inv
      (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
      (by positivity)).trans_eq (by ring))
  have ht_din : D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) ≤
      (D_in + 1) / (1 + γ_low) ^ (3 - p) * h :=
    (div_eq_mul_one_div _ _).trans_le ((mul_le_mul
      (mul_le_mul (by linarith : D_in ≤ D_in + 1) hh32_le_h (Real.rpow_nonneg hh0 _)
        (by linarith)) hA3p_inv
      (div_nonneg zero_le_one (Real.rpow_nonneg hA_pos.le _))
      (by positivity)).trans_eq (by ring))
  have hCin_h2 : 0 ≤ C_in * h ^ 2 := mul_nonneg hCin_nn (sq_nonneg h)
  have hpb' : (p / 2) * (|coef_up| + |coef_low| + 1) / (1 + γ_low) ^ (2 - p) * h +
      (D_in + 1) / (1 + γ_low) ^ (3 - p) * h < (1 + γ_low) ^ p / 4 := by linarith
  have hup_ge : (1 + γ_low) ^ p / 2 ≤
      A ^ p + (p / 2) * coef_up * h / A ^ (2 - p) + C_in * h ^ 2 := by
    have := (abs_le.mp ht_up).1
    have hpos_d : 0 < (D_in + 1) / (1 + γ_low) ^ (3 - p) * h := by positivity
    linarith [Real.rpow_pos_of_pos hγ1_pos p]
  have hlow_ge : (1 + γ_low) ^ p / 2 ≤
      A ^ p + (p / 2) * coef_low * h / A ^ (2 - p) - D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by
    have := (abs_le.mp ht_low).1
    linarith [Real.rpow_pos_of_pos hγ1_pos p]
  have hA2p_p : A ^ (2 - p) * A ^ p = A ^ 2 := by
    rw [← Real.rpow_add hA_pos, show 2 - p + p = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hA3p_p : A ^ (3 - p) * A ^ p = A ^ 3 := by
    rw [← Real.rpow_add hA_pos, show 3 - p + p = ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hA3p_2p : A ^ (3 - p) / A ^ (2 - p) = A := by
    rw [← Real.rpow_sub hA_pos, show 3 - p - (2 - p) = 1 by ring, Real.rpow_one]
  have hne2p := (Real.rpow_pos_of_pos hA_pos (2 - p)).ne'
  have hne3p := (Real.rpow_pos_of_pos hA_pos (3 - p)).ne'
  have hden_up_eq : 2 * A ^ 2 + p * coef_up * h + 2 * A ^ (2 - p) * C_in * h ^ 2 =
      2 * A ^ (2 - p) * (A ^ p + (p / 2) * coef_up * h / A ^ (2 - p) + C_in * h ^ 2) := by
    have hmid : 2 * A ^ (2 - p) * ((p / 2) * coef_up * h / A ^ (2 - p)) = p * coef_up * h := by
      field_simp [hne2p]
    rw [← hA2p_p]; linear_combination -hmid
  have hden_low_eq : 2 * A ^ 3 + p * A * coef_low * h - 2 * D_in * h ^ (3 / 2 : ℝ) =
      2 * A ^ (3 - p) * (A ^ p + (p / 2) * coef_low * h / A ^ (2 - p) -
        D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p)) := by
    have h1 : 2 * A ^ (3 - p) * ((p / 2) * coef_low * h / A ^ (2 - p)) = p * A * coef_low * h := by
      calc 2 * A ^ (3 - p) * ((p / 2) * coef_low * h / A ^ (2 - p))
          = p * (A ^ (3 - p) / A ^ (2 - p)) * coef_low * h := by ring
        _ = p * A * coef_low * h := by rw [hA3p_2p]
    have h2 : 2 * A ^ (3 - p) * (D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p)) =
        2 * D_in * h ^ (3 / 2 : ℝ) := by field_simp [hne3p]
    rw [← hA3p_p]; linear_combination -h1 + h2
  exact ⟨hup_ge, hlow_ge, hden_up_eq, hden_low_eq, hden_low_eq ▸ mul_pos
    (mul_pos two_pos (Real.rpow_pos_of_pos hA_pos _))
    ((div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le hlow_ge)⟩

private lemma pmoment_log_step_bounds {γ_low p h A f_low f_high ρ_up ρ_low den_up den_low : ℝ}
    (hγ1_pos : 0 < 1 + γ_low) (hp : p ∈ Set.Ioo 0 1) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hA_ge : 1 + γ_low ≤ A) (hρu_ge : (1 + γ_low) ^ p / 2 ≤ ρ_up)
    (hρl_ge : (1 + γ_low) ^ p / 2 ≤ ρ_low) (hden_u : den_up = 2 * A ^ (2 - p) * ρ_up)
    (hden_l : den_low = 2 * A ^ (3 - p) * ρ_low) :
    let K_rat := p * (1 - p) * f_high ^ 2 / (1 + γ_low) ^ 2
    let D_out := K_rat ^ 2 / 2 + K_rat ^ 4 / 4
    let xk_up := p * (1 - p) / 2 * f_low ^ 2 * h / A ^ (2 - p)
    let xk_low := p * (1 - p) / 2 * f_high ^ 2 * h / A ^ (2 - p)
    (1 / h) * Real.log (ρ_up + xk_up) ≤
        (1 / h) * Real.log ρ_up + (p * (1 - p) * f_low ^ 2) / den_up ∧
      (1 / h) * Real.log ρ_low + (p * (1 - p) * A * f_high ^ 2) / den_low - D_out * h ≤
        (1 / h) * Real.log (ρ_low + xk_low) := by
  dsimp only
  have hh0 : 0 ≤ h := hh_pos.le
  have hp_pos : 0 < p := hp.1
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  have hp1_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  let K_rat := p * (1 - p) * f_high ^ 2 / (1 + γ_low) ^ 2
  let D_out := K_rat ^ 2 / 2 + K_rat ^ 4 / 4
  let xk_up := p * (1 - p) / 2 * f_low ^ 2 * h / A ^ (2 - p)
  let xk_low := p * (1 - p) / 2 * f_high ^ 2 * h / A ^ (2 - p)
  have hxu_nn : 0 ≤ xk_up := by dsimp only [xk_up]; positivity
  have hxl_nn : 0 ≤ xk_low := by dsimp only [xk_low]; positivity
  have hρu_pos : 0 < ρ_up := (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le hρu_ge
  have hρl_pos : 0 < ρ_low := (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le hρl_ge
  refine ⟨?_, ?_⟩
  · have h1 : ρ_up + xk_up = ρ_up * (1 + xk_up / ρ_up) := by field_simp [hρu_pos.ne']
    have hpos1 : 0 < 1 + xk_up / ρ_up := by positivity
    have hlog_up : Real.log (ρ_up + xk_up) ≤ Real.log ρ_up + xk_up / ρ_up := by
      rw [h1, Real.log_mul hρu_pos.ne' hpos1.ne']; linarith [Real.log_le_sub_one_of_pos hpos1]
    refine (mul_le_mul_of_nonneg_left hlog_up (one_div_nonneg.mpr hh0)).trans_eq ?_
    have hxk_rw : (1 / h) * (xk_up / ρ_up) = (p * (1 - p) * f_low ^ 2) / den_up := by
      rw [hden_u]; dsimp only [xk_up]
      field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hA_pos (2 - p)).ne', hρu_pos.ne']
    rw [mul_add, hxk_rw]
  · have htay := logTaylorWeakLow_le_logShifted hρl_pos (by norm_num : (1 : ℝ) < 2)
      (by linarith : -((2 : ℝ) - 1) / 2 * ρ_low < xk_low)
    rw [logTaylorWeakLow_of_nonneg 2 ρ_low hxl_nn, logShifted_apply] at htay
    have hlog_low : Real.log ρ_low + xk_low / ρ_low -
        ((xk_low / ρ_low) ^ 2 / 2 + (xk_low / ρ_low) ^ 4 / 4) ≤ Real.log (ρ_low + xk_low) := by
      linarith [show xk_low ^ 2 / (2 * ρ_low ^ 2) + xk_low ^ 4 / (4 * ρ_low ^ 4) =
        (xk_low / ρ_low) ^ 2 / 2 + (xk_low / ρ_low) ^ 4 / 4 by field_simp [hρl_pos.ne']]
    have hnum_nn : 0 ≤ p * (1 - p) / 2 * f_high ^ 2 * h :=
      mul_nonneg (mul_nonneg (div_nonneg hp1_nn zero_le_two) (sq_nonneg f_high)) hh0
    have hrat_le : xk_low / ρ_low ≤ K_rat * h := by
      have hdiv_le := div_le_div₀ (div_nonneg hnum_nn (by positivity))
        (div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hγ1_pos _)
          (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p)))
        (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos) hρl_ge
      have hpow_add : (1 + γ_low) ^ (2 - p) * (1 + γ_low) ^ p = (1 + γ_low) ^ 2 := by
        rw [← Real.rpow_add hγ1_pos, show 2 - p + p = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      exact hdiv_le.trans_eq (by dsimp only [K_rat]; rw [← hpow_add]; ring)
    have hrat_nn : 0 ≤ xk_low / ρ_low := div_nonneg hxl_nn hρl_pos.le
    have herr_le : (xk_low / ρ_low) ^ 2 / 2 + (xk_low / ρ_low) ^ 4 / 4 ≤ D_out * h ^ 2 := by
      have hp2 := pow_le_pow_left₀ hrat_nn hrat_le 2
      have hp4 := pow_le_pow_left₀ hrat_nn hrat_le 4
      have hh4 : h ^ 4 ≤ h ^ 2 := by
        rw [show (4 : ℕ) = 2 + 2 by omega, pow_add]
        exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ hh0 hh1)
      have hK_nn : 0 ≤ K_rat := by dsimp only [K_rat]; positivity
      have h4_le : (K_rat * h) ^ 4 ≤ K_rat ^ 4 * h ^ 2 :=
        (mul_pow K_rat h 4).trans_le (mul_le_mul_of_nonneg_left hh4 (by positivity))
      dsimp only [D_out]; rw [mul_pow K_rat h 2] at hp2; linarith
    have hlog_Ik : Real.log ρ_low + xk_low / ρ_low - D_out * h ^ 2 ≤
        Real.log (ρ_low + xk_low) := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_Ik (one_div_nonneg.mpr hh0))
    have hA_mul : A * A ^ (2 - p) = A ^ (3 - p) := by
      nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA_pos]; congr 1; ring
    have hxk_div : (1 / h) * (xk_low / ρ_low) = (p * (1 - p) * A * f_high ^ 2) / den_low := by
      rw [hden_l]; dsimp only [xk_low]
      field_simp [hh_pos.ne', (Real.rpow_pos_of_pos hA_pos (3 - p)).ne',
        (Real.rpow_pos_of_pos hA_pos (2 - p)).ne', hρl_pos.ne']
      rw [← hA_mul]; ring
    have hd_rw : (1 / h) * (D_out * h ^ 2) = D_out * h := by field_simp [hh_pos.ne']
    have hexpand : (1 / h) * (Real.log ρ_low + xk_low / ρ_low - D_out * h ^ 2) =
        (1 / h) * Real.log ρ_low + (p * (1 - p) * A * f_high ^ 2) / den_low - D_out * h := by
      rw [← hxk_div, ← hd_rw]; ring
    exact hexpand.symm.le

private lemma pmoment_scalar_step_low
    {γ_low p h A M_hi f_low f_high M₁ M₂ C₂ C_psi N1 N2 Psi Q_val step_val : ℝ}
    (hγ1_pos : 0 < 1 + γ_low) (hp : p ∈ Set.Ioo 0 1) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hC₂_nn : 0 ≤ C₂) (hA_ge : 1 + γ_low ≤ A) (hA_le : A ≤ M_hi)
    (hN1_l : f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2 ≤ N1)
    (hN2_u : N2 ≤ 4 * A ^ 2 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2)
    (hPsi_l : -(C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p)) ≤ Psi)
    (hQ_eq : Q_val = A ^ p + (p / 2) / A ^ (2 - p) * N1 + Ring.choose (p / 2) 2 / A ^ (4 - p) * N2)
    (hstep_ge : Q_val + Psi ≤ step_val) :
    (A ^ p + (p / 2) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h / A ^ (2 - p) -
      ((p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
        p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂) * M_hi ^ (3 - p) + C_psi) *
        h ^ (3 / 2 : ℝ) / A ^ (3 - p)) +
      p * (1 - p) / 2 * f_high ^ 2 * h / A ^ (2 - p) ≤ step_val := by
  have hp_pos : 0 < p := hp.1
  have hh0 : 0 ≤ h := hh_pos.le
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  have hp2_nn : 0 ≤ p * (2 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  have hh2_le_32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have hA4p_eq : A ^ (4 - p) = A ^ 2 * A ^ (2 - p) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA_pos]; congr 1; push_cast; ring
  have hA24 : A ^ 2 / A ^ (4 - p) = 1 / A ^ (2 - p) := by
    rw [hA4p_eq, ← div_div, div_self (pow_ne_zero 2 hA_pos.ne')]
  have hch2_val : Ring.choose (p / 2) 2 = -(p * (2 - p) / 8) := by rw [ring_choose_two]; ring
  have hd2 : 1 / A ^ (2 - p) ≤ 1 / (1 + γ_low) ^ (2 - p) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p))
  have hd4 : 1 / A ^ (4 - p) ≤ 1 / (1 + γ_low) ^ (4 - p) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 4 - p))
  have hQ_ge : A ^ p + (p / 2) / A ^ (2 - p) * (f_low ^ 2 * h) +
      (-(p * (2 - p) / 8) / A ^ (4 - p)) *
        (4 * A ^ 2 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2) ≤ Q_val := by
    rw [hQ_eq, hch2_val]
    have hdrop : f_low ^ 2 * h ≤ f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2 := by
      nlinarith [sq_nonneg M₁, sq_nonneg h]
    have h1 := mul_le_mul_of_nonneg_left (hdrop.trans hN1_l)
      (by positivity : 0 ≤ (p / 2) / A ^ (2 - p))
    have h2 := mul_le_mul_of_nonpos_left hN2_u
      (by rw [neg_div, neg_nonpos]; positivity : -(p * (2 - p) / 8) / A ^ (4 - p) ≤ 0)
    linarith
  have hmain_id : A ^ p + (p / 2) / A ^ (2 - p) * (f_low ^ 2 * h) +
      (-(p * (2 - p) / 8) / A ^ (4 - p)) * (4 * A ^ 2 * (f_high ^ 2 * h)) =
      A ^ p + (p / 2) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h / A ^ (2 - p) +
        p * (1 - p) / 2 * f_high ^ 2 * h / A ^ (2 - p) := by
    have h4 : (-(p * (2 - p) / 8) / A ^ (4 - p)) * (4 * A ^ 2 * (f_high ^ 2 * h)) =
        -(p * (2 - p) / 2) * (A ^ 2 / A ^ (4 - p)) * f_high ^ 2 * h := by ring
    rw [h4, hA24]; ring
  let B_in := p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
    p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂
  have hBin_nn : 0 ≤ B_in := by dsimp only [B_in]; positivity
  have ht1 : (p * (2 - p) / 4 * M₂ ^ 2) / A ^ (2 - p) * h ^ 2 ≤
      p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 * h ^ 2 :=
    calc (p * (2 - p) / 4 * M₂ ^ 2) / A ^ (2 - p) * h ^ 2
        = (p * (2 - p) / 4 * M₂ ^ 2 * h ^ 2) * (1 / A ^ (2 - p)) := by ring
      _ ≤ (p * (2 - p) / 4 * M₂ ^ 2 * h ^ 2) * (1 / (1 + γ_low) ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 * h ^ 2 := by ring
  have ht2 : (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2 ≤
      p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ * h ^ 2 :=
    calc (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2
        = (p * (2 - p) / 8 * C₂ * h ^ 2) * (1 / A ^ (4 - p)) := by ring
      _ ≤ (p * (2 - p) / 8 * C₂ * h ^ 2) * (1 / (1 + γ_low) ^ (4 - p)) :=
          mul_le_mul_of_nonneg_left hd4 (by positivity)
      _ = p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ * h ^ 2 := by ring
  have hBin_bound : (p * (2 - p) / 4 * M₂ ^ 2) / A ^ (2 - p) * h ^ 2 +
      (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2 ≤ B_in * h ^ 2 := by
    dsimp only [B_in]; linarith
  have hM_rat : 1 ≤ M_hi ^ (3 - p) / A ^ (3 - p) :=
    (one_le_div (Real.rpow_pos_of_pos hA_pos _)).mpr
      (Real.rpow_le_rpow hA_pos.le hA_le (by linarith [hp.2]))
  have hBin_scale : B_in * h ^ 2 ≤ B_in * M_hi ^ (3 - p) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) :=
    calc B_in * h ^ 2 ≤ B_in * h ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hh2_le_32 hBin_nn
      _ = (B_in * h ^ (3 / 2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (B_in * h ^ (3 / 2 : ℝ)) * (M_hi ^ (3 - p) / A ^ (3 - p)) :=
          mul_le_mul_of_nonneg_left hM_rat (mul_nonneg hBin_nn (Real.rpow_nonneg hh0 _))
      _ = B_in * M_hi ^ (3 - p) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by ring
  have hquad_err_eq : (-(p * (2 - p) / 8) / A ^ (4 - p)) *
        (4 * A ^ 2 * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2) =
      -((p * (2 - p) / 4 * M₂ ^ 2) / A ^ (2 - p) * h ^ 2 +
        (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2) := by
    have hmid : (4 * A ^ 2 * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2)) / A ^ (4 - p) =
        2 * M₂ ^ 2 * h ^ 2 * (A ^ 2 / A ^ (4 - p)) := by ring
    calc (-(p * (2 - p) / 8) / A ^ (4 - p)) *
          (4 * A ^ 2 * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) + C₂ * h ^ 2)
        = -(p * (2 - p) / 8) * (4 * A ^ 2 * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) / A ^ (4 - p)) -
            (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2 := by ring
      _ = -(p * (2 - p) / 8) * (2 * M₂ ^ 2 * h ^ 2 * (A ^ 2 / A ^ (4 - p))) -
            (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2 := by rw [hmid]
      _ = -((p * (2 - p) / 4 * M₂ ^ 2) / A ^ (2 - p) * h ^ 2 +
            (p * (2 - p) / 8 * C₂) / A ^ (4 - p) * h ^ 2) := by rw [hA24]; ring
  have hsplit_err : (B_in * M_hi ^ (3 - p) + C_psi) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) =
      B_in * M_hi ^ (3 - p) * h ^ (3 / 2 : ℝ) / A ^ (3 - p) +
        C_psi * h ^ (3 / 2 : ℝ) / A ^ (3 - p) := by ring
  dsimp only [B_in] at hBin_scale hsplit_err
  linarith

private lemma pmoment_scalar_step_up
    {γ_low p h A f_low f_high M₁ M₂ C₂ C₃ N1 N2 N3 Q_val T3_val step_val : ℝ}
    (hγ1_pos : 0 < 1 + γ_low) (hp : p ∈ Set.Ioo 0 1)
    (hC₂_nn : 0 ≤ C₂) (hA_ge : 1 + γ_low ≤ A)
    (hN1_u : N1 ≤ f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2)
    (hN2_l : 4 * A ^ 2 * (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) - C₂ * h ^ 2 ≤ N2)
    (hN3_l : -(C₃ * h ^ 2) ≤ N3) (hN3_u : N3 ≤ C₃ * h ^ 2)
    (hQ_eq : Q_val = A ^ p + (p / 2) / A ^ (2 - p) * N1 + Ring.choose (p / 2) 2 / A ^ (4 - p) * N2)
    (hT3_eq : T3_val = (Ring.choose (p / 2) 3 / A ^ (6 - p)) * N3)
    (hstep_le : step_val ≤ Q_val + T3_val) :
    step_val ≤
      (A ^ p + (p / 2) * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h / A ^ (2 - p) +
        (p / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
          p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ +
          |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * C₃) * h ^ 2) +
      p * (1 - p) / 2 * f_low ^ 2 * h / A ^ (2 - p) := by
  have hp_pos : 0 < p := hp.1
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  have hp2_nn : 0 ≤ p * (2 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  have hA4p_eq : A ^ (4 - p) = A ^ 2 * A ^ (2 - p) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA_pos]; congr 1; push_cast; ring
  have hA24 : A ^ 2 / A ^ (4 - p) = 1 / A ^ (2 - p) := by
    rw [hA4p_eq, ← div_div, div_self (pow_ne_zero 2 hA_pos.ne')]
  have hch2_val : Ring.choose (p / 2) 2 = -(p * (2 - p) / 8) := by rw [ring_choose_two]; ring
  have hd2 : 1 / A ^ (2 - p) ≤ 1 / (1 + γ_low) ^ (2 - p) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 2 - p))
  have hd4 : 1 / A ^ (4 - p) ≤ 1 / (1 + γ_low) ^ (4 - p) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 4 - p))
  have hd6 : 1 / A ^ (6 - p) ≤ 1 / (1 + γ_low) ^ (6 - p) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hγ1_pos _)
      (Real.rpow_le_rpow hγ1_pos.le hA_ge (by linarith [hp.2] : 0 ≤ 6 - p))
  have hQ_le : Q_val ≤
      A ^ p + (p / 2) / A ^ (2 - p) * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) +
        (-(p * (2 - p) / 8) / A ^ (4 - p)) * (4 * A ^ 2 * (f_low ^ 2 * h) - C₂ * h ^ 2) := by
    rw [hQ_eq, hch2_val]
    have h1 := mul_le_mul_of_nonneg_left hN1_u (by positivity : 0 ≤ (p / 2) / A ^ (2 - p))
    have hdrop : 4 * A ^ 2 * (f_low ^ 2 * h) - C₂ * h ^ 2 ≤
        4 * A ^ 2 * (f_low ^ 2 * h + (1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) - C₂ * h ^ 2 := by
      have : 0 ≤ 4 * A ^ 2 * ((1 / 2 : ℝ) * M₁ ^ 2 * h ^ 2) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonpos_left (hdrop.trans hN2_l)
      (by rw [neg_div, neg_nonpos]; positivity : -(p * (2 - p) / 8) / A ^ (4 - p) ≤ 0)
    linarith
  have hmain_id : A ^ p + (p / 2) / A ^ (2 - p) * (f_high ^ 2 * h) +
      (-(p * (2 - p) / 8) / A ^ (4 - p)) * (4 * A ^ 2 * (f_low ^ 2 * h)) =
      A ^ p + (p / 2) * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h / A ^ (2 - p) +
        p * (1 - p) / 2 * f_low ^ 2 * h / A ^ (2 - p) := by
    have h4 : (-(p * (2 - p) / 8) / A ^ (4 - p)) * (4 * A ^ 2 * (f_low ^ 2 * h)) =
        -(p * (2 - p) / 2) * (A ^ 2 / A ^ (4 - p)) * f_low ^ 2 * h := by ring
    rw [h4, hA24]; ring
  have ht1 : (p / 2) / A ^ (2 - p) * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) ≤
      p / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 * h ^ 2 :=
    calc (p / 2) / A ^ (2 - p) * ((1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2)
        = (p / 4 * M₂ ^ 2 * h ^ 2) * (1 / A ^ (2 - p)) := by ring
      _ ≤ (p / 4 * M₂ ^ 2 * h ^ 2) * (1 / (1 + γ_low) ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = p / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 * h ^ 2 := by ring
  have ht2 : (-(p * (2 - p) / 8) / A ^ (4 - p)) * (-(C₂ * h ^ 2)) ≤
      p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ * h ^ 2 :=
    calc (-(p * (2 - p) / 8) / A ^ (4 - p)) * (-(C₂ * h ^ 2))
        = (p * (2 - p) / 8 * C₂ * h ^ 2) * (1 / A ^ (4 - p)) := by ring
      _ ≤ (p * (2 - p) / 8 * C₂ * h ^ 2) * (1 / (1 + γ_low) ^ (4 - p)) :=
          mul_le_mul_of_nonneg_left hd4 (by positivity)
      _ = p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ * h ^ 2 := by ring
  have ht3 : T3_val ≤ |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * C₃ * h ^ 2 := by
    rw [hT3_eq]
    have hch3_abs : |N3| ≤ C₃ * h ^ 2 := abs_le.mpr ⟨hN3_l, hN3_u⟩
    calc (Ring.choose (p / 2) 3 / A ^ (6 - p)) * N3
        ≤ |(Ring.choose (p / 2) 3 / A ^ (6 - p)) * N3| := le_abs_self _
      _ = |Ring.choose (p / 2) 3| * (1 / A ^ (6 - p)) * |N3| := by
          rw [abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]; ring
      _ ≤ |Ring.choose (p / 2) 3| * (1 / (1 + γ_low) ^ (6 - p)) * (C₃ * h ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd6 (abs_nonneg _)) hch3_abs
            (abs_nonneg _) (by positivity)
      _ = |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * C₃ * h ^ 2 := by ring
  linarith

private lemma pmoment_condExp_step_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p m C₂ C₃ C_psi M_hi h : ℝ} (hp : p ∈ Set.Ioo 0 1) (hm_gt : nonlinearMThreshold γ_low < m)
    (hm1 : 1 < m) (hC₂_nn : 0 ≤ C₂)
    (hM_hi : ∀ k, 1 + driftIncrement a h k ≤ M_hi) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hh_h0 : h ∈ Set.Ioo 0 h₀)
    (hh_cut : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)))
    (k : ℕ)
    (hN_int : Integrable (nonlinearN a f x₀ W h k) P ∧
      Integrable (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) P ∧
      Integrable (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3) P)
    (h1_bds : (fun _ ↦ f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) ≤ᵐ[P]
        P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh0 k] ∧
      P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh0 k] ≤ᵐ[P]
        fun _ ↦ f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2)
    (h2_bds : (fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
          (f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) - C₂ * h ^ 2) ≤ᵐ[P]
        P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh0 k] ∧
      P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh0 k] ≤ᵐ[P]
        fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
          (f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2) + C₂ * h ^ 2)
    (h3_bds : (fun _ ↦ -(C₃ * h ^ 2)) ≤ᵐ[P]
        P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh0 k] ∧
      P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh0 k] ≤ᵐ[P]
        fun _ ↦ C₃ * h ^ 2)
    (hpsi_int : Integrable
      (fun ω ↦ psiRemainder m p (1 + driftIncrement a h k) (nonlinearN a f x₀ W h k ω)) P)
    (hpsi_low : (fun _ ↦ -(C_psi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p))) ≤ᵐ[P]
      P[fun ω ↦ psiRemainder m p (1 + driftIncrement a h k) (nonlinearN a f x₀ W h k ω) |
        gridFiltration ℱ h hh0 k]) :
    let M₂ := nonlinearM2 f_high g_high
    let C_in := p / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
      p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ +
      |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * C₃
    let B_in := p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
      p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂
    let D_in := B_in * M_hi ^ (3 - p) + C_psi
    let A := 1 + driftIncrement a h k
    let ρ_up := A ^ p + (p / 2) * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h / A ^ (2 - p) +
      C_in * h ^ 2
    let ρ_low := A ^ p + (p / 2) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h / A ^ (2 - p) -
      D_in * h ^ (3 / 2 : ℝ) / A ^ (3 - p)
    let xk_up := p * (1 - p) / 2 * f_low ^ 2 * h / A ^ (2 - p)
    let xk_low := p * (1 - p) / 2 * f_high ^ 2 * h / A ^ (2 - p)
    let stepRpow := fun ω ↦ (A ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2)
    (fun _ ↦ ρ_low + xk_low) ≤ᵐ[P] P[stepRpow | gridFiltration ℱ h hh0 k] ∧
      P[stepRpow | gridFiltration ℱ h hh0 k] ≤ᵐ[P] fun _ ↦ ρ_up + xk_up := by
  dsimp only
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := gridFiltration ℱ h hh0
  have ha_low : SatisfiesDriftLowerBound a h₀ γ_low := ha.satisfiesDriftLowerBound
  have hγ1_pos : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [(ha.2.2.2 h hh_h0 k).1]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  obtain ⟨hN1_int, hN2_int, hN3_int⟩ := hN_int
  obtain ⟨hstep_int, _, _⟩ :=
    condExp_abs_nonlinearMilsteinGrid_rpow_succ hW ha hf hx₀ hp.1 hp.2 hh0 hh1 hh_h0 k
  have hgt_all : ∀ ω, -A ^ 2 < nonlinearN a f x₀ W h k ω := fun ω ↦ by
    have hcut := lem4_1_nonlinearN_gt ha_low hf hx₀ hm_gt W hh_cut k ω
    have hm0 : 0 < m := by linarith
    rw [neg_div] at hcut
    have hid : A ^ 2 - (m - 1) / m * A ^ 2 = A ^ 2 / m := by field_simp [hm0.ne']; ring
    dsimp only [A] at hid hA_pos ⊢; linarith [div_pos (sq_pos_of_pos hA_pos) hm0]
  let Q : Ω → ℝ := fun ω ↦ A ^ p + (p / 2) * (nonlinearN a f x₀ W h k ω / A ^ (2 - p)) +
    Ring.choose (p / 2) 2 * ((nonlinearN a f x₀ W h k ω) ^ 2 / A ^ (4 - p))
  let T3 : Ω → ℝ := fun ω ↦
    Ring.choose (p / 2) 3 * ((nonlinearN a f x₀ W h k ω) ^ 3 / A ^ (6 - p))
  let Tpsi : Ω → ℝ := fun ω ↦ psiRemainder m p A (nonlinearN a f x₀ W h k ω)
  have hQ_int : Integrable Q P :=
    ((integrable_const (A ^ p)).add (hN1_int.div_const _ |>.const_mul (p / 2))).add
      (hN2_int.div_const _ |>.const_mul (Ring.choose (p / 2) 2))
  have hT3_int : Integrable T3 P := hN3_int.div_const _ |>.const_mul (Ring.choose (p / 2) 3)
  have hce_up_m := condExp_mono (m := 𝒢 k) hstep_int (hQ_int.add hT3_int)
    (ae_of_all _ fun ω ↦ rpow_sq_add_le hA_pos hp.1 hp.2 (hgt_all ω))
  have hce_low_m := condExp_mono (m := 𝒢 k) (hQ_int.add hpsi_int) hstep_int
    (ae_of_all _ fun ω ↦ rpow_sq_add_ge_psiRemainder hA_pos hp.1 hp.2 hm1
      (lem4_1_nonlinearN_gt ha_low hf hx₀ hm_gt W hh_cut k ω))
  have hce_Q_add : P[Q + T3 | 𝒢 k] =ᵐ[P] P[Q | 𝒢 k] + P[T3 | 𝒢 k] :=
    condExp_add hQ_int hT3_int (𝒢 k)
  have hce_Q_psi : P[Q + Tpsi | 𝒢 k] =ᵐ[P] P[Q | 𝒢 k] + P[Tpsi | 𝒢 k] :=
    condExp_add hQ_int hpsi_int (𝒢 k)
  have hce_Q_expand : P[Q | 𝒢 k] =ᵐ[P] fun ω ↦ A ^ p +
      (p / 2) / A ^ (2 - p) * P[nonlinearN a f x₀ W h k | 𝒢 k] ω +
      Ring.choose (p / 2) 2 / A ^ (4 - p) *
        P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω := by
    let d1 := (p / 2) / A ^ (2 - p)
    let d2 := Ring.choose (p / 2) 2 / A ^ (4 - p)
    have h12 : Integrable ((fun _ : Ω ↦ A ^ p) + d1 • nonlinearN a f x₀ W h k) P :=
      (integrable_const (A ^ p)).add (hN1_int.smul d1)
    have ha1 := condExp_add h12 (hN2_int.smul d2) (𝒢 k)
    have ha2 := condExp_add (integrable_const (A ^ p)) (hN1_int.smul d1) (𝒢 k)
    have hc := condExp_const (𝒢.le k) (A ^ p) (μ := P)
    have hs1 := condExp_smul d1 (nonlinearN a f x₀ W h k) (𝒢 k) (μ := P)
    have hs2 := condExp_smul d2 (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) (𝒢 k) (μ := P)
    have hq_eq : Q = ((fun _ : Ω ↦ A ^ p) + d1 • nonlinearN a f x₀ W h k) +
        d2 • fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 := by
      ext ω; dsimp only [Q, d1, d2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hq_eq]
    filter_upwards [ha1, ha2, hs1, hs2] with ω hω1 hω2 hωs1 hωs2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2 hωs1 hωs2
    rw [hω1, hω2, hc, hωs1, hωs2]
  have hce_T3 : P[T3 | 𝒢 k] =ᵐ[P] fun ω ↦ (Ring.choose (p / 2) 3 / A ^ (6 - p)) *
      P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 3 | 𝒢 k] ω := by
    have h3_rw : T3 = (Ring.choose (p / 2) 3 / A ^ (6 - p)) •
        fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 := by
      ext ω; dsimp only [T3]; simp [smul_eq_mul]; ring
    rw [h3_rw]
    filter_upwards [condExp_smul (Ring.choose (p / 2) 3 / A ^ (6 - p))
      (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3) (𝒢 k) (μ := P)] with ω hω
    simpa [smul_eq_mul] using hω
  refine ⟨?_, ?_⟩
  · filter_upwards [hce_low_m, hce_Q_psi, hce_Q_expand, h1_bds.1, h2_bds.2, hpsi_low] with
        ω hω_m hω_qp hω_Q hN1_l hN2_u hpsi_l
    dsimp only [Pi.add_apply] at hω_qp
    exact pmoment_scalar_step_low hγ1_pos hp hh_h0.1 hh1 hC₂_nn hA_ge (hM_hi k) hN1_l hN2_u
      hpsi_l hω_Q (hω_qp ▸ hω_m)
  · filter_upwards [hce_up_m, hce_Q_add, hce_Q_expand, hce_T3, h1_bds.2, h2_bds.1,
        h3_bds.1, h3_bds.2] with ω hω_m hω_qa hω_Q hω_T3 hN1_u hN2_l hN3_l hN3_u
    dsimp only [Pi.add_apply] at hω_qa
    exact pmoment_scalar_step_up hγ1_pos hp hC₂_nn hA_ge hN1_u hN2_l hN3_l hN3_u
      hω_Q hω_T3 (hω_qa ▸ hω_m)

/-- **Two-sided $p$-moment Lyapunov exponent bounds for the nonlinear Milstein scheme** (`Thm4`):
under `SatisfiesDriftBound a h₀ γ_low γ_high` (which automatically implies
`HasFiniteDriftLyapunov a`) and `SatisfiesAssumptionF f γ_low f_low f_high g_high`, for any
$0 < p < 1$ and $x_0 \neq 0$, there exist $0 < h^* < 1$ and uniform nonnegative constants
`C_in, C_out, D_in, D_out` such that for every $h \in (0, h^*)$ all logarithmic arguments and
denominators are strictly positive and `erealLimsup`/`erealLiminf` of
$\frac{1}{t_n} \log \mathbb{E}|X_h(t_n)|^p$ satisfy the corresponding two-sided bounds. -/
theorem thm4_nonlinear_pmoment_lyapunov_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1,
      ∃ C_in ≥ (0 : ℝ), ∃ C_out ≥ (0 : ℝ), ∃ D_in ≥ (0 : ℝ), ∃ D_out ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioo 0 h_star,
          (∀ k : ℕ,
            0 < (1 + driftIncrement a h k) ^ p +
              (p / 2) * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h /
                (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2 ∧
            0 < (1 + driftIncrement a h k) ^ p +
              (p / 2) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h /
                (1 + driftIncrement a h k) ^ (2 - p) -
              D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p) ∧
            0 < 2 * (1 + driftIncrement a h k) ^ 3 +
              p * (1 + driftIncrement a h k) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h -
              2 * D_in * h ^ (3 / 2 : ℝ)) ∧
          erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)) atTop ≤
            erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p +
                (p / 2) * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h /
                  (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2) +
              ∑ k ∈ Finset.range n,
                (p * (1 - p) * f_low ^ 2) /
                (2 * (1 + driftIncrement a h k) ^ 2 +
                  p * (f_high ^ 2 - (3 - 2 * p) * f_low ^ 2) * h +
                  2 * (1 + driftIncrement a h k) ^ (2 - p) * C_in * h ^ 2))) atTop +
              ((C_out * h : ℝ) : EReal) ∧
          erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
              (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p +
                (p / 2) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h /
                  (1 + driftIncrement a h k) ^ (2 - p) -
                D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p)) +
              ∑ k ∈ Finset.range n,
                (p * (1 - p) * (1 + driftIncrement a h k) * f_high ^ 2) /
                (2 * (1 + driftIncrement a h k) ^ 3 +
                  p * (1 + driftIncrement a h k) * (f_low ^ 2 - (3 - 2 * p) * f_high ^ 2) * h -
                  2 * D_in * h ^ (3 / 2 : ℝ)))) atTop -
              ((D_out * h : ℝ) : EReal) ≤
            erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
              Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)) atTop := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp_pos : 0 < p := hp.1
  have ha_iff := ha; rw [satisfiesDriftBound_iff] at ha_iff
  obtain ⟨_, hh₀_pos, hγ_gt, hinc⟩ := ha_iff
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  let M_hi : ℝ := 1 + max γ_low γ_high
  let M₂ := nonlinearM2 f_high g_high
  set m := nonlinearMThreshold γ_low + 1
  have hm_gt : nonlinearMThreshold γ_low < m := by dsimp only [m]; linarith
  obtain ⟨hm1, hth_pos⟩ := one_lt_and_nonlinearStepThreshold_pos ha.2.2.1 hf.nonlinearM2_pos hm_gt
  set h_st0 := min (min h₀ 1) (nonlinearStepThreshold γ_low M₂ m)
  have hh_st0_pos : 0 < h_st0 := lt_min (lt_min hh₀_pos zero_lt_one) hth_pos
  obtain ⟨C₂, C₃, _, hC₂_nn, hC₃_nn, _, hmom⟩ :=
    condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  obtain ⟨C_psi, hC_psi_nn, hpsi⟩ :=
    condExp_and_lem4_4_psiRemainder_bounds hW ha hf hx₀ hp.1 hp.2 hm1
  have hp1_nn : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  have hp2_nn : 0 ≤ p * (2 - p) := mul_nonneg hp.1.le (by linarith [hp.2])
  let C_in : ℝ := p / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
    p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂ +
    |Ring.choose (p / 2) 3| / (1 + γ_low) ^ (6 - p) * C₃
  have hCin_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
  let B_in : ℝ := p * (2 - p) / (4 * (1 + γ_low) ^ (2 - p)) * M₂ ^ 2 +
    p * (2 - p) / (8 * (1 + γ_low) ^ (4 - p)) * C₂
  have hBin_nn : 0 ≤ B_in := by dsimp only [B_in]; positivity
  have hM_hi_pos : 0 < M_hi :=
    hγ1_pos.trans_le (by dsimp only [M_hi]; linarith [le_max_left γ_low γ_high])
  let D_in : ℝ := B_in * M_hi ^ (3 - p) + C_psi
  have hDin_nn : 0 ≤ D_in := by dsimp only [D_in]; positivity
  let coef_up : ℝ := f_high ^ 2 - (3 - 2 * p) * f_low ^ 2
  let coef_low : ℝ := f_low ^ 2 - (3 - 2 * p) * f_high ^ 2
  let bound_den : ℝ :=
    (p / 2) * (|coef_up| + |coef_low| + 1) / (1 + γ_low) ^ (2 - p) +
      (D_in + 1) / (1 + γ_low) ^ (3 - p)
  have hbd_den_pos : 0 < bound_den := add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg (by linarith [hp.1]) (by positivity)) (Real.rpow_nonneg hγ1_pos.le _))
    (by positivity)
  let h_pos_bound : ℝ := ((1 + γ_low) ^ p / 4) / bound_den
  have hh_pos_bound : 0 < h_pos_bound := div_pos (by positivity) hbd_den_pos
  let h_star : ℝ := min (min h_st0 (1 / 2 : ℝ)) h_pos_bound
  have hh_star_Ioo : h_star ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
    calc h_star ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      _ < 1 := by norm_num⟩
  let K_rat : ℝ := p * (1 - p) * f_high ^ 2 / (1 + γ_low) ^ 2
  have hK_rat_nn : 0 ≤ K_rat := by dsimp only [K_rat]; positivity
  let D_out : ℝ := K_rat ^ 2 / 2 + K_rat ^ 4 / 4
  have hDout_nn : 0 ≤ D_out := by dsimp only [D_out]; positivity
  refine ⟨h_star, hh_star_Ioo, C_in, hCin_nn, 0, le_rfl, D_in, hDin_nn, D_out, hDout_nn,
    fun h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  have hh_st0 : h < h_st0 := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_min1 : h ∈ Set.Ioo 0 (min h₀ 1) := ⟨hh.1, hh_st0.trans_le (min_le_left _ _)⟩
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh_min1.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ≤ 1 := (hh_min1.2.trans_le (min_le_right _ _)).le
  have hh_cut : h ∈ Set.Ioo 0 (min h₀ (nonlinearStepThreshold γ_low M₂ m)) :=
    ⟨hh.1, lt_min hh_h0.2 (hh_st0.trans_le (min_le_right _ _))⟩
  have hh_pb := (lt_div_iff₀ hbd_den_pos).mp (hh.2.trans_le (min_le_right _ _))
  let ρ_up : ℕ → ℝ := fun k ↦ (1 + driftIncrement a h k) ^ p +
    (p / 2) * coef_up * h / (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2
  let ρ_low : ℕ → ℝ := fun k ↦ (1 + driftIncrement a h k) ^ p +
    (p / 2) * coef_low * h / (1 + driftIncrement a h k) ^ (2 - p) -
    D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p)
  let den_up : ℕ → ℝ := fun k ↦ 2 * (1 + driftIncrement a h k) ^ 2 +
    p * coef_up * h + 2 * (1 + driftIncrement a h k) ^ (2 - p) * C_in * h ^ 2
  let den_low : ℕ → ℝ := fun k ↦ 2 * (1 + driftIncrement a h k) ^ 3 +
    p * (1 + driftIncrement a h k) * coef_low * h - 2 * D_in * h ^ (3 / 2 : ℝ)
  have hρ_bounds : ∀ k : ℕ,
      (1 + γ_low) ^ p / 2 ≤ ρ_up k ∧ (1 + γ_low) ^ p / 2 ≤ ρ_low k ∧
      den_up k = 2 * (1 + driftIncrement a h k) ^ (2 - p) * ρ_up k ∧
      den_low k = 2 * (1 + driftIncrement a h k) ^ (3 - p) * ρ_low k ∧
      0 < den_low k := fun k ↦
    pmoment_rho_and_den_bounds hγ1_pos hp hh.1 hh1 hCin_nn hDin_nn
      (by linarith [(hinc h hh_h0 k).1]) hh_pb
  have hcond_step : ∀ k : ℕ,
      (fun _ ↦ ρ_low k + p * (1 - p) / 2 * f_high ^ 2 * h /
          (1 + driftIncrement a h k) ^ (2 - p)) ≤ᵐ[P]
        P[fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) |
          gridFiltration ℱ h hh0 k] ∧
      P[fun ω ↦ ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) |
          gridFiltration ℱ h hh0 k] ≤ᵐ[P]
        fun _ ↦ ρ_up k + p * (1 - p) / 2 * f_low ^ 2 * h /
          (1 + driftIncrement a h k) ^ (2 - p) := fun k ↦ by
    obtain ⟨h1_L2, _, h1_bds, h2_bds, h3_bds⟩ := hmom hh0 hh_min1 k
    obtain ⟨hpsi_L2, hpsi_bds, _⟩ := hpsi hh0 hh_min1 k
    exact pmoment_condExp_step_bounds hW ha hf hx₀ hp hm_gt hm1 hC₂_nn
      (fun j ↦ by dsimp only [M_hi]; linarith [(hinc h hh_h0 j).2, le_max_right γ_low γ_high])
      hh0 hh1 hh_h0 hh_cut k
      ⟨((h1_L2 1 (by omega)).1.integrable one_le_two).congr (ae_of_all _ fun _ ↦ pow_one _),
        (h1_L2 2 (by omega)).1.integrable one_le_two,
        (h1_L2 3 (by omega)).1.integrable one_le_two⟩
      h1_bds h2_bds h3_bds (hpsi_L2.integrable one_le_two) hpsi_bds.1
  have hlog_step : ∀ k : ℕ,
      (1 / h) * Real.log (ρ_up k +
          p * (1 - p) / 2 * f_low ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p)) ≤
        (1 / h) * Real.log (ρ_up k) + (p * (1 - p) * f_low ^ 2) / den_up k ∧
      (1 / h) * Real.log (ρ_low k) +
          (p * (1 - p) * (1 + driftIncrement a h k) * f_high ^ 2) / den_low k - D_out * h ≤
        (1 / h) * Real.log (ρ_low k +
          p * (1 - p) / 2 * f_high ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p)) := fun k ↦
    pmoment_log_step_bounds hγ1_pos hp hh.1 hh1 (by linarith [(hinc h hh_h0 k).1])
      (hρ_bounds k).1 (hρ_bounds k).2.1 (hρ_bounds k).2.2.1 (hρ_bounds k).2.2.2.1
  let L_seq : ℕ → ℝ := fun k ↦
    ρ_low k + p * (1 - p) / 2 * f_high ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p)
  let U_seq : ℕ → ℝ := fun k ↦
    ρ_up k + p * (1 - p) / 2 * f_low ^ 2 * h / (1 + driftIncrement a h k) ^ (2 - p)
  have hL_pos : ∀ k, 0 < L_seq k := fun k ↦ by
    have hA_pos : 0 < 1 + driftIncrement a h k := by linarith [(hinc h hh_h0 k).1]
    exact add_pos_of_pos_of_nonneg
      ((div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).2.1)
      (by positivity)
  have hU_pos : ∀ k, 0 < U_seq k := fun k ↦ by
    have hA_pos : 0 < 1 + driftIncrement a h k := by linarith [(hinc h hh_h0 k).1]
    exact add_pos_of_pos_of_nonneg
      ((div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).1)
      (by positivity)
  have hsand : ∀ n : ℕ,
      |x₀| ^ p * (∏ k ∈ Finset.range n, L_seq k) ≤
          ∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P ∧
        ∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P ≤
          |x₀| ^ p * (∏ k ∈ Finset.range n, U_seq k) := fun n ↦
    integral_abs_nonlinearMilsteinGrid_rpow_tower_bounds hW ha hf hx₀ hp.1 hp.2 hh0 hh1 hh_h0
      (fun k ↦ (hL_pos k).le) (fun k ↦ (hcond_step k).1) (fun k ↦ (hcond_step k).2) n
  have hzero : Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * Real.log (|x₀| ^ p)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((fun r : ℝ ↦ r⁻¹) ∘ gridTime h) n * Real.log (|x₀| ^ p))
        atTop (𝓝 (0 * Real.log (|x₀| ^ p))) :=
      (tendsto_inv_atTop_zero.comp (tendsto_gridTime_atTop hh.1)).mul_const (Real.log (|x₀| ^ p))
    rw [zero_mul] at h0
    exact h0.congr fun n ↦ by simp [one_div]
  have hE_pos : ∀ n : ℕ, 0 < ∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P := fun n ↦
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p)
      (Finset.prod_pos fun k _ ↦ hL_pos k)) (hsand n).1
  refine ⟨fun k ↦ ⟨(div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).1,
    (div_pos (Real.rpow_pos_of_pos hγ1_pos p) two_pos).trans_le (hρ_bounds k).2.1,
    (hρ_bounds k).2.2.2.2⟩, ?_, ?_⟩
  · have hup_ev : (fun n : ℕ ↦ (1 / gridTime h n) *
        Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)) ≤ᶠ[atTop]
        fun n ↦ (1 / (n : ℝ)) *
          (∑ k ∈ Finset.range n, (1 / h) * Real.log (ρ_up k) +
            ∑ k ∈ Finset.range n, (p * (1 - p) * f_low ^ 2) / den_up k) +
          (1 / gridTime h n) * Real.log (|x₀| ^ p) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hx₀p : 0 < |x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
      have hlog_le := Real.log_le_log (hE_pos n) (hsand n).2
      rw [Real.log_mul hx₀p.ne' (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hU_pos k).ne'),
        Real.log_prod fun k _ ↦ (hU_pos k).ne'] at hlog_le
      have hgt_pos : 0 < gridTime h n := mul_pos hn_pos hh.1
      have hstep_sum : ∑ k ∈ Finset.range n, (1 / h) * Real.log (U_seq k) ≤
          ∑ k ∈ Finset.range n, (1 / h) * Real.log (ρ_up k) +
            ∑ k ∈ Finset.range n, (p * (1 - p) * f_low ^ 2) / den_up k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ (hlog_step k).1
      have hgt_div : (1 / gridTime h n) *
            (Real.log (|x₀| ^ p) + ∑ k ∈ Finset.range n, Real.log (U_seq k)) =
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 / h) * Real.log (U_seq k) +
            (1 / gridTime h n) * Real.log (|x₀| ^ p) := by
        rw [← Finset.mul_sum, gridTime_def]
        field_simp [hh.1.ne', hn_pos.ne']; ring
      calc (1 / gridTime h n) * Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)
          ≤ (1 / gridTime h n) *
              (Real.log (|x₀| ^ p) + ∑ k ∈ Finset.range n, Real.log (U_seq k)) :=
            mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hgt_pos.le)
        _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 / h) * Real.log (U_seq k) +
              (1 / gridTime h n) * Real.log (|x₀| ^ p) := hgt_div
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hstep_sum (by positivity)) le_rfl
    have hle1 := erealLimsup_mono hup_ev
    rw [erealLimsup_add_tendsto_zero hzero] at hle1
    simpa only [zero_mul, EReal.coe_zero, add_zero] using hle1
  · have hlow_ev : (fun n : ℕ ↦ (1 / (n : ℝ)) *
          (∑ k ∈ Finset.range n, (1 / h) * Real.log (ρ_low k) +
            ∑ k ∈ Finset.range n,
              (p * (1 - p) * (1 + driftIncrement a h k) * f_high ^ 2) / den_low k) +
          -(D_out * h) + (1 / gridTime h n) * Real.log (|x₀| ^ p)) ≤ᶠ[atTop]
        fun n ↦ (1 / gridTime h n) *
          Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hx₀p : 0 < |x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
      have hgt_pos : 0 < gridTime h n := mul_pos hn_pos hh.1
      have hlog_ge := Real.log_le_log (mul_pos hx₀p (Finset.prod_pos fun k _ ↦ hL_pos k))
        (hsand n).1
      rw [Real.log_mul hx₀p.ne' (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hL_pos k).ne'),
        Real.log_prod fun k _ ↦ (hL_pos k).ne'] at hlog_ge
      have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hlog_step k).2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (n : ℝ))
      have hgt_div : (1 / gridTime h n) *
            (Real.log (|x₀| ^ p) + ∑ k ∈ Finset.range n, Real.log (L_seq k)) =
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 / h) * Real.log (L_seq k) +
            (1 / gridTime h n) * Real.log (|x₀| ^ p) := by
        rw [← Finset.mul_sum, gridTime_def]
        field_simp [hh.1.ne', hn_pos.ne']; ring
      have hrew : ∀ S : ℝ, (1 / (n : ℝ)) * (S - (n : ℝ) * (D_out * h)) =
          (1 / (n : ℝ)) * S + -(D_out * h) := fun S ↦ by field_simp [hn_pos.ne']; ring
      rw [hrew] at hm
      have hm_le : (1 / gridTime h n) *
            (Real.log (|x₀| ^ p) + ∑ k ∈ Finset.range n, Real.log (L_seq k)) ≤
          (1 / gridTime h n) * Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P) :=
        mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr hgt_pos.le)
      linarith
    have hli := erealLiminf_mono hlow_ev
    rw [erealLiminf_add_tendsto_zero hzero, erealLiminf_add_const, EReal.coe_neg,
      ← sub_eq_add_neg] at hli
    exact hli

end NonlinearPMomentTheorem

end Papers.arxiv_2608_09756
end
