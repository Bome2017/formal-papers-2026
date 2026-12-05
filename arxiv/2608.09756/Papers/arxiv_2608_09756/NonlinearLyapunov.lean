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

public import Papers.arxiv_2608_09756.NonlinearMoments

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Sided Almost-Sure Lyapunov Estimates for Nonlinear Milstein Schemes

This module establishes the two-sided almost-sure discrete Lyapunov exponent estimates (`Thm3`)
for the nonlinear non-autonomous stochastic differential equation
$$dX(t) = a(t) X(t)\,dt + f(t, X(t))\,dW(t), \qquad X(0) = x_0 \neq 0,$$
discretized by the Milstein scheme, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Hue, Tang, and Thuan (`arXiv:2608.09756v1`).

Because the nonlinear step coefficients $\gamma_{1k} = f(t_k, X_h(t_k)) / X_h(t_k)$ and
$\gamma_{2k} = f(t_k, X_h(t_k)) \partial_x f(t_k, X_h(t_k)) / X_h(t_k)$ depend on the past
trajectory $X_h(t_k)$, the perturbations $\mathcal{N}_k$ are adapted to the grid filtration
$\mathcal{G}_k = \mathcal{F}_{kh}$ rather than mutually independent. Conditioning on $\mathcal{G}_k$
via `condExp_comp_gammaPair_ae_eq_integral_gaussianReal` freezes $(\gamma_{1k}, \gamma_{2k})$ while
integrating out $\Delta W_k \sim \mathcal{N}(0, h)$ and feeds directly into the martingale strong
law `ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd`.

## Main declarations

* `Papers.arxiv_2608_09756.thm3_nonlinear_as_lyapunov_bounds`: two-sided almost-sure Lyapunov
  exponent bounds for the nonlinear Milstein scheme (`Thm3`), proved in both `erealLimsup` /
  `erealLiminf` and real `Filter.limsup` / `Filter.liminf` forms.

## Source correspondence

* `\label{Thm3}` (`\eqref{h1}`, `\eqref{h2}`, `HTT_ArXiv.tex`, lines 328–349, 1470–1561):
  `thm3_nonlinear_as_lyapunov_bounds`.

## Formalization Notes

* Under two-sided `\eqref{lowerbound_a}` (`SatisfiesDriftBound`), `\eqref{finiteness_a}`
  (`HasFiniteDriftLyapunov`) holds automatically (`SatisfiesDriftBound.hasFiniteDriftLyapunov`).
* In Section 4 (`HTT_ArXiv.tex`, lines 1478, 1534, 1547), the paper applies Kolmogorov's
  independent strong law directly to the state-dependent nonlinear steps.
  Replacing independent SLLN with the filtered martingale strong law along
  $\mathcal{G}_k = \mathcal{F}_{kh}$ establishes `\label{Thm3}` without modification; see
  `NonlinearBenchmarks.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 2. Two-Sided Almost-Sure Lyapunov Bounds (`Thm3`) -/

section AlmostSureLyapunov

private lemma eventually_bdd_avg_of_term_bdd {d : ℕ → ℝ} {L U : ℝ} (hLU : ∀ k, L ≤ d k ∧ d k ≤ U) :
    ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop,
      A ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k ∧
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k ≤ B := by
  refine ⟨L, U, (eventually_gt_atTop 0).mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlow : (n : ℝ) * L ≤ ∑ k ∈ Finset.range n, d k := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hLU k).1
  have hhigh : ∑ k ∈ Finset.range n, d k ≤ (n : ℝ) * U := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hLU k).2
  refine ⟨?_, ?_⟩
  · calc L = (1 / (n : ℝ)) * ((n : ℝ) * L) := by field_simp [hn_pos.ne']
      _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * U) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = U := by field_simp [hn_pos.ne']

private lemma limsup_const_mul_nonneg {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ u n ∧ u n ≤ B) :
    Filter.limsup (fun n ↦ c * u n) atTop = c * Filter.limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, Filter.limsup_const]
  · obtain ⟨A, B, hAB⟩ := hu
    have hu' : ∃ A' B' : ℝ, ∀ᶠ n : ℕ in atTop, A' ≤ u n ∧ u n ≤ B' := ⟨A, B, hAB⟩
    have hcu : ∃ A' B' : ℝ, ∀ᶠ n : ℕ in atTop, A' ≤ c * u n ∧ c * u n ≤ B' :=
      ⟨c * A, c * B, hAB.mono fun _ h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩⟩
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦
        Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_bdd hcu) ?_
      have hlt : Filter.limsup u atTop < Filter.limsup u atTop + ε / c :=
        lt_add_of_pos_right _ (div_pos hε hc_pos)
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt
        (isBoundedUnder_le_of_eventually_bdd hu')] with n hn
      calc c * u n ≤ c * (Filter.limsup u atTop + ε / c) :=
            mul_le_mul_of_nonneg_left hn.le hc
        _ = c * Filter.limsup u atTop + ε := by field_simp [hc_pos.ne']
    · have hinv : Filter.limsup (fun n ↦ c⁻¹ * (c * u n)) atTop ≤
          c⁻¹ * Filter.limsup (fun n ↦ c * u n) atTop := by
        refine le_of_forall_pos_le_add fun ε hε ↦
          Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_bdd (by
            simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hu')) ?_
        have hlt : Filter.limsup (fun n ↦ c * u n) atTop <
            Filter.limsup (fun n ↦ c * u n) atTop + c * ε :=
          lt_add_of_pos_right _ (mul_pos hc_pos hε)
        filter_upwards [Filter.eventually_lt_of_limsup_lt hlt
          (isBoundedUnder_le_of_eventually_bdd hcu)] with n hn
        calc c⁻¹ * (c * u n)
            ≤ c⁻¹ * (Filter.limsup (fun n ↦ c * u n) atTop + c * ε) :=
              mul_le_mul_of_nonneg_left hn.le (inv_nonneg.mpr hc)
          _ = c⁻¹ * Filter.limsup (fun n ↦ c * u n) atTop + ε := by field_simp [hc_pos.ne']
      have heq : (fun n ↦ c⁻¹ * (c * u n)) = u := funext fun n ↦ inv_mul_cancel_left₀ hc_pos.ne' _
      rw [heq] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv hc
      rwa [mul_inv_cancel_left₀ hc_pos.ne'] at hmul

private lemma liminf_const_mul_nonneg {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ u n ∧ u n ≤ B) :
    Filter.liminf (fun n ↦ c * u n) atTop = c * Filter.liminf u atTop := by
  obtain ⟨A, B, hAB⟩ := hu
  have hneg_u : ∃ A' B' : ℝ, ∀ᶠ n : ℕ in atTop, A' ≤ -u n ∧ -u n ≤ B' :=
    ⟨-B, -A, hAB.mono fun _ h ↦ ⟨by linarith, by linarith⟩⟩
  have hneg_cu : ∃ A' B' : ℝ, ∀ᶠ n : ℕ in atTop, A' ≤ -(c * u n) ∧ -(c * u n) ≤ B' :=
    ⟨-(c * B), -(c * A), hAB.mono fun _ h ↦
      ⟨neg_le_neg (mul_le_mul_of_nonneg_left h.2 hc),
        neg_le_neg (mul_le_mul_of_nonneg_left h.1 hc)⟩⟩
  have h1 : Filter.liminf (fun n ↦ c * u n) atTop =
      -Filter.limsup (fun n ↦ -(c * u n)) atTop := by
    rw [← EReal.coe_eq_coe_iff, ← erealLiminf_eq_coe_liminf ⟨c * A, c * B,
      hAB.mono fun _ h ↦ ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩⟩,
      EReal.coe_neg, ← erealLimsup_eq_coe_limsup hneg_cu, erealLiminf_eq_neg_erealLimsup_neg]
  have h2 : Filter.liminf u atTop = -Filter.limsup (fun n ↦ -u n) atTop := by
    rw [← EReal.coe_eq_coe_iff, ← erealLiminf_eq_coe_liminf ⟨A, B, hAB⟩,
      EReal.coe_neg, ← erealLimsup_eq_coe_limsup hneg_u, erealLiminf_eq_neg_erealLimsup_neg]
  have heq : (fun n ↦ -(c * u n)) = fun n ↦ c * (-u n) := funext fun _ ↦ (mul_neg c _).symm
  rw [h1, heq, limsup_const_mul_nonneg hc hneg_u, h2]; ring

private def zUpStep {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.log ((1 + driftIncrement a h k) ^ 2) / 2 +
    (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω -
    (4 * (1 + driftIncrement a h k) ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2 +
    (6 * (1 + driftIncrement a h k) ^ 6)⁻¹ * nonlinearN a f x₀ W h k ω ^ 3

private def zLowStep {Ω : Type*} (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (m h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.log ((1 + driftIncrement a h k) ^ 2) / 2 +
    (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω -
    (4 * (1 + driftIncrement a h k) ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2 +
    (1 / 2 : ℝ) * xiRemainder m ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω)

private lemma condExp_mul_left_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) (g : Ω → ℝ) (m : MeasurableSpace Ω) :
    P[fun ω ↦ c * g ω | m] =ᵐ[P] fun ω ↦ c * P[g | m] ω :=
  condExp_smul c g m

private lemma log_sq_half_abs_le {a : ℝ → ℝ} {h₀ γ_low γ_high h : ℝ}
    (ha : SatisfiesDriftBound a h₀ γ_low γ_high) (hh_h0 : h ∈ Set.Ioo 0 h₀) (k : ℕ) :
    |Real.log ((1 + driftIncrement a h k) ^ 2) / 2| ≤
      max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)| := by
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  have hb := ha.2.2.2 h hh_h0 k
  have hpos : 0 < 1 + driftIncrement a h k := by linarith
  have heq : Real.log ((1 + driftIncrement a h k) ^ 2) / 2 =
      Real.log (1 + driftIncrement a h k) := by
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  rw [heq, abs_le]
  have hl := Real.log_le_log ha_min (by linarith : 1 + γ_low ≤ 1 + driftIncrement a h k)
  have hu := Real.log_le_log hpos (by linarith : 1 + driftIncrement a h k ≤ 1 + γ_high)
  exact ⟨by linarith [neg_abs_le (Real.log (1 + γ_low)),
      le_max_left |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|],
    by linarith [le_abs_self (Real.log (1 + γ_high)),
      le_max_right |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|]⟩

private lemma zUp_L2_and_condExp_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ}
    {C₂ C₃ B_sq : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {h : ℝ} (hh : 0 ≤ h) (hh_min1 : h ∈ Set.Ioo 0 (min h₀ 1))
    (hmom_h : ∀ k : ℕ,
      (∀ l : ℕ, l ≤ 4 →
        MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
          ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P ≤ B_sq) ∧
      ((fun _ ↦ f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) ≤ᵐ[P]
          P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ∧
        P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2) ∧
      ((fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
            (f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) - C₂ * h ^ 2) ≤ᵐ[P]
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
            (f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2) + C₂ * h ^ 2) ∧
      ((fun _ ↦ -(C₃ * h ^ 2)) ≤ᵐ[P]
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3 | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ C₃ * h ^ 2)) :
    let B_log := max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|
    let M₂ := nonlinearM2 f_high g_high
    let C_up := M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
      C₃ / (6 * (1 + γ_low) ^ 6)
    let K_up := B_log + (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 + 2 * C_up + 1
    (∀ k, StronglyMeasurable[gridFiltration ℱ h hh (k + 1)] (zUpStep a f x₀ W h k)) ∧
    (∀ k, MemLp (zUpStep a f x₀ W h k) 2 P) ∧
    (∃ C : ℝ, ∀ k, ∫ ω, (zUpStep a f x₀ W h k ω) ^ 2 ∂P ≤ C) ∧
    (∀ k, (fun _ ↦ -K_up) ≤ᵐ[P] P[zUpStep a f x₀ W h k | gridFiltration ℱ h hh k]) ∧
    (∀ k, P[zUpStep a f x₀ W h k | gridFiltration ℱ h hh k] ≤ᵐ[P] fun _ ↦
      Real.log |1 + driftIncrement a h k| +
        (f_high ^ 2 / 2 - f_low ^ 2) * h / (1 + driftIncrement a h k) ^ 2 + C_up * h ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_min1.1, hh_min1.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ≤ 1 := (hh_min1.2.trans_le (min_le_right _ _)).le
  let 𝒢 := gridFiltration ℱ h hh
  let B_log := max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|
  let M₂ := nonlinearM2 f_high g_high
  let C_up := M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
    C₃ / (6 * (1 + γ_low) ^ 6)
  let K_up := B_log + (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 + 2 * C_up + 1
  have hA_ge : ∀ k, 1 + γ_low ≤ 1 + driftIncrement a h k := fun k ↦ by
    linarith [(ha.2.2.2 h hh_h0 k).1]
  have hA_pos : ∀ k, 0 < 1 + driftIncrement a h k := fun k ↦ ha_min.trans_le (hA_ge k)
  have hlog_abs : ∀ k, |Real.log ((1 + driftIncrement a h k) ^ 2) / 2| ≤ B_log :=
    log_sq_half_abs_le ha hh_h0
  have hsm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (zUpStep a f x₀ W h k) := fun k ↦ by
    have hN := stronglyMeasurable_nonlinearN hW a hf.measurable x₀ hh k
    exact (((stronglyMeasurable_const.add (hN.const_mul _)).sub
      ((hN.pow 2).const_mul _)).add ((hN.pow 3).const_mul _))
  have hL2 : ∀ k, MemLp (zUpStep a f x₀ W h k) 2 P := fun k ↦ by
    have hm_k := (hmom_h k).1
    have h1 : MemLp (nonlinearN a f x₀ W h k) 2 P := by
      simpa only [pow_one] using (hm_k 1 (by omega)).1
    exact (((memLp_const _).add (h1.const_mul _)).sub
      ((hm_k 2 (by omega)).1.const_mul _)).add ((hm_k 3 (by omega)).1.const_mul _)
  have hL2_bd : ∃ C : ℝ, ∀ k, ∫ ω, (zUpStep a f x₀ W h k ω) ^ 2 ∂P ≤ C := by
    let c1 := 1 / (2 * (1 + γ_low) ^ 2)
    let c2 := 1 / (4 * (1 + γ_low) ^ 4)
    let c3 := 1 / (6 * (1 + γ_low) ^ 6)
    refine ⟨4 * B_log ^ 2 + 4 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) * B_sq, fun k ↦ ?_⟩
    have hm_k := (hmom_h k).1
    have h1 := hm_k 1 (by omega)
    have h2 := hm_k 2 (by omega)
    have h3 := hm_k 3 (by omega)
    have hc1_k : 1 / (2 * (1 + driftIncrement a h k) ^ 2) ≤ c1 :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le (hA_ge k) 2) zero_le_two)
    have hc2_k : 1 / (4 * (1 + driftIncrement a h k) ^ 4) ≤ c2 :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le (hA_ge k) 4) (by norm_num))
    have hc3_k : 1 / (6 * (1 + driftIncrement a h k) ^ 6) ≤ c3 :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le (hA_ge k) 6) (by norm_num))
    have hpw : ∀ ω, (zUpStep a f x₀ W h k ω) ^ 2 ≤ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 +
        4 * c3 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2 := fun ω ↦ by
      set x0 := Real.log ((1 + driftIncrement a h k) ^ 2) / 2
      set x1 := (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω
      set x2 := -((4 * (1 + driftIncrement a h k) ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2)
      set x3 := (6 * (1 + driftIncrement a h k) ^ 6)⁻¹ * nonlinearN a f x₀ W h k ω ^ 3
      have hz_eq : zUpStep a f x₀ W h k ω = x0 + x1 + x2 + x3 := by
        dsimp only [zUpStep, x0, x1, x2, x3]; ring
      have h4sq : (x0 + x1 + x2 + x3) ^ 2 ≤ 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
        nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x0 - x3),
          sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3)]
      have hx0 : x0 ^ 2 ≤ B_log ^ 2 := by
        rw [← sq_abs x0]; exact pow_le_pow_left₀ (abs_nonneg _) (hlog_abs k) 2
      have hx1 : x1 ^ 2 ≤ c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 := by
        have habs : |x1| ≤ c1 * |nonlinearN a f x₀ W h k ω ^ 1| := by
          dsimp only [x1]; rw [pow_one, abs_mul, ← one_div,
            abs_of_pos (show 0 < 1 / (2 * (1 + driftIncrement a h k) ^ 2) by
              have := hA_pos k; positivity)]
          exact mul_le_mul_of_nonneg_right hc1_k (abs_nonneg _)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc x1 ^ 2 = |x1| ^ 2 := (sq_abs x1).symm
          _ ≤ (c1 * |nonlinearN a f x₀ W h k ω ^ 1|) ^ 2 := hsq
          _ = c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 := by rw [mul_pow, sq_abs]
      have hx2 : x2 ^ 2 ≤ c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 := by
        have habs : |x2| ≤ c2 * |nonlinearN a f x₀ W h k ω ^ 2| := by
          dsimp only [x2]; rw [abs_neg, abs_mul, ← one_div,
            abs_of_pos (show 0 < 1 / (4 * (1 + driftIncrement a h k) ^ 4) by
              have := hA_pos k; positivity)]
          exact mul_le_mul_of_nonneg_right hc2_k (abs_nonneg _)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc x2 ^ 2 = |x2| ^ 2 := (sq_abs x2).symm
          _ ≤ (c2 * |nonlinearN a f x₀ W h k ω ^ 2|) ^ 2 := hsq
          _ = c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 := by rw [mul_pow, sq_abs]
      have hx3 : x3 ^ 2 ≤ c3 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2 := by
        have habs : |x3| ≤ c3 * |nonlinearN a f x₀ W h k ω ^ 3| := by
          dsimp only [x3]; rw [abs_mul, ← one_div,
            abs_of_pos (show 0 < 1 / (6 * (1 + driftIncrement a h k) ^ 6) by
              have := hA_pos k; positivity)]
          exact mul_le_mul_of_nonneg_right hc3_k (abs_nonneg _)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc x3 ^ 2 = |x3| ^ 2 := (sq_abs x3).symm
          _ ≤ (c3 * |nonlinearN a f x₀ W h k ω ^ 3|) ^ 2 := hsq
          _ = c3 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2 := by rw [mul_pow, sq_abs]
      rw [hz_eq]; linarith
    have hi01 : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2) P :=
      (integrable_const _).add ((h1.1.integrable_sq).const_mul _)
    have hi02 : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2) P :=
      hi01.add ((h2.1.integrable_sq).const_mul _)
    have henv : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 +
        4 * c3 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 3) ^ 2) P :=
      hi02.add ((h3.1.integrable_sq).const_mul _)
    have hdom := integral_mono ((hL2 k).integrable_sq) henv hpw
    rw [integral_add hi02 ((h3.1.integrable_sq).const_mul _),
      integral_add hi01 ((h2.1.integrable_sq).const_mul _),
      integral_add (integrable_const _) ((h1.1.integrable_sq).const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul] at hdom
    have hm1 := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 4 * c1 ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ 4 * c2 ^ 2 by positivity)
    have hm3 := mul_le_mul_of_nonneg_left h3.2 (show 0 ≤ 4 * c3 ^ 2 by positivity)
    linarith
  have hlin : ∀ k, P[zUpStep a f x₀ W h k | 𝒢 k] =ᵐ[P] fun ω ↦
      Real.log ((1 + driftIncrement a h k) ^ 2) / 2 +
        (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * P[nonlinearN a f x₀ W h k | 𝒢 k] ω -
        (4 * (1 + driftIncrement a h k) ^ 4)⁻¹ *
          P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω +
        (6 * (1 + driftIncrement a h k) ^ 6)⁻¹ *
          P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 3 | 𝒢 k] ω := fun k ↦ by
    obtain ⟨hm_k, _⟩ := hmom_h k
    have hi1 : Integrable (nonlinearN a f x₀ W h k) P := by
      have hp := ((hm_k 1 (by omega)).1).integrable one_le_two
      simpa only [pow_one] using hp
    have hi2 : Integrable (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) P :=
      ((hm_k 2 (by omega)).1).integrable one_le_two
    have hi3 : Integrable (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3) P :=
      ((hm_k 3 (by omega)).1).integrable one_le_two
    let c0 := Real.log ((1 + driftIncrement a h k) ^ 2) / 2
    let d1 := (2 * (1 + driftIncrement a h k) ^ 2)⁻¹
    let d2 := (4 * (1 + driftIncrement a h k) ^ 4)⁻¹
    let d3 := (6 * (1 + driftIncrement a h k) ^ 6)⁻¹
    have ha_top := condExp_add
      (((integrable_const c0).add (hi1.const_mul d1)).sub (hi2.const_mul d2))
      (hi3.const_mul d3) (𝒢 k)
    have hs12 := condExp_sub ((integrable_const c0).add (hi1.const_mul d1))
      (hi2.const_mul d2) (𝒢 k)
    have ha01 := condExp_add (integrable_const c0) (hi1.const_mul d1) (𝒢 k)
    have hc0 : P[fun _ : Ω ↦ c0 | 𝒢 k] = fun _ ↦ c0 := condExp_const (𝒢.le k) _
    have hm_c1 := condExp_mul_left_ae (P := P) d1 (nonlinearN a f x₀ W h k) (𝒢 k)
    have hm_c2 := condExp_mul_left_ae (P := P) d2 (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) (𝒢 k)
    have hm_c3 := condExp_mul_left_ae (P := P) d3 (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 3) (𝒢 k)
    have heq_Z : zUpStep a f x₀ W h k = ((fun _ ↦ c0) + fun ω ↦ d1 * nonlinearN a f x₀ W h k ω) -
        (fun ω ↦ d2 * nonlinearN a f x₀ W h k ω ^ 2) +
          fun ω ↦ d3 * nonlinearN a f x₀ W h k ω ^ 3 := rfl
    filter_upwards [ha_top, hs12, ha01, hm_c1, hm_c2, hm_c3] with ω ht hs ha0 hc1 hc2 hc3
    simp only [Pi.add_apply, Pi.sub_apply] at ht hs ha0 hc1 hc2 hc3
    rw [heq_Z, ht, hs, ha0, hc0, hc1, hc2, hc3]
  have hce_low : ∀ k, (fun _ ↦ -K_up) ≤ᵐ[P] P[zUpStep a f x₀ W h k | 𝒢 k] := fun k ↦ by
    set A := 1 + driftIncrement a h k
    have hAp : 0 < A := hA_pos k
    have hAge : 1 + γ_low ≤ A := hA_ge k
    obtain ⟨_, h1, h2, h3⟩ := hmom_h k
    let d1 := (2 * A ^ 2)⁻¹
    let d2 := (4 * A ^ 4)⁻¹
    let d3 := (6 * A ^ 6)⁻¹
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; positivity
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; positivity
    have hd3 : 0 ≤ d3 := by dsimp only [d3]; positivity
    filter_upwards [hlin k, h1.1, h2.2, h3.1] with ω hω h1l h2u h3l
    rw [hω]
    have hlog_l : -B_log ≤ Real.log (A ^ 2) / 2 := (abs_le.mp (hlog_abs k)).1
    have ht1 : 0 ≤ d1 * P[nonlinearN a f x₀ W h k | 𝒢 k] ω :=
      mul_nonneg hd1 ((by positivity :
        0 ≤ f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2).trans h1l)
    have ht2 : d2 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω ≤
        (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 + C_up := by
      have hm := mul_le_mul_of_nonneg_left h2u hd2
      have hexp : d2 * (4 * A ^ 2 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) +
          C₂ * h ^ 2) =
          (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) / A ^ 2 +
            C₂ / (4 * A ^ 4) * h ^ 2 := by
        dsimp only [d2, M₂]; field_simp [hAp.ne']
      have hh_sq_le : f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2 ≤ f_high ^ 2 + M₂ ^ 2 := by
        nlinarith [sq_nonneg f_high, sq_nonneg M₂, pow_le_one₀ hh hh1 (n := 2)]
      have hdiv1 : (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) / A ^ 2 ≤
          (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 :=
        (div_le_div_of_nonneg_right hh_sq_le (sq_nonneg A)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_min)
            (pow_le_pow_left₀ ha_min.le hAge 2))
      have hdiv2 : C₂ / (4 * A ^ 4) * h ^ 2 ≤ C_up := by
        have hr : C₂ / (4 * A ^ 4) ≤ C₂ / (4 * (1 + γ_low) ^ 4) :=
          div_le_div_of_nonneg_left hC₂ (mul_pos (by norm_num) (pow_pos ha_min 4))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 4) (by norm_num))
        have hcup : C₂ / (4 * (1 + γ_low) ^ 4) ≤ C_up := by
          dsimp only [C_up]; linarith [show 0 ≤ M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) by positivity,
            show 0 ≤ C₃ / (6 * (1 + γ_low) ^ 6) by positivity]
        calc C₂ / (4 * A ^ 4) * h ^ 2 ≤ C_up * h ^ 2 :=
              mul_le_mul_of_nonneg_right (hr.trans hcup) (sq_nonneg h)
          _ ≤ C_up * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh hh1) (by positivity)
          _ = C_up := mul_one _
      dsimp only [A, M₂] at hm hexp hdiv1 hdiv2 ⊢; linarith
    have ht3 : -C_up ≤ d3 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 3 | 𝒢 k] ω := by
      have hm := mul_le_mul_of_nonneg_left h3l hd3
      have hr : C₃ / (6 * A ^ 6) * h ^ 2 ≤ C_up := by
        have hr3 : C₃ / (6 * A ^ 6) ≤ C_up :=
          (div_le_div_of_nonneg_left hC₃ (mul_pos (by norm_num) (pow_pos ha_min 6))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 6) (by norm_num))).trans
            (by dsimp only [C_up]; linarith [show 0 ≤ M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) by positivity,
              show 0 ≤ C₂ / (4 * (1 + γ_low) ^ 4) by positivity])
        calc C₃ / (6 * A ^ 6) * h ^ 2 ≤ C_up * h ^ 2 :=
              mul_le_mul_of_nonneg_right hr3 (sq_nonneg h)
          _ ≤ C_up * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hh hh1) (by positivity)
          _ = C_up := mul_one _
      have heq_neg : d3 * -(C₃ * h ^ 2) = -(C₃ / (6 * A ^ 6) * h ^ 2) := by
        dsimp only [d3]; ring
      dsimp only [A] at hm heq_neg hr ⊢; linarith
    dsimp only [K_up, A, d1, d2, d3] at hlog_l ht1 ht2 ht3 ⊢
    linarith
  have hce_up : ∀ k, P[zUpStep a f x₀ W h k | 𝒢 k] ≤ᵐ[P] fun _ ↦
      Real.log |1 + driftIncrement a h k| +
        (f_high ^ 2 / 2 - f_low ^ 2) * h / (1 + driftIncrement a h k) ^ 2 + C_up * h ^ 2 :=
    fun k ↦ by
      set A := 1 + driftIncrement a h k
      have hAp : 0 < A := hA_pos k
      have hAge : 1 + γ_low ≤ A := hA_ge k
      obtain ⟨_, h1, h2, h3⟩ := hmom_h k
      let d1 := (2 * A ^ 2)⁻¹
      let d2 := (4 * A ^ 4)⁻¹
      let d3 := (6 * A ^ 6)⁻¹
      have hd1 : 0 ≤ d1 := by dsimp only [d1]; positivity
      have hd2 : 0 ≤ d2 := by dsimp only [d2]; positivity
      have hd3 : 0 ≤ d3 := by dsimp only [d3]; positivity
      filter_upwards [hlin k, h1.2, h2.1, h3.2] with ω hω h1u h2l h3u
      rw [hω]
      have hlog_eq : Real.log (A ^ 2) / 2 = Real.log |A| := by
        rw [← sq_abs A, Real.log_pow, Nat.cast_ofNat]; ring
      have ht1 : d1 * P[nonlinearN a f x₀ W h k | 𝒢 k] ω ≤
          (f_high ^ 2 / 2) * h / A ^ 2 + M₂ ^ 2 / (4 * A ^ 2) * h ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h1u hd1
        have hexp : d1 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) =
            (f_high ^ 2 / 2) * h / A ^ 2 + M₂ ^ 2 / (4 * A ^ 2) * h ^ 2 := by
          dsimp only [d1, M₂]; field_simp [hAp.ne']; ring
        dsimp only [A, M₂] at hm hexp ⊢; linarith
      have ht2 : f_low ^ 2 * h / A ^ 2 - C₂ / (4 * A ^ 4) * h ^ 2 ≤
          d2 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω := by
        have hm := mul_le_mul_of_nonneg_left h2l hd2
        have hdrop : 0 ≤ d2 * (4 * A ^ 2 * ((1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2)) :=
          by positivity
        have hexp : d2 * (4 * A ^ 2 * (f_low ^ 2 * h +
            (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) - C₂ * h ^ 2) =
            f_low ^ 2 * h / A ^ 2 - C₂ / (4 * A ^ 4) * h ^ 2 +
              d2 * (4 * A ^ 2 * ((1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2)) := by
          dsimp only [d2]; field_simp [hAp.ne']; ring
        dsimp only [A] at hm hdrop hexp ⊢; linarith
      have ht3 : d3 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 3 | 𝒢 k] ω ≤
          C₃ / (6 * A ^ 6) * h ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h3u hd3
        refine hm.trans_eq ?_; dsimp only [d3]; ring
      have hr1 : M₂ ^ 2 / (4 * A ^ 2) ≤ M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg M₂) (mul_pos (by norm_num) (sq_pos_of_pos ha_min))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 2) (by norm_num))
      have hr2 : C₂ / (4 * A ^ 4) ≤ C₂ / (4 * (1 + γ_low) ^ 4) :=
        div_le_div_of_nonneg_left hC₂ (mul_pos (by norm_num) (pow_pos ha_min 4))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 4) (by norm_num))
      have hr3 : C₃ / (6 * A ^ 6) ≤ C₃ / (6 * (1 + γ_low) ^ 6) :=
        div_le_div_of_nonneg_left hC₃ (mul_pos (by norm_num) (pow_pos ha_min 6))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 6) (by norm_num))
      have hr_tot : (M₂ ^ 2 / (4 * A ^ 2) + C₂ / (4 * A ^ 4) + C₃ / (6 * A ^ 6)) * h ^ 2 ≤
          C_up * h ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_up]; linarith) (sq_nonneg h)
      have hmain : (f_high ^ 2 / 2) * h / A ^ 2 - f_low ^ 2 * h / A ^ 2 =
          (f_high ^ 2 / 2 - f_low ^ 2) * h / A ^ 2 := by ring
      dsimp only [A, d1, d2, d3] at hlog_eq ht1 ht2 ht3 hr_tot hmain ⊢
      linarith
  exact ⟨hsm, hL2, hL2_bd, hce_low, hce_up⟩

private lemma zLow_L2_and_condExp_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ}
    {m C₂ C_xi B_sq B_xi : ℝ} (hC₂ : 0 ≤ C₂) (hC_xi : 0 ≤ C_xi)
    {h : ℝ} (hh : 0 ≤ h) (hh_min1 : h ∈ Set.Ioo 0 (min h₀ 1))
    (hmom_h : ∀ k : ℕ,
      (∀ l : ℕ, l ≤ 4 →
        MemLp (fun ω ↦ nonlinearN a f x₀ W h k ω ^ l) 2 P ∧
          ∫ ω, (nonlinearN a f x₀ W h k ω ^ l) ^ 2 ∂P ≤ B_sq) ∧
      ((fun _ ↦ f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) ≤ᵐ[P]
          P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ∧
        P[nonlinearN a f x₀ W h k | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2) ∧
      ((fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
            (f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) - C₂ * h ^ 2) ≤ᵐ[P]
          P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2 | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ 4 * (1 + driftIncrement a h k) ^ 2 *
            (f_high ^ 2 * h + (1 / 2 : ℝ) * nonlinearM2 f_high g_high ^ 2 * h ^ 2) + C₂ * h ^ 2))
    (hxi_h : ∀ k : ℕ,
      let ρ := (1 + driftIncrement a h k) ^ 2
      StronglyMeasurable[gridFiltration ℱ h hh (k + 1)]
        (fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) ∧
      MemLp (fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) 2 P ∧
      ∫ ω, (xiRemainder m ρ (nonlinearN a f x₀ W h k ω)) ^ 2 ∂P ≤ B_xi ∧
      ((fun _ ↦ -(C_xi * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ 3)) ≤ᵐ[P]
          P[fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ∧
        P[fun ω ↦ xiRemainder m ρ (nonlinearN a f x₀ W h k ω) | gridFiltration ℱ h hh k] ≤ᵐ[P]
          fun _ ↦ 0)) :
    let B_log := max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|
    let M₂ := nonlinearM2 f_high g_high
    let C_low := M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
      C_xi / (2 * (1 + γ_low) ^ 3)
    let K_low := B_log + (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 + 1
    (∀ k, StronglyMeasurable[gridFiltration ℱ h hh (k + 1)] (zLowStep a f x₀ W m h k)) ∧
    (∀ k, MemLp (zLowStep a f x₀ W m h k) 2 P) ∧
    (∃ C : ℝ, ∀ k, ∫ ω, (zLowStep a f x₀ W m h k ω) ^ 2 ∂P ≤ C) ∧
    (∀ k, (fun _ ↦ Real.log |1 + driftIncrement a h k| +
        (f_low ^ 2 / 2 - f_high ^ 2) * h / (1 + driftIncrement a h k) ^ 2 -
          C_low * h ^ (3 / 2 : ℝ)) ≤ᵐ[P] P[zLowStep a f x₀ W m h k | gridFiltration ℱ h hh k]) ∧
    (∀ k, P[zLowStep a f x₀ W m h k | gridFiltration ℱ h hh k] ≤ᵐ[P] fun _ ↦ K_low) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh_min1.1, hh_min1.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ≤ 1 := (hh_min1.2.trans_le (min_le_right _ _)).le
  let 𝒢 := gridFiltration ℱ h hh
  let B_log := max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|
  let M₂ := nonlinearM2 f_high g_high
  let C_low := M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
    C_xi / (2 * (1 + γ_low) ^ 3)
  let K_low := B_log + (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 + 1
  have hA_ge : ∀ k, 1 + γ_low ≤ 1 + driftIncrement a h k := fun k ↦ by
    linarith [(ha.2.2.2 h hh_h0 k).1]
  have hA_pos : ∀ k, 0 < 1 + driftIncrement a h k := fun k ↦ ha_min.trans_le (hA_ge k)
  have hlog_abs : ∀ k, |Real.log ((1 + driftIncrement a h k) ^ 2) / 2| ≤ B_log :=
    log_sq_half_abs_le ha hh_h0
  have hsm : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (zLowStep a f x₀ W m h k) := fun k ↦ by
    have hN := stronglyMeasurable_nonlinearN hW a hf.measurable x₀ hh k
    exact (((stronglyMeasurable_const.add (hN.const_mul _)).sub
      ((hN.pow 2).const_mul _)).add ((hxi_h k).1.const_mul _))
  have hL2 : ∀ k, MemLp (zLowStep a f x₀ W m h k) 2 P := fun k ↦ by
    have hm_k := (hmom_h k).1
    have h1 : MemLp (nonlinearN a f x₀ W h k) 2 P := by
      simpa only [pow_one] using (hm_k 1 (by omega)).1
    exact (((memLp_const _).add (h1.const_mul _)).sub
      ((hm_k 2 (by omega)).1.const_mul _)).add ((hxi_h k).2.1.const_mul _)
  have hL2_bd : ∃ C : ℝ, ∀ k, ∫ ω, (zLowStep a f x₀ W m h k ω) ^ 2 ∂P ≤ C := by
    let c1 := 1 / (2 * (1 + γ_low) ^ 2)
    let c2 := 1 / (4 * (1 + γ_low) ^ 4)
    refine ⟨4 * B_log ^ 2 + 4 * (c1 ^ 2 + c2 ^ 2) * B_sq + B_xi, fun k ↦ ?_⟩
    have hm_k := (hmom_h k).1
    have h1 := hm_k 1 (by omega)
    have h2 := hm_k 2 (by omega)
    have hxi_k := hxi_h k
    have hc1_k : 1 / (2 * (1 + driftIncrement a h k) ^ 2) ≤ c1 :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le (hA_ge k) 2) zero_le_two)
    have hc2_k : 1 / (4 * (1 + driftIncrement a h k) ^ 4) ≤ c2 :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le (hA_ge k) 4) (by norm_num))
    have hpw : ∀ ω, (zLowStep a f x₀ W m h k ω) ^ 2 ≤ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 +
        (xiRemainder m ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω)) ^ 2 :=
      fun ω ↦ by
        set x0 := Real.log ((1 + driftIncrement a h k) ^ 2) / 2
        set x1 := (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω
        set x2 := -((4 * (1 + driftIncrement a h k) ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2)
        set x3 := (1 / 2 : ℝ) *
          xiRemainder m ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω)
        have hz_eq : zLowStep a f x₀ W m h k ω = x0 + x1 + x2 + x3 := by
          dsimp only [zLowStep, x0, x1, x2, x3]; ring
        have h4sq : (x0 + x1 + x2 + x3) ^ 2 ≤ 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
          nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x0 - x3),
            sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3)]
        have hx0 : x0 ^ 2 ≤ B_log ^ 2 := by
          rw [← sq_abs x0]; exact pow_le_pow_left₀ (abs_nonneg _) (hlog_abs k) 2
        have hx1 : x1 ^ 2 ≤ c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 := by
          have habs : |x1| ≤ c1 * |nonlinearN a f x₀ W h k ω ^ 1| := by
            dsimp only [x1]; rw [pow_one, abs_mul, ← one_div,
              abs_of_pos (show 0 < 1 / (2 * (1 + driftIncrement a h k) ^ 2) by
                have := hA_pos k; positivity)]
            exact mul_le_mul_of_nonneg_right hc1_k (abs_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc x1 ^ 2 = |x1| ^ 2 := (sq_abs x1).symm
            _ ≤ (c1 * |nonlinearN a f x₀ W h k ω ^ 1|) ^ 2 := hsq
            _ = c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 := by rw [mul_pow, sq_abs]
        have hx2 : x2 ^ 2 ≤ c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 := by
          have habs : |x2| ≤ c2 * |nonlinearN a f x₀ W h k ω ^ 2| := by
            dsimp only [x2]; rw [abs_neg, abs_mul, ← one_div,
              abs_of_pos (show 0 < 1 / (4 * (1 + driftIncrement a h k) ^ 4) by
                have := hA_pos k; positivity)]
            exact mul_le_mul_of_nonneg_right hc2_k (abs_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc x2 ^ 2 = |x2| ^ 2 := (sq_abs x2).symm
            _ ≤ (c2 * |nonlinearN a f x₀ W h k ω ^ 2|) ^ 2 := hsq
            _ = c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 := by rw [mul_pow, sq_abs]
        have hx3 : 4 * x3 ^ 2 =
            (xiRemainder m ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω)) ^ 2 := by
          dsimp only [x3]; ring
        rw [hz_eq]; linarith
    have hi01 : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2) P :=
      (integrable_const _).add ((h1.1.integrable_sq).const_mul _)
    have hi02 : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2) P :=
      hi01.add ((h2.1.integrable_sq).const_mul _)
    have henv : Integrable (fun ω ↦ 4 * B_log ^ 2 +
        4 * c1 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 1) ^ 2 +
        4 * c2 ^ 2 * (nonlinearN a f x₀ W h k ω ^ 2) ^ 2 +
        (xiRemainder m ((1 + driftIncrement a h k) ^ 2)
          (nonlinearN a f x₀ W h k ω)) ^ 2) P :=
      hi02.add (hxi_k.2.1.integrable_sq)
    have hdom := integral_mono ((hL2 k).integrable_sq) henv hpw
    rw [integral_add hi02 (hxi_k.2.1.integrable_sq),
      integral_add hi01 ((h2.1.integrable_sq).const_mul _),
      integral_add (integrable_const _) ((h1.1.integrable_sq).const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul] at hdom
    have hm1 := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 4 * c1 ^ 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ 4 * c2 ^ 2 by positivity)
    have hxi_sq := hxi_k.2.2.1
    linarith
  have hlin : ∀ k, P[zLowStep a f x₀ W m h k | 𝒢 k] =ᵐ[P] fun ω ↦
      Real.log ((1 + driftIncrement a h k) ^ 2) / 2 +
        (2 * (1 + driftIncrement a h k) ^ 2)⁻¹ * P[nonlinearN a f x₀ W h k | 𝒢 k] ω -
        (4 * (1 + driftIncrement a h k) ^ 4)⁻¹ *
          P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω +
        (1 / 2 : ℝ) * P[fun ω' ↦ xiRemainder m ((1 + driftIncrement a h k) ^ 2)
          (nonlinearN a f x₀ W h k ω') | 𝒢 k] ω := fun k ↦ by
    obtain ⟨hm_k, _⟩ := hmom_h k
    have hi1 : Integrable (nonlinearN a f x₀ W h k) P := by
      have hp := ((hm_k 1 (by omega)).1).integrable one_le_two
      simpa only [pow_one] using hp
    have hi2 : Integrable (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) P :=
      ((hm_k 2 (by omega)).1).integrable one_le_two
    have hi_xi : Integrable (fun ω ↦ xiRemainder m ((1 + driftIncrement a h k) ^ 2)
        (nonlinearN a f x₀ W h k ω)) P :=
      (hxi_h k).2.1.integrable one_le_two
    let c0 := Real.log ((1 + driftIncrement a h k) ^ 2) / 2
    let d1 := (2 * (1 + driftIncrement a h k) ^ 2)⁻¹
    let d2 := (4 * (1 + driftIncrement a h k) ^ 4)⁻¹
    have ha_top := condExp_add
      (((integrable_const c0).add (hi1.const_mul d1)).sub (hi2.const_mul d2))
      (hi_xi.const_mul (1 / 2 : ℝ)) (𝒢 k)
    have hs12 := condExp_sub ((integrable_const c0).add (hi1.const_mul d1))
      (hi2.const_mul d2) (𝒢 k)
    have ha01 := condExp_add (integrable_const c0) (hi1.const_mul d1) (𝒢 k)
    have hc0 : P[fun _ : Ω ↦ c0 | 𝒢 k] = fun _ ↦ c0 := condExp_const (𝒢.le k) _
    have hm_c1 := condExp_mul_left_ae (P := P) d1 (nonlinearN a f x₀ W h k) (𝒢 k)
    have hm_c2 := condExp_mul_left_ae (P := P) d2 (fun ω ↦ nonlinearN a f x₀ W h k ω ^ 2) (𝒢 k)
    have hm_xi := condExp_mul_left_ae (P := P) (1 / 2 : ℝ) (fun ω ↦ xiRemainder m
      ((1 + driftIncrement a h k) ^ 2) (nonlinearN a f x₀ W h k ω)) (𝒢 k)
    have heq_Z : zLowStep a f x₀ W m h k =
        ((fun _ ↦ c0) + fun ω ↦ d1 * nonlinearN a f x₀ W h k ω) -
          (fun ω ↦ d2 * nonlinearN a f x₀ W h k ω ^ 2) +
            fun ω ↦ (1 / 2 : ℝ) * xiRemainder m ((1 + driftIncrement a h k) ^ 2)
              (nonlinearN a f x₀ W h k ω) := rfl
    filter_upwards [ha_top, hs12, ha01, hm_c1, hm_c2, hm_xi] with ω ht hs ha0 hc1 hc2 hc3
    simp only [Pi.add_apply, Pi.sub_apply] at ht hs ha0 hc1 hc2 hc3
    rw [heq_Z, ht, hs, ha0, hc0, hc1, hc2, hc3]
  have hce_low : ∀ k, (fun _ ↦ Real.log |1 + driftIncrement a h k| +
        (f_low ^ 2 / 2 - f_high ^ 2) * h / (1 + driftIncrement a h k) ^ 2 -
          C_low * h ^ (3 / 2 : ℝ)) ≤ᵐ[P] P[zLowStep a f x₀ W m h k | 𝒢 k] := fun k ↦ by
    set A := 1 + driftIncrement a h k
    have hAp : 0 < A := hA_pos k
    have hAge : 1 + γ_low ≤ A := hA_ge k
    obtain ⟨_, h1, h2⟩ := hmom_h k
    have hxi_k := hxi_h k
    let d1 := (2 * A ^ 2)⁻¹
    let d2 := (4 * A ^ 4)⁻¹
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; positivity
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; positivity
    filter_upwards [hlin k, h1.1, h2.2, hxi_k.2.2.2.1] with ω hω h1l h2u hxi_l
    rw [hω]
    have hlog_eq : Real.log (A ^ 2) / 2 = Real.log |A| := by
      rw [← sq_abs A, Real.log_pow, Nat.cast_ofNat]; ring
    have ht1 : (f_low ^ 2 / 2) * h / A ^ 2 ≤ d1 * P[nonlinearN a f x₀ W h k | 𝒢 k] ω := by
      have hm := mul_le_mul_of_nonneg_left h1l hd1
      have hdrop : 0 ≤ d1 * ((1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) := by positivity
      have hexp : d1 * (f_low ^ 2 * h + (1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) =
          (f_low ^ 2 / 2) * h / A ^ 2 +
            d1 * ((1 / 2 : ℝ) * nonlinearM1 γ_low f_low ^ 2 * h ^ 2) := by
        dsimp only [d1]; field_simp [hAp.ne']
      dsimp only [A] at hm hdrop hexp ⊢; linarith
    have ht2 : d2 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω ≤
        f_high ^ 2 * h / A ^ 2 + (M₂ ^ 2 / (2 * A ^ 2) + C₂ / (4 * A ^ 4)) * h ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h2u hd2
      have hexp : d2 * (4 * A ^ 2 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) +
          C₂ * h ^ 2) =
          f_high ^ 2 * h / A ^ 2 + (M₂ ^ 2 / (2 * A ^ 2) + C₂ / (4 * A ^ 4)) * h ^ 2 := by
        dsimp only [d2, M₂]; field_simp [hAp.ne']; ring
      dsimp only [A, M₂] at hm hexp ⊢; linarith
    have ht3 : -(C_xi * h ^ (3 / 2 : ℝ) / (2 * A ^ 3)) ≤
        (1 / 2 : ℝ) *
          P[fun ω' ↦ xiRemainder m (A ^ 2) (nonlinearN a f x₀ W h k ω') | 𝒢 k] ω := by
      have hm := mul_le_mul_of_nonneg_left hxi_l (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq_neg : -(C_xi * h ^ (3 / 2 : ℝ) / (2 * A ^ 3)) =
          (1 / 2 : ℝ) * (-(C_xi * h ^ (3 / 2 : ℝ) / A ^ 3)) := by
        field_simp [hAp.ne']
      dsimp only [A] at hm heq_neg ⊢; linarith
    have hh2_le_h32 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hh_min1.1 hh1 (by norm_num)
    have hr1 : M₂ ^ 2 / (2 * A ^ 2) ≤ M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg M₂) (mul_pos two_pos (sq_pos_of_pos ha_min))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 2) zero_le_two)
    have hr2 : C₂ / (4 * A ^ 4) ≤ C₂ / (4 * (1 + γ_low) ^ 4) :=
      div_le_div_of_nonneg_left hC₂ (mul_pos (by norm_num) (pow_pos ha_min 4))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 4) (by norm_num))
    have hr3 : C_xi / (2 * A ^ 3) ≤ C_xi / (2 * (1 + γ_low) ^ 3) :=
      div_le_div_of_nonneg_left hC_xi (mul_pos two_pos (pow_pos ha_min 3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_min.le hAge 3) zero_le_two)
    have hr_h2 : (M₂ ^ 2 / (2 * A ^ 2) + C₂ / (4 * A ^ 4)) * h ^ 2 ≤
        (M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4)) * h ^ (3 / 2 : ℝ) := by
      have hcoef_nn : 0 ≤ M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) :=
        add_nonneg (div_nonneg (sq_nonneg M₂) (by positivity))
          (div_nonneg hC₂ (by positivity))
      calc (M₂ ^ 2 / (2 * A ^ 2) + C₂ / (4 * A ^ 4)) * h ^ 2
          ≤ (M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4)) * h ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add hr1 hr2) (sq_nonneg h)
        _ ≤ (M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4)) * h ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hh2_le_h32 hcoef_nn
    have hr_xi : C_xi * h ^ (3 / 2 : ℝ) / (2 * A ^ 3) ≤
        C_xi / (2 * (1 + γ_low) ^ 3) * h ^ (3 / 2 : ℝ) := by
      rw [show C_xi * h ^ (3 / 2 : ℝ) / (2 * A ^ 3) =
        (C_xi / (2 * A ^ 3)) * h ^ (3 / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hr3 (Real.rpow_nonneg hh _)
    have hr_tot : (M₂ ^ 2 / (2 * A ^ 2) + C₂ / (4 * A ^ 4)) * h ^ 2 +
        C_xi * h ^ (3 / 2 : ℝ) / (2 * A ^ 3) ≤ C_low * h ^ (3 / 2 : ℝ) := by
      have hcl : (M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4)) * h ^ (3 / 2 : ℝ) +
          C_xi / (2 * (1 + γ_low) ^ 3) * h ^ (3 / 2 : ℝ) = C_low * h ^ (3 / 2 : ℝ) := by
        dsimp only [C_low]; ring
      linarith
    have hmain : (f_low ^ 2 / 2) * h / A ^ 2 - f_high ^ 2 * h / A ^ 2 =
        (f_low ^ 2 / 2 - f_high ^ 2) * h / A ^ 2 := by ring
    dsimp only [A, d1, d2] at hlog_eq ht1 ht2 ht3 hr_tot hmain ⊢
    linarith
  have hce_high : ∀ k, P[zLowStep a f x₀ W m h k | 𝒢 k] ≤ᵐ[P] fun _ ↦ K_low := fun k ↦ by
    set A := 1 + driftIncrement a h k
    have hAp : 0 < A := hA_pos k
    have hAge : 1 + γ_low ≤ A := hA_ge k
    obtain ⟨_, h1, _⟩ := hmom_h k
    have hxi_k := hxi_h k
    let d1 := (2 * A ^ 2)⁻¹
    let d2 := (4 * A ^ 4)⁻¹
    have hd1 : 0 ≤ d1 := by dsimp only [d1]; positivity
    have hd2 : 0 ≤ d2 := by dsimp only [d2]; positivity
    have hsq_nonneg_ce : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P]
        P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] :=
      condExp_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
    filter_upwards [hlin k, h1.2, hsq_nonneg_ce, hxi_k.2.2.2.2] with ω hω h1u h2nn hxi_u
    rw [hω]
    have hlog_u : Real.log (A ^ 2) / 2 ≤ B_log := (abs_le.mp (hlog_abs k)).2
    have ht1 : d1 * P[nonlinearN a f x₀ W h k | 𝒢 k] ω ≤
        (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1u hd1
      have hexp : d1 * (f_high ^ 2 * h + (1 / 2 : ℝ) * M₂ ^ 2 * h ^ 2) =
          (f_high ^ 2 * h / 2 + M₂ ^ 2 * h ^ 2 / 4) / A ^ 2 := by
        dsimp only [d1, M₂]; field_simp [hAp.ne']; ring
      have hnum : f_high ^ 2 * h / 2 + M₂ ^ 2 * h ^ 2 / 4 ≤ f_high ^ 2 + M₂ ^ 2 := by
        nlinarith [sq_nonneg f_high, sq_nonneg M₂, pow_le_one₀ hh hh1 (n := 2)]
      have hdiv : (f_high ^ 2 * h / 2 + M₂ ^ 2 * h ^ 2 / 4) / A ^ 2 ≤
          (f_high ^ 2 + M₂ ^ 2) / (1 + γ_low) ^ 2 :=
        (div_le_div_of_nonneg_right hnum (sq_nonneg A)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_min)
            (pow_le_pow_left₀ ha_min.le hAge 2))
      dsimp only [A, M₂] at hm hexp hdiv ⊢; linarith
    have ht2 : 0 ≤ d2 * P[fun ω' ↦ nonlinearN a f x₀ W h k ω' ^ 2 | 𝒢 k] ω :=
      mul_nonneg hd2 h2nn
    have ht3 : (1 / 2 : ℝ) *
        P[fun ω' ↦ xiRemainder m (A ^ 2) (nonlinearN a f x₀ W h k ω') | 𝒢 k] ω ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) hxi_u
    dsimp only [K_low, A, d1, d2] at hlog_u ht1 ht2 ht3 ⊢
    linarith
  exact ⟨hsm, hL2, hL2_bd, hce_low, hce_high⟩

private lemma deterministic_avg_ereal_bounds {a : ℝ → ℝ} {h₀ γ_low γ_high h : ℝ}
    (ha : SatisfiesDriftBound a h₀ γ_low γ_high) (hh : 0 < h) (hh_h0 : h ∈ Set.Ioo 0 h₀)
    (f_low f_high C_up C_low : ℝ) :
    let logTerm (n : ℕ) :=
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h
    let invSqTerm (n : ℕ) :=
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2
    let upperVal : ℝ := Filter.limsup logTerm atTop +
      (f_high ^ 2 / 2) * Filter.limsup invSqTerm atTop -
      f_low ^ 2 * Filter.liminf invSqTerm atTop + C_up * h
    let lowerVal : ℝ := Filter.liminf logTerm atTop +
      (f_low ^ 2 / 2) * Filter.liminf invSqTerm atTop -
      f_high ^ 2 * Filter.limsup invSqTerm atTop - C_low * Real.sqrt h
    let u_seq (k : ℕ) : ℝ := Real.log |1 + driftIncrement a h k| +
      (f_high ^ 2 / 2 - f_low ^ 2) * h / (1 + driftIncrement a h k) ^ 2 + C_up * h ^ 2
    let l_seq (k : ℕ) : ℝ := Real.log |1 + driftIncrement a h k| +
      (f_low ^ 2 / 2 - f_high ^ 2) * h / (1 + driftIncrement a h k) ^ 2 -
        C_low * h ^ (3 / 2 : ℝ)
    erealLimsup (fun n ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, u_seq k) atTop ≤
        (upperVal : EReal) ∧
      (lowerVal : EReal) ≤
        erealLiminf (fun n ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, l_seq k) atTop := by
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  let B_log : ℝ := max |Real.log (1 + γ_low)| |Real.log (1 + γ_high)|
  let logTerm : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h
  let invSqTerm : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2
  have hA_ge : ∀ k, 1 + γ_low ≤ 1 + driftIncrement a h k := fun k ↦ by
    linarith [(ha.2.2.2 h hh_h0 k).1]
  have hlogTerm_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ logTerm n ∧ logTerm n ≤ B :=
    eventually_bdd_avg_of_term_bdd (L := -(B_log / h)) (U := B_log / h) fun k ↦ by
      have habs : abs (Real.log |1 + driftIncrement a h k|) ≤ B_log := by
        have heq : Real.log ((1 + driftIncrement a h k) ^ 2) / 2 =
            Real.log |1 + driftIncrement a h k| := by
          rw [← sq_abs (1 + driftIncrement a h k), Real.log_pow, Nat.cast_ofNat]; ring
        rw [← heq]; exact log_sq_half_abs_le ha hh_h0 k
      have hb := abs_le.mp habs
      exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right hb.1 hh.le,
        div_le_div_of_nonneg_right hb.2 hh.le⟩
  have hinvSq_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ invSqTerm n ∧ invSqTerm n ≤ B :=
    eventually_bdd_avg_of_term_bdd (L := 0) (U := 1 / (1 + γ_low) ^ 2) fun k ↦ by
      refine ⟨by positivity, one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ ha_min.le (hA_ge k) 2)⟩
  let u_seq : ℕ → ℝ := fun k ↦ Real.log |1 + driftIncrement a h k| +
    (f_high ^ 2 / 2 - f_low ^ 2) * h / (1 + driftIncrement a h k) ^ 2 + C_up * h ^ 2
  let l_seq : ℕ → ℝ := fun k ↦ Real.log |1 + driftIncrement a h k| +
    (f_low ^ 2 / 2 - f_high ^ 2) * h / (1 + driftIncrement a h k) ^ 2 -
      C_low * h ^ (3 / 2 : ℝ)
  let u_avg : ℕ → ℝ := fun n ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, u_seq k
  let l_avg : ℕ → ℝ := fun n ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, l_seq k
  have hu_avg_eq : ∀ᶠ n : ℕ in atTop, u_avg n =
      (logTerm n + (f_high ^ 2 / 2) * invSqTerm n - f_low ^ 2 * invSqTerm n) + C_up * h := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [u_avg, u_seq, logTerm, invSqTerm]; rw [gridTime_def]
    have hsplit : ∑ k ∈ Finset.range n,
          (Real.log |1 + driftIncrement a h k| +
            (f_high ^ 2 / 2 - f_low ^ 2) * h / (1 + driftIncrement a h k) ^ 2 + C_up * h ^ 2) =
        (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) +
          ((f_high ^ 2 / 2 - f_low ^ 2) * h) *
            (∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) +
          (n : ℝ) * (C_up * h ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hlog_div : ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h =
        (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) / h :=
      (Finset.sum_div _ _ _).symm
    rw [hsplit, hlog_div]
    field_simp [hn_pos.ne', hh.ne']
    ring
  have hl_avg_eq : ∀ᶠ n : ℕ in atTop, l_avg n =
      (logTerm n + (f_low ^ 2 / 2) * invSqTerm n - f_high ^ 2 * invSqTerm n) +
        (-(C_low * Real.sqrt h)) := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [l_avg, l_seq, logTerm, invSqTerm]; rw [gridTime_def]
    have hsplit : ∑ k ∈ Finset.range n,
          (Real.log |1 + driftIncrement a h k| +
            (f_low ^ 2 / 2 - f_high ^ 2) * h / (1 + driftIncrement a h k) ^ 2 -
              C_low * h ^ (3 / 2 : ℝ)) =
        (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) +
          ((f_low ^ 2 / 2 - f_high ^ 2) * h) *
            (∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) -
          (n : ℝ) * (C_low * h ^ (3 / 2 : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hlog_div : ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h =
        (∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) / h :=
      (Finset.sum_div _ _ _).symm
    have h32_div : h ^ (3 / 2 : ℝ) / h = Real.sqrt h := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one h]
      rw [← Real.rpow_sub hh]; congr 1; norm_num
    rw [hsplit, hlog_div]
    have hcalc : 1 / ((n : ℝ) * h) *
        ((∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) +
          (f_low ^ 2 / 2 - f_high ^ 2) * h *
            (∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) -
          (n : ℝ) * (C_low * h ^ (3 / 2 : ℝ))) =
        1 / (n : ℝ) * ((∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k|) / h) +
          (f_low ^ 2 / 2 - f_high ^ 2) *
            (1 / (n : ℝ) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) -
          C_low * (h ^ (3 / 2 : ℝ) / h) := by
      field_simp [hn_pos.ne', hh.ne']
    rw [hcalc, h32_div]; ring
  let upperVal : ℝ := Filter.limsup logTerm atTop +
    (f_high ^ 2 / 2) * Filter.limsup invSqTerm atTop -
    f_low ^ 2 * Filter.liminf invSqTerm atTop + C_up * h
  let lowerVal : ℝ := Filter.liminf logTerm atTop +
    (f_low ^ 2 / 2) * Filter.liminf invSqTerm atTop -
    f_high ^ 2 * Filter.limsup invSqTerm atTop - C_low * Real.sqrt h
  refine ⟨?_, ?_⟩
  · let p1 : ℕ → ℝ := fun n ↦ (f_high ^ 2 / 2) * invSqTerm n
    let p2 : ℕ → ℝ := fun n ↦ f_low ^ 2 * invSqTerm n
    obtain ⟨Ai, Bi, hAi⟩ := hinvSq_bdd
    have hp1_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p1 n ∧ p1 n ≤ B :=
      ⟨(f_high ^ 2 / 2) * Ai, (f_high ^ 2 / 2) * Bi, hAi.mono fun _ h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
          mul_le_mul_of_nonneg_left h.2 (by positivity)⟩⟩
    have hp2_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p2 n ∧ p2 n ≤ B :=
      ⟨f_low ^ 2 * Ai, f_low ^ 2 * Bi, hAi.mono fun _ h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
          mul_le_mul_of_nonneg_left h.2 (by positivity)⟩⟩
    obtain ⟨Al, Bl, hAl⟩ := hlogTerm_bdd
    obtain ⟨Ap1, Bp1, hAp1⟩ := hp1_bdd
    obtain ⟨Ap2, Bp2, hAp2⟩ := hp2_bdd
    have hinvSq_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ invSqTerm n ∧ invSqTerm n ≤ B :=
      ⟨Ai, Bi, hAi⟩
    have hlogTerm_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ logTerm n ∧ logTerm n ≤ B :=
      ⟨Al, Bl, hAl⟩
    have hp1_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p1 n ∧ p1 n ≤ B := ⟨Ap1, Bp1, hAp1⟩
    have hp2_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p2 n ∧ p2 n ≤ B := ⟨Ap2, Bp2, hAp2⟩
    have hsum1_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop,
        A ≤ (logTerm + p1) n ∧ (logTerm + p1) n ≤ B :=
      ⟨Al + Ap1, Bl + Bp1, (hAl.and hAp1).mono fun _ ⟨h1, h2⟩ ↦
        ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩⟩
    have hcore_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop,
        A ≤ (logTerm + p1 - p2) n ∧ (logTerm + p1 - p2) n ≤ B :=
      ⟨Al + Ap1 - Bp2, Bl + Bp1 - Ap2, ((hAl.and hAp1).and hAp2).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦
        ⟨by change _ ≤ logTerm _ + p1 _ - p2 _; linarith,
          by change logTerm _ + p1 _ - p2 _ ≤ _; linarith⟩⟩
    rw [erealLimsup_congr hu_avg_eq, erealLimsup_add_const]
    have hcore_eq : erealLimsup (fun n ↦ logTerm n + p1 n - p2 n) atTop =
        ((Filter.limsup (logTerm + p1 - p2) atTop : ℝ) : EReal) :=
      erealLimsup_eq_coe_limsup hcore_bdd
    rw [hcore_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hs1 := limsup_sub_le_of_eventually_bdd hsum1_bdd hp2_bdd'
    have hs2 := limsup_add_le_of_eventually_bdd hlogTerm_bdd' hp1_bdd'
    have hm1 := limsup_const_mul_nonneg (c := f_high ^ 2 / 2) (by positivity) hinvSq_bdd'
    have hm2 := liminf_const_mul_nonneg (c := f_low ^ 2) (by positivity) hinvSq_bdd'
    dsimp only [upperVal, p1, p2] at hs1 hs2 hm1 hm2 ⊢
    linarith
  · let p1 : ℕ → ℝ := fun n ↦ (f_low ^ 2 / 2) * invSqTerm n
    let p2 : ℕ → ℝ := fun n ↦ f_high ^ 2 * invSqTerm n
    obtain ⟨Ai, Bi, hAi⟩ := hinvSq_bdd
    have hp1_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p1 n ∧ p1 n ≤ B :=
      ⟨(f_low ^ 2 / 2) * Ai, (f_low ^ 2 / 2) * Bi, hAi.mono fun _ h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
          mul_le_mul_of_nonneg_left h.2 (by positivity)⟩⟩
    have hp2_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p2 n ∧ p2 n ≤ B :=
      ⟨f_high ^ 2 * Ai, f_high ^ 2 * Bi, hAi.mono fun _ h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),
          mul_le_mul_of_nonneg_left h.2 (by positivity)⟩⟩
    obtain ⟨Al, Bl, hAl⟩ := hlogTerm_bdd
    obtain ⟨Ap1, Bp1, hAp1⟩ := hp1_bdd
    obtain ⟨Ap2, Bp2, hAp2⟩ := hp2_bdd
    have hinvSq_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ invSqTerm n ∧ invSqTerm n ≤ B :=
      ⟨Ai, Bi, hAi⟩
    have hlogTerm_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ logTerm n ∧ logTerm n ≤ B :=
      ⟨Al, Bl, hAl⟩
    have hp1_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p1 n ∧ p1 n ≤ B := ⟨Ap1, Bp1, hAp1⟩
    have hp2_bdd' : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ p2 n ∧ p2 n ≤ B := ⟨Ap2, Bp2, hAp2⟩
    have hsum1_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop,
        A ≤ (logTerm + p1) n ∧ (logTerm + p1) n ≤ B :=
      ⟨Al + Ap1, Bl + Bp1, (hAl.and hAp1).mono fun _ ⟨h1, h2⟩ ↦
        ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩⟩
    have hcore_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop,
        A ≤ (logTerm + p1 - p2) n ∧ (logTerm + p1 - p2) n ≤ B :=
      ⟨Al + Ap1 - Bp2, Bl + Bp1 - Ap2, ((hAl.and hAp1).and hAp2).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦
        ⟨by change _ ≤ logTerm _ + p1 _ - p2 _; linarith,
          by change logTerm _ + p1 _ - p2 _ ≤ _; linarith⟩⟩
    rw [erealLiminf_congr hl_avg_eq, erealLiminf_add_const]
    have hcore_eq : erealLiminf (fun n ↦ logTerm n + p1 n - p2 n) atTop =
        ((Filter.liminf (logTerm + p1 - p2) atTop : ℝ) : EReal) :=
      erealLiminf_eq_coe_liminf hcore_bdd
    rw [hcore_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hs1 := liminf_sub_ge_of_eventually_bdd hsum1_bdd hp2_bdd'
    have hs2 := liminf_add_ge_of_eventually_bdd hlogTerm_bdd' hp1_bdd'
    have hm1 := liminf_const_mul_nonneg (c := f_low ^ 2 / 2) (by positivity) hinvSq_bdd'
    have hm2 := limsup_const_mul_nonneg (c := f_high ^ 2) (by positivity) hinvSq_bdd'
    dsimp only [lowerVal, p1, p2] at hs1 hs2 hm1 hm2 ⊢
    linarith

/-- **Two-sided almost-sure Lyapunov exponent bounds for the nonlinear Milstein scheme** (`Thm3`):
under `SatisfiesDriftBound a h₀ γ_low γ_high` (which automatically implies
`HasFiniteDriftLyapunov a`) and `SatisfiesAssumptionF f γ_low f_low f_high g_high`, for any
nonzero initial value `x₀ ≠ 0`, there exist a step-size threshold `0 < h_star < 1` and constants
`C_up, C_low ≥ 0` such that for every `h ∈ (0, h_star)` and almost every `ω`, the discrete
Lyapunov exponents of `nonlinearMilsteinGrid` satisfy both the extended-real (`erealLimsup` /
`erealLiminf`) and real (`Filter.limsup` / `Filter.liminf`) two-sided estimates with `O(h)` upper
remainder and `O(h^{1/2})` lower remainder. -/
theorem thm3_nonlinear_as_lyapunov_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    {a : ℝ → ℝ} {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high)
    {f : ℝ → ℝ → ℝ} {f_low f_high g_high : ℝ}
    (hf : SatisfiesAssumptionF f γ_low f_low f_high g_high) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ h_star ∈ Set.Ioo (0 : ℝ) 1, ∃ C_up ≥ 0, ∃ C_low ≥ 0,
      ∀ h ∈ Set.Ioo 0 h_star, ∀ᵐ ω ∂P,
        let logTerm (n : ℕ) :=
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h
        let invSqTerm (n : ℕ) :=
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2
        let upperVal : ℝ := Filter.limsup logTerm atTop +
          (f_high ^ 2 / 2) * Filter.limsup invSqTerm atTop -
          f_low ^ 2 * Filter.liminf invSqTerm atTop + C_up * h
        let lowerVal : ℝ := Filter.liminf logTerm atTop +
          (f_low ^ 2 / 2) * Filter.liminf invSqTerm atTop -
          f_high ^ 2 * Filter.limsup invSqTerm atTop - C_low * Real.sqrt h
        erealLimsup (fun n : ℕ ↦
            (1 / gridTime h n) * Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop ≤
          (upperVal : EReal) ∧
        (lowerVal : EReal) ≤
          erealLiminf (fun n : ℕ ↦
            (1 / gridTime h n) * Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop ∧
        Filter.limsup (fun n : ℕ ↦
            (1 / gridTime h n) * Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop ≤
          upperVal ∧
        lowerVal ≤
          Filter.liminf (fun n : ℕ ↦
            (1 / gridTime h n) * Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_min : 0 < 1 + γ_low := by linarith [ha.2.2.1]
  have ha_low : SatisfiesDriftLowerBound a h₀ γ_low :=
    ⟨ha.1, ha.2.1, ha.2.2.1, fun h hh k ↦ (ha.2.2.2 h hh k).1⟩
  set m := nonlinearMThreshold γ_low + 1
  have hm_gt : nonlinearMThreshold γ_low < m := by dsimp only [m]; linarith
  obtain ⟨hm1, hth_pos⟩ := one_lt_and_nonlinearStepThreshold_pos ha.2.2.1 hf.nonlinearM2_pos hm_gt
  set h_raw := min (min h₀ 1) (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)
  have hh_raw_pos : 0 < h_raw := lt_min (lt_min ha.2.1 zero_lt_one) hth_pos
  set h_star := min h_raw (1 / 2 : ℝ)
  have hh_star_mem : h_star ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hh_raw_pos (by norm_num), by
    calc h_star ≤ 1 / 2 := min_le_right _ _
      _ < 1 := by norm_num⟩
  let M₂ := nonlinearM2 f_high g_high
  obtain ⟨C₂, C₃, B_sq, hC₂, hC₃, _, hmom⟩ :=
    condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  obtain ⟨C_xi, B_xi, hC_xi, _, hxi⟩ :=
    condExp_and_lem4_3_xiRemainder_bounds hW ha hf hx₀ hm1
  let C_up : ℝ := M₂ ^ 2 / (4 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
    C₃ / (6 * (1 + γ_low) ^ 6)
  let C_low : ℝ := M₂ ^ 2 / (2 * (1 + γ_low) ^ 2) + C₂ / (4 * (1 + γ_low) ^ 4) +
    C_xi / (2 * (1 + γ_low) ^ 3)
  refine ⟨h_star, hh_star_mem, C_up, by positivity, C_low, by positivity, fun h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  have hh_le_raw : h < h_raw := hh.2.trans_le (min_le_left _ _)
  have hh_min1 : h ∈ Set.Ioo 0 (min h₀ 1) :=
    ⟨hh.1, hh_le_raw.trans_le (min_le_left _ _)⟩
  have hh_h0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh_min1.2.trans_le (min_le_left _ _)⟩
  have hh_cut : h ∈ Set.Ioo 0
      (min h₀ (nonlinearStepThreshold γ_low (nonlinearM2 f_high g_high) m)) :=
    ⟨hh.1, lt_min hh_h0.2 (hh_le_raw.trans_le (min_le_right _ _))⟩
  obtain ⟨hup_sm, hup_L2, hup_bd, hup_ce_l, hup_ce_u⟩ := zUp_L2_and_condExp_bounds hW ha hf
    hC₂ hC₃ hh0 hh_min1 (B_sq := B_sq) (x₀ := x₀) fun k ↦
      ⟨(hmom hh0 hh_min1 k).1, (hmom hh0 hh_min1 k).2.2.1, (hmom hh0 hh_min1 k).2.2.2.1,
        (hmom hh0 hh_min1 k).2.2.2.2⟩
  obtain ⟨hlow_sm, hlow_L2, hlow_bd, hlow_ce_l, hlow_ce_u⟩ := zLow_L2_and_condExp_bounds hW ha hf
    hC₂ hC_xi hh0 hh_min1 (B_sq := B_sq) (B_xi := B_xi) (x₀ := x₀) (m := m)
    (fun k ↦ ⟨(hmom hh0 hh_min1 k).1, (hmom hh0 hh_min1 k).2.2.1, (hmom hh0 hh_min1 k).2.2.2.1⟩)
    (fun k ↦ ⟨(hxi hh0 hh_min1 k).1, (hxi hh0 hh_min1 k).2.1, (hxi hh0 hh_min1 k).2.2.1,
      (hxi hh0 hh_min1 k).2.2.2.1⟩)
  have hslln_up := ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd hh.1
    (gridFiltration ℱ h hh0) hup_sm hup_L2 hup_bd hup_ce_l hup_ce_u
  have hslln_low := ae_erealLimsup_le_and_erealLiminf_ge_gridTime_of_condExp_bdd hh.1
    (gridFiltration ℱ h hh0) hlow_sm hlow_L2 hlow_bd hlow_ce_l hlow_ce_u
  obtain ⟨hu_ereal_le, hl_ereal_ge⟩ :=
    deterministic_avg_ereal_bounds ha hh.1 hh_h0 f_low f_high C_up C_low
  have hinit_zero : Tendsto (fun n : ℕ ↦ (1 / gridTime h n) * Real.log |x₀|) atTop (𝓝 0) := by
    have hgt : Tendsto (gridTime h) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hh.1 tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ 1 / gridTime h n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hgt).congr fun n ↦ (one_div _).symm
    simpa only [zero_mul] using hinv.mul_const (Real.log |x₀|)
  let logTerm (n : ℕ) :=
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, Real.log |1 + driftIncrement a h k| / h
  let invSqTerm (n : ℕ) :=
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2
  let upperVal : ℝ := Filter.limsup logTerm atTop +
    (f_high ^ 2 / 2) * Filter.limsup invSqTerm atTop -
    f_low ^ 2 * Filter.liminf invSqTerm atTop + C_up * h
  let lowerVal : ℝ := Filter.liminf logTerm atTop +
    (f_low ^ 2 / 2) * Filter.liminf invSqTerm atTop -
    f_high ^ 2 * Filter.limsup invSqTerm atTop - C_low * Real.sqrt h
  filter_upwards [hslln_up, hslln_low] with ω hω_up hω_low
  let lyap : ℕ → ℝ := fun n ↦
    (1 / gridTime h n) * Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|
  have hpw_sand : ∀ n : ℕ, 0 < n →
      (1 / gridTime h n) * ∑ k ∈ Finset.range n, zLowStep a f x₀ W m h k ω +
          (1 / gridTime h n) * Real.log |x₀| ≤ lyap n ∧
        lyap n ≤ (1 / gridTime h n) * ∑ k ∈ Finset.range n, zUpStep a f x₀ W h k ω +
          (1 / gridTime h n) * Real.log |x₀| := fun n hn ↦ by
    have hgt_pos : 0 < gridTime h n := mul_pos (Nat.cast_pos.mpr hn) hh.1
    have hlog_id := log_abs_nonlinearMilsteinGrid_eq ha_low hf hx₀ hm_gt W hh_cut n ω
    have hstep_bds : ∀ k ∈ Finset.range n,
        zLowStep a f x₀ W m h k ω ≤ (1 / 2 : ℝ) *
            Real.log ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ∧
          (1 / 2 : ℝ) *
            Real.log ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ≤
              zUpStep a f x₀ W h k ω := fun k _ ↦ by
      set A := 1 + driftIncrement a h k
      have hA_pos : 0 < A := by dsimp only [A]; linarith [(ha.2.2.2 h hh_h0 k).1]
      have hAne : A ≠ 0 := hA_pos.ne'
      have hρ : 0 < A ^ 2 := sq_pos_of_pos hA_pos
      have hN_gt := lem4_1_nonlinearN_gt ha_low hf hx₀ hm_gt W hh_cut k ω
      have hρx : -(A ^ 2) < nonlinearN a f x₀ W h k ω := by
        have hm0 : 0 < m := by linarith
        have hlt_neg : -(A ^ 2) < -(m - 1) / m * A ^ 2 := by
          have : -(m - 1) / m * A ^ 2 - -(A ^ 2) = A ^ 2 / m := by
            field_simp [hm0.ne']; ring
          linarith [div_pos hρ hm0]
        exact hlt_neg.trans hN_gt
      have hup_log := log_sq_add_le hA_pos hρx
      have hlow_log := log_sq_add_ge_xiRemainder hA_pos hm1 hN_gt
      have hlogA : 2 * Real.log A = Real.log (A ^ 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]
      refine ⟨?_, ?_⟩
      · have hm_half := mul_le_mul_of_nonneg_left hlow_log (by norm_num : (0 : ℝ) ≤ 1 / 2)
        refine (le_of_eq ?_).trans hm_half
        dsimp only [zLowStep]
        change Real.log (A ^ 2) / 2 + (2 * A ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω -
            (4 * A ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2 +
            (1 / 2 : ℝ) * xiRemainder m (A ^ 2) (nonlinearN a f x₀ W h k ω) =
          (1 / 2 : ℝ) * (2 * Real.log A + nonlinearN a f x₀ W h k ω / A ^ 2 -
            nonlinearN a f x₀ W h k ω ^ 2 / (2 * A ^ 4) +
            xiRemainder m (A ^ 2) (nonlinearN a f x₀ W h k ω))
        rw [← hlogA]; field_simp [hAne]; ring
      · have hm_half := mul_le_mul_of_nonneg_left hup_log (by norm_num : (0 : ℝ) ≤ 1 / 2)
        refine hm_half.trans_eq ?_
        dsimp only [zUpStep]
        change (1 / 2 : ℝ) * (2 * Real.log A + nonlinearN a f x₀ W h k ω / A ^ 2 -
            nonlinearN a f x₀ W h k ω ^ 2 / (2 * A ^ 4) +
            nonlinearN a f x₀ W h k ω ^ 3 / (3 * A ^ 6)) =
          Real.log (A ^ 2) / 2 + (2 * A ^ 2)⁻¹ * nonlinearN a f x₀ W h k ω -
            (4 * A ^ 4)⁻¹ * nonlinearN a f x₀ W h k ω ^ 2 +
            (6 * A ^ 6)⁻¹ * nonlinearN a f x₀ W h k ω ^ 3
        rw [← hlogA]; field_simp [hAne]; ring
    have hsum_low : ∑ k ∈ Finset.range n, zLowStep a f x₀ W m h k ω ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
          Real.log ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hstep_bds k hk).1
    have hsum_up : (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
          Real.log ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ≤
        ∑ k ∈ Finset.range n, zUpStep a f x₀ W h k ω := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (hstep_bds k hk).2
    dsimp only [lyap]; rw [hlog_id, mul_add]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hsum_low (one_div_nonneg.mpr hgt_pos.le)],
      by linarith [mul_le_mul_of_nonneg_left hsum_up (one_div_nonneg.mpr hgt_pos.le)]⟩
  have hlyap_ereal_up : erealLimsup lyap atTop ≤ (upperVal : EReal) := by
    have hle1 : erealLimsup lyap atTop ≤
        erealLimsup (fun n ↦ (1 / gridTime h n) * ∑ k ∈ Finset.range n, zUpStep a f x₀ W h k ω +
          (1 / gridTime h n) * Real.log |x₀|) atTop :=
      erealLimsup_mono ((eventually_gt_atTop 0).mono fun n hn ↦ (hpw_sand n hn).2)
    rw [erealLimsup_add_tendsto_zero hinit_zero] at hle1
    exact (hle1.trans hω_up.1).trans hu_ereal_le
  have hlyap_ereal_low : (lowerVal : EReal) ≤ erealLiminf lyap atTop := by
    have hge1 : erealLiminf (fun n ↦ (1 / gridTime h n) *
          ∑ k ∈ Finset.range n, zLowStep a f x₀ W m h k ω +
          (1 / gridTime h n) * Real.log |x₀|) atTop ≤ erealLiminf lyap atTop :=
      erealLiminf_mono ((eventually_gt_atTop 0).mono fun n hn ↦ (hpw_sand n hn).1)
    rw [erealLiminf_add_tendsto_zero hinit_zero] at hge1
    exact hl_ereal_ge.trans (hω_low.2.trans hge1)
  have hlyap_bdd : ∃ A B : ℝ, ∀ᶠ n : ℕ in atTop, A ≤ lyap n ∧ lyap n ≤ B := by
    have hlt_up : erealLimsup lyap atTop < ((upperVal + 1 : ℝ) : EReal) :=
      hlyap_ereal_up.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hgt_low : ((lowerVal - 1 : ℝ) : EReal) < erealLiminf lyap atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hlyap_ereal_low
    refine ⟨lowerVal - 1, upperVal + 1,
      ((Filter.eventually_lt_of_lt_liminf hgt_low).and
        (Filter.eventually_lt_of_limsup_lt hlt_up)).mono fun n ⟨hl, hu⟩ ↦
        ⟨(EReal.coe_lt_coe_iff.mp hl).le, (EReal.coe_lt_coe_iff.mp hu).le⟩⟩
  have hreal_up : Filter.limsup lyap atTop ≤ upperVal := by
    rw [← EReal.coe_le_coe_iff, ← erealLimsup_eq_coe_limsup hlyap_bdd]
    exact hlyap_ereal_up
  have hreal_low : lowerVal ≤ Filter.liminf lyap atTop := by
    rw [← EReal.coe_le_coe_iff, ← erealLiminf_eq_coe_liminf hlyap_bdd]
    exact hlyap_ereal_low
  exact ⟨hlyap_ereal_up, hlyap_ereal_low, hreal_up, hreal_low⟩

end AlmostSureLyapunov

end Papers.arxiv_2608_09756
end
