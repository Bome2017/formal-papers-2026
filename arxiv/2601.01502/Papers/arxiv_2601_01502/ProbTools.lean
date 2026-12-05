module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.WassersteinTraj
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalExpectation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Probability and Analytical Tools for Multiscale Experience Replay

Reusable analytical, conditional-expectation, total-variation, and `1`-Wasserstein trajectory
coupling estimates supporting the convergence and i.i.d.-emulation analysis of Multiscale
Experience Replay (MER).

## Main declarations

* `Papers.arxiv_2601_01502.exp_le_one_add_mul_of_le`,
  `Papers.arxiv_2601_01502.inv_one_add_mul_pow_le_rpow_neg`,
  `Papers.arxiv_2601_01502.one_add_div_pow_le_exp`,
  `Papers.arxiv_2601_01502.one_add_div_rpow_le_exp`,
  `Papers.arxiv_2601_01502.exp_five_eighths_lt_two`: exponential and logarithmic bounds.
* `Papers.arxiv_2601_01502.mixing_norm_bound`,
  `Papers.arxiv_2601_01502.mixing_inner_prod_bound`,
  `Papers.arxiv_2601_01502.bias_variance_bound_det`,
  `Papers.arxiv_2601_01502.bias_variance_bound_meas`: conditional bias and bias-variance bounds.
* `Papers.arxiv_2601_01502.norm_integral_sub_integral_le_mul_tvDist`: total-variation integral
  difference bound.
* Re-exported from `Papers.arxiv_2601_01502.WassersteinTraj`:
  `Papers.arxiv_2601_01502.wassersteinEDist_pow_le`,
  `Papers.arxiv_2601_01502.markovChainLaw_map_subsample`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_stationary`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_comp`,
  `Papers.arxiv_2601_01502.wasserstein_markov_traj_bound_lp2`,
  `Papers.arxiv_2601_01502.abs_integral_sub_integral_le_of_lipschitzWith`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2601_01502

/-! ### Elementary Real Exponential and Logarithmic Bounds -/

section RealBounds

/-- For `0 ≤ x ≤ 3 / 256`, `Real.exp x ≤ 1 + (259 / 256) * x`. -/
theorem exp_le_one_add_mul_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 256) :
    Real.exp x ≤ 1 + (259 / 256 : ℝ) * x := by
  have habs : |x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hbound := (abs_sub_le_iff.1 (Real.abs_exp_sub_one_sub_id_le habs)).1
  nlinarith

/-- For `2 ≤ T` and `0 ≤ p` with `p * Real.log T / T ≤ 3 / 256`,
`(1 + (259 / 256 : ℝ) * (p * Real.log T / T))⁻¹ ^ T ≤ (T : ℝ) ^ (-p)`. -/
theorem inv_one_add_mul_pow_le_rpow_neg {T : ℕ} (hT : 2 ≤ T) {p : ℝ} (hp : 0 ≤ p)
    (hstep : p * Real.log T / T ≤ 3 / 256) :
    (1 + (259 / 256 : ℝ) * (p * Real.log T / T))⁻¹ ^ T ≤ (T : ℝ) ^ (-p) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hexp := exp_le_one_add_mul_of_le (by positivity) hstep
  have hinv : (1 + (259 / 256 : ℝ) * (p * Real.log T / T))⁻¹ ≤
      Real.exp (-(p * Real.log T / T)) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hexp
  calc (1 + (259 / 256 : ℝ) * (p * Real.log T / T))⁻¹ ^ T
      ≤ Real.exp (-(p * Real.log T / T)) ^ T := pow_le_pow_left₀ (by positivity) hinv T
    _ = Real.exp ((T : ℝ) * (-(p * Real.log T / T))) := (Real.exp_nat_mul _ T).symm
    _ = Real.exp (Real.log T * (-p)) := by congr 1; field_simp [hT_pos.ne']
    _ = (T : ℝ) ^ (-p) := (Real.rpow_def_of_pos hT_pos (-p)).symm

/-- For `0 ≤ a` and `1 ≤ n`, `(1 + a / n) ^ n ≤ Real.exp a`. -/
theorem one_add_div_pow_le_exp {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    (1 + a / n) ^ n ≤ Real.exp a := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 + a / n) ^ n ≤ Real.exp (a / n) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a / n)]) n
    _ = Real.exp ((n : ℝ) * (a / n)) := (Real.exp_nat_mul (a / n) n).symm
    _ = Real.exp a := by rw [mul_div_cancel₀ a hn_pos.ne']

/-- For `0 ≤ a` and `0 < r`, `(1 + a / r) ^ r ≤ Real.exp a`. -/
theorem one_add_div_rpow_le_exp {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (1 + a / r) ^ r ≤ Real.exp a := by
  calc (1 + a / r) ^ r ≤ Real.exp (a / r) ^ r :=
        Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (a / r)]) hr.le
    _ = Real.exp (a / r * r) := (Real.exp_mul (a / r) r).symm
    _ = Real.exp a := by rw [div_mul_cancel₀ a hr.ne']

/-- The numerical exponential bound `Real.exp (5 / 8) < 2`. -/
theorem exp_five_eighths_lt_two : Real.exp (5 / 8 : ℝ) < 2 := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp]
  linarith [Real.log_two_gt_d9]

end RealBounds

/-! ### Conditional Bias and Bias-Variance Decomposition -/

section ConditionalBiasVariance

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsq := mul_self_le_mul_self (norm_nonneg _) (norm_add_le u v)
  simp only [sq] at hsq ⊢; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Pointwise norm bound for conditional operator bias via the triangle inequality. -/
theorem mixing_norm_bound {E : Type*} [SeminormedAddCommGroup E]
    {fx condExpX fxStar condExpXStar x xStar : E} {CB CM ρ : ℝ} {k : ℕ}
    (hdiff : ‖fx - condExpX - fxStar + condExpXStar‖ ≤ CB * ρ ^ k * ‖x - xStar‖)
    (hstar : ‖fxStar - condExpXStar‖ ≤ CM * ρ ^ k) :
    ‖fx - condExpX‖ ≤ CM * ρ ^ k + CB * ρ ^ k * ‖x - xStar‖ := by
  have hid : fx - condExpX =
      (fx - condExpX - fxStar + condExpXStar) + (fxStar - condExpXStar) := by abel
  calc ‖fx - condExpX‖
      = ‖(fx - condExpX - fxStar + condExpXStar) + (fxStar - condExpXStar)‖ := congrArg norm hid
    _ ≤ ‖fx - condExpX - fxStar + condExpXStar‖ + ‖fxStar - condExpXStar‖ := norm_add_le _ _
    _ ≤ CB * ρ ^ k * ‖x - xStar‖ + CM * ρ ^ k := add_le_add hdiff hstar
    _ = CM * ρ ^ k + CB * ρ ^ k * ‖x - xStar‖ := add_comm _ _

/-- Almost-everywhere norm bound for conditional operator bias. -/
theorem mixing_norm_bound_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {fx condExpX fxStar condExpXStar x : Ω → E} {xStar : E} {CB CM ρ : ℝ} {k : ℕ}
    (hdiff : ∀ᵐ ω ∂P,
      ‖fx ω - condExpX ω - fxStar ω + condExpXStar ω‖ ≤ CB * ρ ^ k * ‖x ω - xStar‖)
    (hstar : ∀ᵐ ω ∂P, ‖fxStar ω - condExpXStar ω‖ ≤ CM * ρ ^ k) :
    ∀ᵐ ω ∂P, ‖fx ω - condExpX ω‖ ≤ CM * ρ ^ k + CB * ρ ^ k * ‖x ω - xStar‖ :=
  (hdiff.and hstar).mono fun _ h ↦ mixing_norm_bound h.1 h.2

/-- Pointwise inner-product bound for conditional operator bias. -/
theorem mixing_inner_prod_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fx condExpX fxStar condExpXStar x xStar : E} {CB CM ρ : ℝ} {k : ℕ}
    (hdiff : ‖fx - condExpX - fxStar + condExpXStar‖ ≤ CB * ρ ^ k * ‖x - xStar‖)
    (hstar : ‖fxStar - condExpXStar‖ ≤ CM * ρ ^ k) :
    inner ℝ (fx - condExpX) (x - xStar) ≤
      CM * ρ ^ k * ‖x - xStar‖ + CB * ρ ^ k * ‖x - xStar‖ ^ 2 := by
  calc inner ℝ (fx - condExpX) (x - xStar)
      ≤ ‖fx - condExpX‖ * ‖x - xStar‖ := real_inner_le_norm _ _
    _ ≤ (CM * ρ ^ k + CB * ρ ^ k * ‖x - xStar‖) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right (mixing_norm_bound hdiff hstar) (norm_nonneg _)
    _ = CM * ρ ^ k * ‖x - xStar‖ + CB * ρ ^ k * ‖x - xStar‖ ^ 2 := by ring

/-- Almost-everywhere inner-product bound for conditional operator bias. -/
theorem mixing_inner_prod_bound_ae {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fx condExpX fxStar condExpXStar x : Ω → E} {xStar : E} {CB CM ρ : ℝ} {k : ℕ}
    (hdiff : ∀ᵐ ω ∂P,
      ‖fx ω - condExpX ω - fxStar ω + condExpXStar ω‖ ≤ CB * ρ ^ k * ‖x ω - xStar‖)
    (hstar : ∀ᵐ ω ∂P, ‖fxStar ω - condExpXStar ω‖ ≤ CM * ρ ^ k) :
    ∀ᵐ ω ∂P, inner ℝ (fx ω - condExpX ω) (x ω - xStar) ≤
      CM * ρ ^ k * ‖x ω - xStar‖ + CB * ρ ^ k * ‖x ω - xStar‖ ^ 2 :=
  (hdiff.and hstar).mono fun _ h ↦ mixing_inner_prod_bound h.1 h.2

/-- Conditional expectation pull-out for inner products against an `m`-measurable iterate. -/
theorem integral_inner_sub_eq_integral_inner_condExp_sub {Ω E : Type*}
    {m0 : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {g f X_rv : Ω → E} {xStar : E}
    (hf : StronglyMeasurable[m] f) (hX : StronglyMeasurable[m] X_rv)
    (hg_int : Integrable g P) (hf_int : Integrable f P)
    (h_inner_int : Integrable (fun ω ↦ inner ℝ (g ω - f ω) (X_rv ω - xStar)) P) :
    ∫ ω, inner ℝ (g ω - f ω) (X_rv ω - xStar) ∂P =
      ∫ ω, inner ℝ ((P[g | m]) ω - f ω) (X_rv ω - xStar) ∂P := by
  have hpull := MeasureTheory.condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
    (hX.sub stronglyMeasurable_const) h_inner_int (hg_int.sub hf_int)
  have hsub : P[fun ω' ↦ g ω' - f ω' | m] =ᵐ[P] P[g | m] - f :=
    (condExp_sub hg_int hf_int m).trans (by rw [condExp_of_stronglyMeasurable hm hf hf_int])
  rw [← integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hsub] with ω h1 h2
  have h1' : P[fun ω' ↦ inner ℝ (g ω' - f ω') (X_rv ω' - xStar) | m] ω =
      inner ℝ ((P[fun ω' ↦ g ω' - f ω' | m]) ω) (X_rv ω - xStar) := h1
  rw [h1', h2, Pi.sub_apply]

private lemma integral_sq_norm_le_of_condExp_ae {Ω E : Type*} {m m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {h : Ω → E} {X_rv : Ω → E} {xStar : E} {c₀ c₁ : ℝ}
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P)
    (hae : ∀ᵐ ω ∂P, (P[fun ω' ↦ ‖h ω'‖ ^ 2 | m]) ω ≤ c₀ + c₁ * ‖X_rv ω - xStar‖ ^ 2) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P ≤ c₀ + c₁ * ∫ ω, ‖X_rv ω - xStar‖ ^ 2 ∂P := by
  rw [← integral_condExp hm]
  calc ∫ ω, (P[fun ω' ↦ ‖h ω'‖ ^ 2 | m]) ω ∂P
      ≤ ∫ ω, (c₀ + c₁ * ‖X_rv ω - xStar‖ ^ 2) ∂P :=
        integral_mono_ae integrable_condExp ((integrable_const _).add (hIntNormSq.const_mul _)) hae
    _ = c₀ + c₁ * ∫ ω, ‖X_rv ω - xStar‖ ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hIntNormSq.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]

/-- Almost-everywhere conditional bias-variance decomposition for an `m`-measurable iterate
when the conditional variance bound is given directly along `X_rv`. -/
theorem bias_variance_bound_of_condExp_ae {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {X_rv : Ω → E} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ}
    (hX : StronglyMeasurable[m] X_rv)
    (hFX : AEStronglyMeasurable (F ∘ X_rv) P)
    (hF : ∀ x, ‖F x - F xStar‖ ≤ L * ‖x - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') -
        (P[fun ω'' ↦ Ftilde (X_rv ω'') (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖X_rv ω - xStar‖ ^ 2)
    (hIntStar : Integrable (fun ω ↦ Ftilde xStar (Y ω)) P)
    (hIntX : Integrable (fun ω ↦ Ftilde (X_rv ω) (Y ω)) P)
    (hIntSq : Integrable (fun ω ↦
      ‖Ftilde (X_rv ω) (Y ω) - (P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]) ω‖ ^ 2) P)
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P) :
    ∀ᵐ ω ∂P, (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - F (X_rv ω')‖ ^ 2 | m]) ω ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 + (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ‖X_rv ω - xStar‖ ^ 2 := by
  let μX : Ω → E := P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]
  let μStar : Ω → E := P[fun ω' ↦ Ftilde xStar (Y ω') | m]
  have hBoundInt : Integrable (fun ω' ↦ L1Tilde * ‖X_rv ω' - xStar‖) P :=
    (((memLp_two_iff_integrable_sq_norm
      ((hX.mono hm).sub stronglyMeasurable_const).aestronglyMeasurable).2
      (by simpa only [Pi.sub_apply] using hIntNormSq)).integrable one_le_two).norm.const_mul
      L1Tilde
  have hCondDiff : ∀ᵐ ω ∂P, ‖μX ω - μStar ω‖ ≤ L1Tilde * ‖X_rv ω - xStar‖ := by
    have hMono := condExp_mono (m := m) (hIntX.sub hIntStar).norm hBoundInt
      (.of_forall fun ω' ↦ hFtilde (X_rv ω') xStar (Y ω'))
    have hPull := condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_const.mul (hX.sub stronglyMeasurable_const).norm) hBoundInt
    filter_upwards [(condExp_sub hIntX hIntStar m).symm,
      _root_.norm_condExp_le (m := m) (μ := P)
        (fun ω' ↦ Ftilde (X_rv ω') (Y ω') - Ftilde xStar (Y ω')), hMono] with ω h1 h2 h3
    rw [Pi.sub_apply] at h1; rw [h1]; exact h2.trans (h3.trans_eq (congrFun hPull ω))
  have hBiasSq : ∀ᵐ ω ∂P, ‖μX ω - F (X_rv ω)‖ ^ 2 ≤
      2 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2 + 2 * CM ^ 2 * r ^ 2 := by
    filter_upwards [hCondDiff, hBiasStar] with ω h1 h2
    have hid : μX ω - F (X_rv ω) =
        ((μX ω - μStar ω) + (F xStar - F (X_rv ω))) + (μStar ω - F xStar) := by abel
    have hFx : ‖F xStar - F (X_rv ω)‖ ≤ L * ‖X_rv ω - xStar‖ :=
      norm_sub_rev (F xStar) (F (X_rv ω)) ▸ hF (X_rv ω)
    have hu : ‖(μX ω - μStar ω) + (F xStar - F (X_rv ω))‖ ≤
        (L + L1Tilde) * ‖X_rv ω - xStar‖ := by
      have ha := (norm_add_le (μX ω - μStar ω) (F xStar - F (X_rv ω))).trans (add_le_add h1 hFx)
      linarith
    have hu_sq : ‖(μX ω - μStar ω) + (F xStar - F (X_rv ω))‖ ^ 2 ≤
        (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2 := by
      simpa only [sq, mul_mul_mul_comm] using mul_self_le_mul_self (norm_nonneg _) hu
    have hv_sq : ‖μStar ω - F xStar‖ ^ 2 ≤ CM ^ 2 * r ^ 2 := by
      simpa only [sq, mul_mul_mul_comm, norm_sub_rev] using
        mul_self_le_mul_self (norm_nonneg _) h2
    have htot := norm_add_sq_le_two_mul
      ((μX ω - μStar ω) + (F xStar - F (X_rv ω))) (μStar ω - F xStar)
    rw [← hid] at htot; linarith
  have hPointSq : (fun ω ↦ ‖Ftilde (X_rv ω) (Y ω) - F (X_rv ω)‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ 2 * ‖Ftilde (X_rv ω) (Y ω) - μX ω‖ ^ 2 +
        (4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2)) := by
    filter_upwards [hBiasSq] with ω hB
    have hid : Ftilde (X_rv ω) (Y ω) - F (X_rv ω) =
        (Ftilde (X_rv ω) (Y ω) - μX ω) + (μX ω - F (X_rv ω)) := by abel
    have h2 := norm_add_sq_le_two_mul (Ftilde (X_rv ω) (Y ω) - μX ω) (μX ω - F (X_rv ω))
    rw [← hid] at h2
    have hnn : 0 ≤ (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2 := by positivity
    linarith
  have hRhsInt : Integrable (fun ω ↦ 2 * ‖Ftilde (X_rv ω) (Y ω) - μX ω‖ ^ 2 +
      (4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2)) P :=
    (hIntSq.const_mul 2).add ((integrable_const _).add (hIntNormSq.const_mul _))
  have hLhsInt : Integrable (fun ω ↦ ‖Ftilde (X_rv ω) (Y ω) - F (X_rv ω)‖ ^ 2) P :=
    hRhsInt.mono' ((hIntX.aestronglyMeasurable.sub hFX).norm.pow 2)
      (hPointSq.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hCondRhs : P[fun ω ↦ 2 * ‖Ftilde (X_rv ω) (Y ω) - μX ω‖ ^ 2 +
      (4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2) | m] =ᵐ[P]
      fun ω ↦ 2 * (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - μX ω'‖ ^ 2 | m]) ω +
        (4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2) := by
    have hC_int : Integrable (fun ω ↦
        4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2) P :=
      (integrable_const _).add (hIntNormSq.const_mul _)
    have hC_sm : StronglyMeasurable[m] (fun ω ↦
        4 * CM ^ 2 * r ^ 2 + 8 * (L + L1Tilde) ^ 2 * ‖X_rv ω - xStar‖ ^ 2) :=
      stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul ((hX.sub stronglyMeasurable_const).norm.pow 2))
    refine (condExp_add (hIntSq.const_mul 2) hC_int m).trans ?_
    have hsm : P[fun ω ↦ 2 * ‖Ftilde (X_rv ω) (Y ω) - μX ω‖ ^ 2 | m] =ᵐ[P]
        fun ω ↦ 2 * (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - μX ω'‖ ^ 2 | m]) ω :=
      condExp_smul (2 : ℝ) (fun ω ↦ ‖Ftilde (X_rv ω) (Y ω) - μX ω‖ ^ 2) m
    rw [condExp_of_stronglyMeasurable hm hC_sm hC_int]
    exact hsm.add EventuallyEq.rfl
  filter_upwards [condExp_mono (m := m) hLhsInt hRhsInt hPointSq, hCondRhs, hVar] with ω h1 h2 h3
  have h12 := h1.trans_eq h2; linarith

/-- Total-expectation bias-variance decomposition for an `m`-measurable iterate when the
conditional variance bound is given directly along `X_rv`. -/
theorem bias_variance_bound_of_condExp {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {X_rv : Ω → E} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ}
    (hX : StronglyMeasurable[m] X_rv)
    (hFX : AEStronglyMeasurable (F ∘ X_rv) P)
    (hF : ∀ x, ‖F x - F xStar‖ ≤ L * ‖x - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') -
        (P[fun ω'' ↦ Ftilde (X_rv ω'') (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖X_rv ω - xStar‖ ^ 2)
    (hIntStar : Integrable (fun ω ↦ Ftilde xStar (Y ω)) P)
    (hIntX : Integrable (fun ω ↦ Ftilde (X_rv ω) (Y ω)) P)
    (hIntSq : Integrable (fun ω ↦
      ‖Ftilde (X_rv ω) (Y ω) - (P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]) ω‖ ^ 2) P)
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P) :
    ∫ ω, ‖Ftilde (X_rv ω) (Y ω) - F (X_rv ω)‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 +
        (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ∫ ω, ‖X_rv ω - xStar‖ ^ 2 ∂P :=
  integral_sq_norm_le_of_condExp_ae hm hIntNormSq
    (bias_variance_bound_of_condExp_ae hm hX hFX hF hFtilde hBiasStar hVar
      hIntStar hIntX hIntSq hIntNormSq)

/-- Almost-everywhere conditional bias-variance decomposition for a deterministic point `x : E`. -/
theorem bias_variance_bound_det_ae {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ} (x : E)
    (hF : ∀ y, ‖F y - F xStar‖ ≤ L * ‖y - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde x (Y ω') -
        (P[fun ω'' ↦ Ftilde x (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2)
    (hIntStar : Integrable (fun ω ↦ Ftilde xStar (Y ω)) P)
    (hIntX : Integrable (fun ω ↦ Ftilde x (Y ω)) P)
    (hIntSq : Integrable (fun ω ↦
      ‖Ftilde x (Y ω) - (P[fun ω' ↦ Ftilde x (Y ω') | m]) ω‖ ^ 2) P) :
    ∀ᵐ ω ∂P, (P[fun ω' ↦ ‖Ftilde x (Y ω') - F x‖ ^ 2 | m]) ω ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 + (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ‖x - xStar‖ ^ 2 :=
  bias_variance_bound_of_condExp_ae hm stronglyMeasurable_const
    stronglyMeasurable_const.aestronglyMeasurable hF hFtilde hBiasStar hVar
    hIntStar hIntX hIntSq (integrable_const _)

/-- Total-expectation bias-variance decomposition for a deterministic point `x : E`. -/
theorem bias_variance_bound_det {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ} (x : E)
    (hF : ∀ y, ‖F y - F xStar‖ ≤ L * ‖y - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde x (Y ω') -
        (P[fun ω'' ↦ Ftilde x (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2)
    (hIntStar : Integrable (fun ω ↦ Ftilde xStar (Y ω)) P)
    (hIntX : Integrable (fun ω ↦ Ftilde x (Y ω)) P)
    (hIntSq : Integrable (fun ω ↦
      ‖Ftilde x (Y ω) - (P[fun ω' ↦ Ftilde x (Y ω') | m]) ω‖ ^ 2) P) :
    ∫ ω, ‖Ftilde x (Y ω) - F x‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 + (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ‖x - xStar‖ ^ 2 := by
  simpa only [integral_const, probReal_univ, one_smul] using
    bias_variance_bound_of_condExp hm stronglyMeasurable_const
      stronglyMeasurable_const.aestronglyMeasurable hF hFtilde hBiasStar hVar
      hIntStar hIntX hIntSq (integrable_const _)

private lemma continuous_of_lipschitz_bound {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {g : E → F} {L : ℝ}
    (hg : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun y ↦ Metric.tendsto_nhds.2 fun ε hε ↦
    Metric.eventually_nhds_iff.2 ⟨ε / (|L| + 1), by positivity, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  calc ‖g x - g y‖ ≤ L * ‖x - y‖ := hg x y
    _ ≤ |L| * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
    _ < (|L| + 1) * (ε / (|L| + 1)) := by
        by_cases h0 : ‖x - y‖ = 0
        · simp only [h0, mul_zero]; positivity
        · calc |L| * ‖x - y‖ < (|L| + 1) * ‖x - y‖ :=
                mul_lt_mul_of_pos_right (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
            _ < (|L| + 1) * (ε / (|L| + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma memLp_two_op_of_star {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {Ftilde : E → Ξ → E} {Y : Ω → Ξ}
    {xStar : E} {L1Tilde : ℝ} (hStarMemLp : MemLp (fun ω ↦ Ftilde xStar (Y ω)) 2 P)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    {X_rv : Ω → E} (hFtildeX_sm : StronglyMeasurable (fun ω ↦ Ftilde (X_rv ω) (Y ω)))
    (hXNormMemLp : MemLp (fun ω ↦ ‖X_rv ω - xStar‖) 2 P) :
    MemLp (fun ω ↦ Ftilde (X_rv ω) (Y ω)) 2 P := by
  refine (hStarMemLp.norm.add (hXNormMemLp.const_mul |L1Tilde|)).mono
    hFtildeX_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
  have hid : Ftilde (X_rv ω) (Y ω) =
      Ftilde xStar (Y ω) + (Ftilde (X_rv ω) (Y ω) - Ftilde xStar (Y ω)) := by abel
  calc ‖Ftilde (X_rv ω) (Y ω)‖
      = ‖Ftilde xStar (Y ω) + (Ftilde (X_rv ω) (Y ω) - Ftilde xStar (Y ω))‖ := congrArg norm hid
    _ ≤ ‖Ftilde xStar (Y ω)‖ + ‖Ftilde (X_rv ω) (Y ω) - Ftilde xStar (Y ω)‖ := norm_add_le _ _
    _ ≤ ‖Ftilde xStar (Y ω)‖ + |L1Tilde| * ‖X_rv ω - xStar‖ :=
        add_le_add le_rfl ((hFtilde (X_rv ω) xStar (Y ω)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _)))

private lemma integrable_op_of_star {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E]
    (ν : Measure Ξ) [IsFiniteMeasure ν] {Ftilde : E → Ξ → E} {xStar : E} {L1Tilde : ℝ}
    (hFtilde_meas : ∀ x, AEStronglyMeasurable (Ftilde x) ν)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hStar : Integrable (Ftilde xStar) ν) (x : E) :
    Integrable (Ftilde x) ν := by
  refine (hStar.norm.add (integrable_const (|L1Tilde| * ‖x - xStar‖))).mono'
    (hFtilde_meas x) (.of_forall fun ξ ↦ ?_)
  have hid : Ftilde x ξ = Ftilde xStar ξ + (Ftilde x ξ - Ftilde xStar ξ) := by abel
  calc ‖Ftilde x ξ‖
      = ‖Ftilde xStar ξ + (Ftilde x ξ - Ftilde xStar ξ)‖ := congrArg norm hid
    _ ≤ ‖Ftilde xStar ξ‖ + ‖Ftilde x ξ - Ftilde xStar ξ‖ := norm_add_le _ _
    _ ≤ ‖Ftilde xStar ξ‖ + |L1Tilde| * ‖x - xStar‖ :=
        add_le_add le_rfl ((hFtilde x xStar ξ).trans
          (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _)))

private lemma continuous_integral_condDistrib_var {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {Ftilde : E → Ξ → E} {xStar : E} {L1Tilde : ℝ}
    (hFtilde_meas : ∀ x, AEStronglyMeasurable (Ftilde x) ν)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hStarSq : Integrable (fun ξ ↦ ‖Ftilde xStar ξ‖ ^ 2) ν) :
    Continuous (fun x : E ↦ ∫ ξ, ‖Ftilde x ξ - ∫ ξ', Ftilde x ξ' ∂ν‖ ^ 2 ∂ν) := by
  have hStar : Integrable (Ftilde xStar) ν :=
    ((memLp_two_iff_integrable_sq_norm (hFtilde_meas xStar)).2 hStarSq).integrable one_le_two
  let mν : E → E := fun x ↦ ∫ ξ', Ftilde x ξ' ∂ν
  have hmν_lip : ∀ x y, ‖mν x - mν y‖ ≤ |L1Tilde| * ‖x - y‖ := fun x y ↦ by
    have hx := integrable_op_of_star ν hFtilde_meas hFtilde hStar x
    have hy := integrable_op_of_star ν hFtilde_meas hFtilde hStar y
    rw [← integral_sub hx hy]
    calc ‖∫ ξ, (Ftilde x ξ - Ftilde y ξ) ∂ν‖
        ≤ ∫ ξ, ‖Ftilde x ξ - Ftilde y ξ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ξ, |L1Tilde| * ‖x - y‖ ∂ν :=
          integral_mono (hx.sub hy).norm (integrable_const _) fun ξ ↦
            (hFtilde x y ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self L1Tilde) (norm_nonneg _))
      _ = |L1Tilde| * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 4 * ‖Ftilde xStar ξ‖ ^ 2 +
      4 * (2 * |L1Tilde| * (‖x₀ - xStar‖ + 1) + ‖mν xStar‖) ^ 2)
    (Eventually.of_forall fun x ↦ ((hFtilde_meas x).sub aestronglyMeasurable_const).norm.pow 2)
    (Metric.eventually_nhds_iff.2 ⟨1, zero_lt_one, fun x hx ↦ .of_forall fun ξ ↦ ?_⟩)
    ((hStarSq.const_mul 4).add (integrable_const _))
    (.of_forall fun ξ ↦
      (((continuous_of_lipschitz_bound fun x₁ x₂ ↦ hFtilde x₁ x₂ ξ).sub
        (continuous_of_lipschitz_bound hmν_lip)).norm.pow 2).tendsto x₀)
  have hx_le : ‖x - xStar‖ ≤ ‖x₀ - xStar‖ + 1 := by
    have hdx : ‖x - x₀‖ ≤ 1 := dist_eq_norm x x₀ ▸ hx.le
    linarith [norm_sub_le_norm_sub_add_norm_sub x x₀ xStar]
  have h1 : ‖Ftilde x ξ - Ftilde xStar ξ‖ ≤ |L1Tilde| * (‖x₀ - xStar‖ + 1) :=
    (hFtilde x xStar ξ).trans ((mul_le_mul_of_nonneg_right (le_abs_self L1Tilde)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hx_le (abs_nonneg L1Tilde)))
  have h2 : ‖mν xStar - mν x‖ ≤ |L1Tilde| * (‖x₀ - xStar‖ + 1) := by
    rw [norm_sub_rev]
    exact (hmν_lip x xStar).trans (mul_le_mul_of_nonneg_left hx_le (abs_nonneg L1Tilde))
  have hsplit : Ftilde x ξ - mν x =
      Ftilde xStar ξ + ((Ftilde x ξ - Ftilde xStar ξ) + (mν xStar - mν x) - mν xStar) := by abel
  have hrem : ‖(Ftilde x ξ - Ftilde xStar ξ) + (mν xStar - mν x) - mν xStar‖ ≤
      2 * |L1Tilde| * (‖x₀ - xStar‖ + 1) + ‖mν xStar‖ := by
    have ha := (norm_add_le (Ftilde x ξ - Ftilde xStar ξ) (mν xStar - mν x)).trans
      (add_le_add h1 h2)
    have hb := (norm_sub_le ((Ftilde x ξ - Ftilde xStar ξ) + (mν xStar - mν x)) (mν xStar)).trans
      (add_le_add ha le_rfl)
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq2 := norm_add_sq_le_two_mul (Ftilde xStar ξ)
    ((Ftilde x ξ - Ftilde xStar ξ) + (mν xStar - mν x) - mν xStar)
  rw [← hsplit] at hsq2
  have hrem_sq := mul_self_le_mul_self (norm_nonneg _) hrem
  simp only [sq] at hsq2 hrem_sq ⊢
  nlinarith [sq_nonneg ‖Ftilde xStar ξ‖,
    sq_nonneg ‖(Ftilde x ξ - Ftilde xStar ξ) + (mν xStar - mν x) - mν xStar‖]

private lemma condDistrib_ae_integrable {Ω Ξ F : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup F] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {Y : Ω → Ξ} (hY : Measurable Y) (f : Ω × Ξ → F)
    (hf_sm : @StronglyMeasurable (Ω × Ξ) F _ (m.prod ‹MeasurableSpace Ξ›) f)
    (hf_int : Integrable (fun ω ↦ f (ω, Y ω)) P) :
    ∀ᵐ ω ∂P, Integrable (fun ξ ↦ f (ω, ξ))
      (@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m0 m Y id P _ ω) := by
  let mΞ : MeasurableSpace Ξ := inferInstance
  have hid_meas : @Measurable Ω Ω m0 m id := measurable_id'' hm
  have hprod_meas : @AEMeasurable Ω (Ω × Ξ) (m.prod mΞ) m0 (fun ω ↦ (id ω, Y ω)) P :=
    @Measurable.aemeasurable Ω (Ω × Ξ) m0 (m.prod mΞ) _ P
      (@Measurable.prodMk Ω m0 Ω Ξ m mΞ id Y hid_meas hY)
  have hf_map : Integrable[m.prod mΞ] f
      (@Measure.map Ω (Ω × Ξ) m0 (m.prod mΞ) (fun ω ↦ (id ω, Y ω)) P) :=
    (@integrable_map_measure Ω F m0 P _ _ (Ω × Ξ) (m.prod mΞ) (fun ω ↦ (id ω, Y ω)) f
      hf_sm.aestronglyMeasurable hprod_meas).2 hf_int
  exact @MeasureTheory.Integrable.condDistrib_ae Ω Ω Ξ F _ _ _ _ m0 P _ id Y m f
    (@Measurable.aemeasurable Ω Ω m0 m id P hid_meas) hY.aemeasurable hf_map

private lemma condExp_prod_condDistrib_ae {Ω Ξ F : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {Y : Ω → Ξ} (hY : Measurable Y) (f : Ω × Ξ → F)
    (hf_sm : @StronglyMeasurable (Ω × Ξ) F _ (m.prod ‹MeasurableSpace Ξ›) f)
    (hf_int : Integrable (fun ω ↦ f (ω, Y ω)) P) :
    P[fun ω ↦ f (ω, Y ω) | m] =ᵐ[P] fun ω ↦
      ∫ ξ, f (ω, ξ) ∂(@ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m0 m Y id P _ ω) := by
  simpa only [MeasurableSpace.comap_id, id_eq] using
    @ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib Ω Ω Ξ F
      _ _ _ _ m0 P _ id Y m f _ _ (measurable_id'' hm) hY.aemeasurable hf_sm hf_int

/-- Almost-everywhere conditional bias-variance decomposition for an `m`-measurable iterate `X_rv`
under the pointwise conditional variance hypothesis. -/
theorem bias_variance_bound_meas_ae {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {X_rv : Ω → E} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ}
    (hY : Measurable Y) (hX : StronglyMeasurable[m] X_rv) (hFm : Measurable F)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hF : ∀ x, ‖F x - F xStar‖ ≤ L * ‖x - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ x, ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde x (Y ω') -
        (P[fun ω'' ↦ Ftilde x (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2)
    (hIntStarSq : Integrable (fun ω ↦ ‖Ftilde xStar (Y ω)‖ ^ 2) P)
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P) :
    ∀ᵐ ω ∂P, (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - F (X_rv ω')‖ ^ 2 | m]) ω ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 + (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ‖X_rv ω - xStar‖ ^ 2 := by
  have hStarMeas : StronglyMeasurable (fun ω ↦ Ftilde xStar (Y ω)) :=
    (hFtilde_meas.comp (measurable_const.prodMk hY)).stronglyMeasurable
  have hStarMemLp : MemLp (fun ω ↦ Ftilde xStar (Y ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hStarMeas.aestronglyMeasurable).2 hIntStarSq
  have hX_meas0 : Measurable X_rv := (hX.mono hm).measurable
  have hXNormMemLp : MemLp (fun ω ↦ ‖X_rv ω - xStar‖) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hX_meas0.sub_const xStar).norm.aestronglyMeasurable).2
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hIntNormSq)
  have hFtildeXMemLp : MemLp (fun ω ↦ Ftilde (X_rv ω) (Y ω)) 2 P :=
    memLp_two_op_of_star hStarMemLp hFtilde
      (hFtilde_meas.comp (hX_meas0.prodMk hY)).stronglyMeasurable hXNormMemLp
  have hCondXMemLp : MemLp (P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]) 2 P :=
    hFtildeXMemLp.condExp one_le_two
  have hIntSq : Integrable (fun ω ↦
      ‖Ftilde (X_rv ω) (Y ω) - (P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]) ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hFtildeXMemLp.aestronglyMeasurable.sub hCondXMemLp.aestronglyMeasurable)).1
      (hFtildeXMemLp.sub hCondXMemLp)
  let κ : @Kernel Ω Ξ m _ := @ProbabilityTheory.condDistrib Ω Ω Ξ _ _ _ m0 m Y id P _
  let mΞ : MeasurableSpace Ξ := inferInstance
  have hStarKernelInt : ∀ᵐ ω ∂P, Integrable (fun ξ ↦ ‖Ftilde xStar ξ‖ ^ 2) (κ ω) :=
    condDistrib_ae_integrable hm hY (fun p ↦ ‖Ftilde xStar p.2‖ ^ 2)
      ((hFtilde_meas.stronglyMeasurable.comp_measurable
        (measurable_const.prodMk measurable_snd)).norm.pow 2) hIntStarSq
  have hKernelVarPt : ∀ x : E, ∀ᵐ ω ∂P,
      ∫ ξ, ‖Ftilde x ξ - ∫ ξ', Ftilde x ξ' ∂(κ ω)‖ ^ 2 ∂(κ ω) ≤
        σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2 := by
    intro x
    have hxMemLp : MemLp (fun ω ↦ Ftilde x (Y ω)) 2 P :=
      memLp_two_op_of_star hStarMemLp hFtilde
        (hFtilde_meas.comp (measurable_const.prodMk hY)).stronglyMeasurable (memLp_const _)
    let μx : Ω → E := P[fun ω' ↦ Ftilde x (Y ω') | m]
    have hμxMemLp : MemLp μx 2 P := hxMemLp.condExp one_le_two
    have h1_sm : @StronglyMeasurable (Ω × Ξ) E _ (m.prod mΞ) (fun p ↦ Ftilde x p.2) :=
      hFtilde_meas.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_snd)
    have hμx_eq := condExp_prod_condDistrib_ae hm hY (fun p ↦ Ftilde x p.2) h1_sm
      (hxMemLp.integrable one_le_two)
    have hvar_eq := condExp_prod_condDistrib_ae hm hY (fun p ↦ ‖Ftilde x p.2 - μx p.1‖ ^ 2)
      ((h1_sm.sub ((stronglyMeasurable_condExp (m := m)).comp_measurable
        measurable_fst)).norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm
        (hxMemLp.aestronglyMeasurable.sub hμxMemLp.aestronglyMeasurable)).1
        (hxMemLp.sub hμxMemLp))
    filter_upwards [hμx_eq, hvar_eq, hVar x] with ω hμ hveq hv
    have hμ' : μx ω = ∫ ξ', Ftilde x ξ' ∂(κ ω) := hμ
    rw [← hμ']; exact hveq.symm.trans_le hv
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_count.to_subtype
  have hKernelVarAll : ∀ᵐ ω ∂P, ∀ x : E,
      ∫ ξ, ‖Ftilde x ξ - ∫ ξ', Ftilde x ξ' ∂(κ ω)‖ ^ 2 ∂(κ ω) ≤
        σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2 := by
    filter_upwards [hStarKernelInt, ae_all_iff.2 fun q : D ↦ hKernelVarPt (q : E)]
      with ω hS hD x
    have hLhsCont := continuous_integral_condDistrib_var (κ ω) (fun y ↦
      (hFtilde_meas.comp
        (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable)
      hFtilde hS
    have hRhsCont : Continuous (fun y : E ↦ σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖y - xStar‖ ^ 2) :=
      continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hUniv : Set.univ ⊆ {y : E |
        ∫ ξ, ‖Ftilde y ξ - ∫ ξ', Ftilde y ξ' ∂(κ ω)‖ ^ 2 ∂(κ ω) ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖y - xStar‖ ^ 2} := by
      rw [← hD_dense.closure_eq]
      exact (isClosed_le hLhsCont hRhsCont).closure_subset_iff.2 fun q hq ↦ hD ⟨q, hq⟩
    exact hUniv (Set.mem_univ x)
  let μX : Ω → E := P[fun ω' ↦ Ftilde (X_rv ω') (Y ω') | m]
  have hp_sm : @StronglyMeasurable (Ω × Ξ) E _ (m.prod mΞ) (fun p ↦ Ftilde (X_rv p.1) p.2) :=
    hFtilde_meas.stronglyMeasurable.comp_measurable
      ((hX.measurable.comp measurable_fst).prodMk measurable_snd)
  have hμX_eq := condExp_prod_condDistrib_ae hm hY (fun p ↦ Ftilde (X_rv p.1) p.2) hp_sm
    (hFtildeXMemLp.integrable one_le_two)
  have hVarX_eq := condExp_prod_condDistrib_ae hm hY (fun p ↦ ‖Ftilde (X_rv p.1) p.2 - μX p.1‖ ^ 2)
    ((hp_sm.sub ((stronglyMeasurable_condExp (m := m)).comp_measurable
      measurable_fst)).norm.pow 2) hIntSq
  have hVarX : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - μX ω'‖ ^ 2 | m]) ω ≤
        σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖X_rv ω - xStar‖ ^ 2 := by
    filter_upwards [hVarX_eq, hμX_eq, hKernelVarAll] with ω hveq hμ hAll
    have hveq' : (P[fun ω' ↦ ‖Ftilde (X_rv ω') (Y ω') - μX ω'‖ ^ 2 | m]) ω =
        ∫ ξ, ‖Ftilde (X_rv ω) ξ - μX ω‖ ^ 2 ∂(κ ω) := hveq
    have hμ' : μX ω = ∫ ξ', Ftilde (X_rv ω) ξ' ∂(κ ω) := hμ
    rw [hveq', hμ']; exact hAll (X_rv ω)
  exact bias_variance_bound_of_condExp_ae hm hX (hFm.comp hX_meas0).aestronglyMeasurable
    hF hFtilde hBiasStar hVarX (hStarMemLp.integrable one_le_two)
    (hFtildeXMemLp.integrable one_le_two) hIntSq hIntNormSq

/-- Total-expectation bias-variance decomposition for an `m`-measurable iterate `X_rv`
under the pointwise conditional variance hypothesis. -/
theorem bias_variance_bound_meas {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {X_rv : Ω → E} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ}
    (hY : Measurable Y) (hX : StronglyMeasurable[m] X_rv) (hFm : Measurable F)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hF : ∀ x, ‖F x - F xStar‖ ≤ L * ‖x - xStar‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ x, ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde x (Y ω') -
        (P[fun ω'' ↦ Ftilde x (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2)
    (hIntStarSq : Integrable (fun ω ↦ ‖Ftilde xStar (Y ω)‖ ^ 2) P)
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P) :
    ∫ ω, ‖Ftilde (X_rv ω) (Y ω) - F (X_rv ω)‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 +
        (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ∫ ω, ‖X_rv ω - xStar‖ ^ 2 ∂P :=
  integral_sq_norm_le_of_condExp_ae hm hIntNormSq
    (bias_variance_bound_meas_ae hm hY hX hFm hFtilde_meas hF hFtilde hBiasStar hVar
      hIntStarSq hIntNormSq)

/-- Total-expectation bias-variance decomposition for an `m`-measurable iterate `X_rv`
when `F` is globally Lipschitz. -/
theorem bias_variance_bound_meas_of_lipschitz {Ω Ξ E : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0)
    {F : E → E} {Ftilde : E → Ξ → E} {Y : Ω → Ξ} {X_rv : Ω → E} {xStar : E}
    {L L1Tilde CM r σ ζ : ℝ}
    (hY : Measurable Y) (hX : StronglyMeasurable[m] X_rv)
    (hFtilde_meas : Measurable (Function.uncurry Ftilde))
    (hF : ∀ x₁ x₂, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hFtilde : ∀ x₁ x₂ ξ, ‖Ftilde x₁ ξ - Ftilde x₂ ξ‖ ≤ L1Tilde * ‖x₁ - x₂‖)
    (hBiasStar : ∀ᵐ ω ∂P, ‖F xStar - (P[fun ω' ↦ Ftilde xStar (Y ω') | m]) ω‖ ≤ CM * r)
    (hVar : ∀ x, ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ftilde x (Y ω') -
        (P[fun ω'' ↦ Ftilde x (Y ω'') | m]) ω'‖ ^ 2 | m]) ω ≤
          σ ^ 2 / 2 + (ζ ^ 2 / 2) * ‖x - xStar‖ ^ 2)
    (hIntStarSq : Integrable (fun ω ↦ ‖Ftilde xStar (Y ω)‖ ^ 2) P)
    (hIntNormSq : Integrable (fun ω ↦ ‖X_rv ω - xStar‖ ^ 2) P) :
    ∫ ω, ‖Ftilde (X_rv ω) (Y ω) - F (X_rv ω)‖ ^ 2 ∂P ≤
      σ ^ 2 + 4 * CM ^ 2 * r ^ 2 +
        (ζ ^ 2 + 8 * (L + L1Tilde) ^ 2) * ∫ ω, ‖X_rv ω - xStar‖ ^ 2 ∂P :=
  bias_variance_bound_meas hm hY hX (continuous_of_lipschitz_bound hF).measurable hFtilde_meas
    (fun x ↦ hF x xStar) hFtilde hBiasStar hVar hIntStarSq hIntNormSq

end ConditionalBiasVariance

/-! ### Total Variation Integral Difference Bound -/

section TotalVariationIntegral

/-- Total variation bound on the difference of Bochner integrals of a strongly measurable
norm-bounded function with respect to two finite measures. -/
theorem norm_integral_sub_integral_le_mul_tvDist {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Ξ → E} (hg : StronglyMeasurable g) {K : ℝ} (hK : ∀ ξ, ‖g ξ‖ ≤ K) :
    ‖∫ ξ, g ξ ∂μ - ∫ ξ, g ξ ∂ν‖ ≤ K * MeasureTheory.tvDist μ ν := by
  let σ := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  let μp := σ.posPart
  let μn := σ.negPart
  have hinf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ (inf_le_left : μ ⊓ ν ≤ μ)
  have hint_inf : Integrable g (μ ⊓ ν) :=
    Integrable.of_bound hg.aestronglyMeasurable K (.of_forall hK)
  have hint_p : Integrable g μp := Integrable.of_bound hg.aestronglyMeasurable K (.of_forall hK)
  have hint_n : Integrable g μn := Integrable.of_bound hg.aestronglyMeasurable K (.of_forall hK)
  have hint_μ : ∫ ξ, g ξ ∂μ = (∫ ξ, g ξ ∂(μ ⊓ ν)) + ∫ ξ, g ξ ∂μp := by
    conv_lhs => rw [← (ProbabilityTheory.inf_add_toJordanDecomposition_posPart : μ ⊓ ν + μp = μ)]
    exact integral_add_measure hint_inf hint_p
  have hint_ν : ∫ ξ, g ξ ∂ν = (∫ ξ, g ξ ∂(μ ⊓ ν)) + ∫ ξ, g ξ ∂μn := by
    conv_lhs => rw [← (ProbabilityTheory.inf_add_toJordanDecomposition_negPart : μ ⊓ ν + μn = ν)]
    exact integral_add_measure hint_inf hint_n
  have hp_bound : ‖∫ ξ, g ξ ∂μp‖ ≤ K * μp.real Set.univ :=
    (norm_integral_le_integral_norm g).trans
      ((integral_mono hint_p.norm (integrable_const K) hK).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm]))
  have hn_bound : ‖∫ ξ, g ξ ∂μn‖ ≤ K * μn.real Set.univ :=
    (norm_integral_le_integral_norm g).trans
      ((integral_mono hint_n.norm (integrable_const K) hK).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm]))
  have htv : MeasureTheory.tvDist μ ν = μp.real Set.univ + μn.real Set.univ := by
    rw [MeasureTheory.tvDist, MeasureTheory.etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top μp Set.univ) (measure_ne_top μn Set.univ),
      Measure.real, Measure.real]
  calc ‖∫ ξ, g ξ ∂μ - ∫ ξ, g ξ ∂ν‖
      = ‖∫ ξ, g ξ ∂μp - ∫ ξ, g ξ ∂μn‖ := by rw [hint_μ, hint_ν, add_sub_add_left_eq_sub]
    _ ≤ ‖∫ ξ, g ξ ∂μp‖ + ‖∫ ξ, g ξ ∂μn‖ := norm_sub_le _ _
    _ ≤ K * μp.real Set.univ + K * μn.real Set.univ := add_le_add hp_bound hn_bound
    _ = K * MeasureTheory.tvDist μ ν := by rw [← mul_add, htv]

end TotalVariationIntegral

end Papers.arxiv_2601_01502
