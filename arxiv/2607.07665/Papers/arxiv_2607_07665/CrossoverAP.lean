module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_07665.FittedOperator
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Uniform First-Order Crossover Accuracy and 2-Wasserstein Bound

Formalizes the cumulative crossover multiplier, unimodal logistic-density rectangle bound,
first-order uniform log-defect bound, 2-Wasserstein pushforward error bound, and joint 3-layer
non-vacuity witness for the guided fitted step of Shiheng Zhang, *Guidance Breaks the Fitted
Operator: A Terminal-Fitted Repair for Classifier-Free Guidance* (`arXiv:2607.07665v1`).

## Main declarations

* `Papers.arxiv_2607_07665.discExactTotalFactor`, `discFittedTotalFactor`,
  `discCrossoverMultiplier`: cumulative exact contraction factor, cumulative fitted contraction
  factor, and crossover multiplier $\Theta_K$ on a uniform $\lambda$-mesh.
* `Papers.arxiv_2607_07665.discFittedTrajectory_eq`, `discExactTrajectory_eq`,
  `discExactTotalFactor_eq_exactGuidedFactor`, `discExactTrajectory_of_ode`,
  `discExactTotalFactor_pos_and_le_one`, `discFitted_eq_multiplier_mul_discExact`: linear and
  continuous-ODE factorization and exact multiplicative relation $\xi_K^{\mathrm{fit}} = \Theta_K
  \xi_K^{\mathrm{ex}}$ with $0 < \Phi_{\mathrm{tot}} \le 1$.
* `Papers.arxiv_2607_07665.log_discCrossoverMultiplier_bounds`,
  `discCrossoverMultiplier_sub_one_le`, `isProbabilityMeasure_discFitted_and_discExact`,
  `wassersteinEDist_discFitted_discExact_le`, `toReal_wassersteinEDist_discFitted_discExact_le`:
  uniform $O(h)$ log-defect and 2-Wasserstein pushforward bounds independent of $b$, $K$, and
  $\sigma_{\min}$ on the discriminative crossover.
* `Papers.arxiv_2607_07665.exampleClassCov`, `exampleMarginalCov`,
  `isCommutingClassMarginalPair_example`, `example_three_layer_and_wasserstein_witness`:
  intended-domain 3-layer commuting Gaussian and standard Gaussian $W_2$ witness.

## Source correspondence

* `guided_sections_2_3.tex:530-558` and `sections/99_appendix.tex:34-48` (`thm:cross-ap`):
  `discExactTotalFactor`, `discFittedTotalFactor`, `discCrossoverMultiplier`,
  `discFittedTrajectory_eq`, `discExactTrajectory_eq`,
  `discExactTotalFactor_eq_exactGuidedFactor`, `discExactTrajectory_of_ode`,
  `discExactTotalFactor_pos_and_le_one`, `discFitted_eq_multiplier_mul_discExact`,
  `log_discCrossoverMultiplier_bounds`, `discCrossoverMultiplier_sub_one_le`,
  `isProbabilityMeasure_discFitted_and_discExact`, `wassersteinEDist_discFitted_discExact_le`,
  `toReal_wassersteinEDist_discFitted_discExact_le`.
* `guided_sections_2_3.tex:116-145,421-448` and `sections/99_appendix.tex:34-48`:
  `exampleClassCov`, `exampleMarginalCov`, `isCommutingClassMarginalPair_example`,
  `example_three_layer_and_wasserstein_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix ENNReal NNReal

/-! ### Cumulative factors and trajectory factorization on a uniform log-SNR mesh -/

/-- Cumulative exact contraction factor $\prod_{n=0}^{K-1} \Phi_n$ on a discriminative coordinate
($a = 0 < b$) over $K$ uniform $\lambda$-steps $\sigma_n = \sigma_0 \mathrm{e}^{-nh}$. -/
noncomputable def discExactTotalFactor (b w σ0 h : ℝ) (K : ℕ) : ℝ :=
  ∏ n ∈ Finset.range K,
    exactGuidedFactor 0 b w (σ0 * Real.exp (-(n : ℝ) * h))
      (σ0 * Real.exp (-((n + 1 : ℕ) : ℝ) * h))

theorem discExactTotalFactor_eq (b w σ0 h : ℝ) (K : ℕ) :
    discExactTotalFactor b w σ0 h K =
      ∏ n ∈ Finset.range K,
        exactGuidedFactor 0 b w (σ0 * Real.exp (-(n : ℝ) * h))
          (σ0 * Real.exp (-((n + 1 : ℕ) : ℝ) * h)) := by
  rfl

/-- Cumulative fitted contraction factor $\prod_{n=0}^{K-1} G_{\mathrm{fit}, n}$ on a
discriminative coordinate ($a = 0 < b$) over $K$ uniform $\lambda$-steps
$\sigma_n = \sigma_0 \mathrm{e}^{-nh}$. -/
noncomputable def discFittedTotalFactor (b w σ0 h : ℝ) (K : ℕ) : ℝ :=
  ∏ n ∈ Finset.range K,
    fittedCoordFactor 1 (residualFactor b (σ0 * Real.exp (-(n : ℝ) * h))) w (Real.exp (-h))

theorem discFittedTotalFactor_eq (b w σ0 h : ℝ) (K : ℕ) :
    discFittedTotalFactor b w σ0 h K =
      ∏ n ∈ Finset.range K,
        fittedCoordFactor 1 (residualFactor b (σ0 * Real.exp (-(n : ℝ) * h))) w
          (Real.exp (-h)) := by
  rfl

/-- Cumulative fitted-to-exact crossover multiplier $\Theta_K$ on a discriminative coordinate over
$K$ uniform $\lambda$-steps. -/
noncomputable def discCrossoverMultiplier (b w σ0 h : ℝ) (K : ℕ) : ℝ :=
  discFittedTotalFactor b w σ0 h K / discExactTotalFactor b w σ0 h K

theorem discCrossoverMultiplier_eq (b w σ0 h : ℝ) (K : ℕ) :
    discCrossoverMultiplier b w σ0 h K =
      discFittedTotalFactor b w σ0 h K / discExactTotalFactor b w σ0 h K := by
  rfl

/-- Any scalar trajectory generated by `fittedCoordFactor` on the uniform $\lambda$-mesh factors
linearly as `discFittedTotalFactor b w σ0 h K * ξ 0`. -/
theorem discFittedTrajectory_eq {b w σ0 h : ℝ} {K : ℕ} {ξ : ℕ → ℝ}
    (hstep : ∀ n < K, ξ (n + 1) =
      fittedCoordFactor 1 (residualFactor b (σ0 * Real.exp (-(n : ℝ) * h))) w (Real.exp (-h)) *
        ξ n) :
    ξ K = discFittedTotalFactor b w σ0 h K * ξ 0 := by
  induction K with
  | zero => simp [discFittedTotalFactor_eq]
  | succ k ih =>
    rw [discFittedTotalFactor_eq, Finset.prod_range_succ, ← discFittedTotalFactor_eq,
      hstep k (Nat.lt_succ_self k), ih (fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn))]; ring

/-- Any scalar trajectory generated by `exactGuidedFactor` on the uniform $\lambda$-mesh factors
linearly as `discExactTotalFactor b w σ0 h K * ξ 0`. -/
theorem discExactTrajectory_eq {b w σ0 h : ℝ} {K : ℕ} {ξ : ℕ → ℝ}
    (hstep : ∀ n < K, ξ (n + 1) =
      exactGuidedFactor 0 b w (σ0 * Real.exp (-(n : ℝ) * h))
        (σ0 * Real.exp (-((n + 1 : ℕ) : ℝ) * h)) * ξ n) :
    ξ K = discExactTotalFactor b w σ0 h K * ξ 0 := by
  induction K with
  | zero => simp [discExactTotalFactor_eq]
  | succ k ih =>
    rw [discExactTotalFactor_eq, Finset.prod_range_succ, ← discExactTotalFactor_eq,
      hstep k (Nat.lt_succ_self k), ih (fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn))]; ring

/-- The cumulative exact contraction factor across $K$ uniform $\lambda$-steps equals the
single-interval propagator $\Phi_w(\sigma_0 \to \sigma_0 \mathrm{e}^{-Kh})$. -/
theorem discExactTotalFactor_eq_exactGuidedFactor {b σ0 : ℝ} (hb : 0 ≤ b) (hσ0 : 0 < σ0)
    (w h : ℝ) (K : ℕ) :
    discExactTotalFactor b w σ0 h K =
      exactGuidedFactor 0 b w σ0 (σ0 * Real.exp (-(K : ℝ) * h)) := by
  induction K with
  | zero =>
    simp only [discExactTotalFactor_eq, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
      neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact (exactGuidedFactor_self le_rfl hb hσ0 w).symm
  | succ k ih =>
    rw [discExactTotalFactor_eq, Finset.prod_range_succ, ← discExactTotalFactor_eq, ih, mul_comm]
    exact exactGuidedFactor_mul le_rfl hb hσ0 (mul_pos hσ0 (Real.exp_pos _))
      (mul_pos hσ0 (Real.exp_pos _)) w

/-- Any continuous-time trajectory $\xi : \mathbb{R} \to \mathbb{R}$ solving the discriminative
guided flow ODE $\mathrm d\xi/\mathrm d\sigma = (\mu_w(0, b, w, \sigma)/\sigma)\xi(\sigma)$ on
$[\sigma_0 \mathrm{e}^{-Kh}, \sigma_0]$ satisfies
$\xi(\sigma_0 \mathrm{e}^{-Kh}) = \text{discExactTotalFactor}\,b\,w\,\sigma_0\,h\,K \cdot
\xi(\sigma_0)$. -/
theorem discExactTrajectory_of_ode {b σ0 h : ℝ} (hb : 0 ≤ b) (hσ0 : 0 < σ0) (hh : 0 ≤ h)
    (w : ℝ) (K : ℕ) {ξ : ℝ → ℝ}
    (hξ : ∀ σ ∈ Set.Icc (σ0 * Real.exp (-(K : ℝ) * h)) σ0,
      HasDerivWithinAt ξ ((guidedExponent 0 b w σ / σ) * ξ σ)
        (Set.Icc (σ0 * Real.exp (-(K : ℝ) * h)) σ0) σ) :
    ξ (σ0 * Real.exp (-(K : ℝ) * h)) = discExactTotalFactor b w σ0 h K * ξ σ0 := by
  have hσK_pos : 0 < σ0 * Real.exp (-(K : ℝ) * h) := mul_pos hσ0 (Real.exp_pos _)
  have hσK_le : σ0 * Real.exp (-(K : ℝ) * h) ≤ σ0 := by
    have hexp_le : Real.exp (-(K : ℝ) * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    nlinarith
  rw [discExactTotalFactor_eq_exactGuidedFactor hb hσ0 w h K]
  exact exact_guided_flow_coord_eq le_rfl hb hσK_pos hσK_le w hξ

/-- Positivity and non-expansiveness ($0 < \Phi_{\mathrm{tot}} \le 1$) of `discExactTotalFactor`
for $b > 0$, $w \ge 0$, $\sigma_0 > 0$, and $h \ge 0$. -/
theorem discExactTotalFactor_pos_and_le_one {b w σ0 h : ℝ}
    (hb : 0 < b) (hw : 0 ≤ w) (hσ0 : 0 < σ0) (hh : 0 ≤ h) (K : ℕ) :
    0 < discExactTotalFactor b w σ0 h K ∧ discExactTotalFactor b w σ0 h K ≤ 1 := by
  rw [discExactTotalFactor_eq_exactGuidedFactor hb.le hσ0 w h K]
  have hσK_pos : 0 < σ0 * Real.exp (-(K : ℝ) * h) := mul_pos hσ0 (Real.exp_pos _)
  have hσK_le : σ0 * Real.exp (-(K : ℝ) * h) ≤ σ0 := by
    have hexp_le : Real.exp (-(K : ℝ) * h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    nlinarith
  exact ⟨exactGuidedFactor_pos le_rfl hb.le hσ0 hσK_pos w,
    exactGuidedFactor_discriminative_le_one hb.le hw hσK_pos hσK_le⟩

/-- Exact multiplicative relationship $\xi_K^{\mathrm{fit}} = \Theta_K \xi_K^{\mathrm{ex}}$ between
the fitted and exact scalar terminal states on the uniform $\lambda$-mesh. -/
theorem discFitted_eq_multiplier_mul_discExact {b w σ0 h : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (hσ0 : 0 < σ0) (hh : 0 ≤ h) (K : ℕ) (ξ0 : ℝ) :
    discFittedTotalFactor b w σ0 h K * ξ0 =
      discCrossoverMultiplier b w σ0 h K * (discExactTotalFactor b w σ0 h K * ξ0) := by
  have hex_ne : discExactTotalFactor b w σ0 h K ≠ 0 :=
    (discExactTotalFactor_pos_and_le_one hb hw hσ0 hh K).1.ne'
  rw [discCrossoverMultiplier_eq, ← mul_assoc, div_mul_cancel₀ _ hex_ne]

/-! ### Per-step log-defect integral representation and unimodal rectangle bound -/

private noncomputable def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)
private noncomputable def logisticSigmoid (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)
private noncomputable def logisticSechSq (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z) ^ 2
private noncomputable def crossoverLogDefect (w h y : ℝ) : ℝ :=
  softplus (y + w * h) - (1 + w / 2) * softplus y + (w / 2) * softplus (y - 2 * h)

private theorem log_fitted_div_exact_eq_crossoverLogDefect {b σn : ℝ} (hb : 0 < b)
    (hσn : 0 < σn) (w h : ℝ) :
    Real.log (fittedCoordFactor 1 (residualFactor b σn) w (Real.exp (-h)) /
        exactGuidedFactor 0 b w σn (Real.exp (-h) * σn)) =
      crossoverLogDefect w h (Real.log (σn ^ 2 / b)) := by
  set y := Real.log (σn ^ 2 / b)
  have hy_exp : Real.exp y = σn ^ 2 / b := Real.exp_log (div_pos (sq_pos_of_pos hσn) hb)
  have hσ2_eq : σn ^ 2 = b * Real.exp y := by rw [hy_exp, mul_div_cancel₀ _ hb.ne']
  have hfit : fittedCoordFactor 1 (residualFactor b σn) w (Real.exp (-h)) =
      Real.exp (-(1 + w) * h) * ((1 + Real.exp (y + w * h)) / (1 + Real.exp y)) := by
    have hB : residualFactor b σn = Real.exp y / (1 + Real.exp y) := by
      rw [residualFactor_eq, hσ2_eq]
      have hfac : b + b * Real.exp y = b * (1 + Real.exp y) := by ring
      rw [hfac, mul_div_mul_left _ _ hb.ne']
    have hrw : Real.exp (-h) ^ (1 + w) = Real.exp (-(1 + w) * h) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hexp_split : Real.exp (-h) = Real.exp (-(1 + w) * h) * Real.exp (w * h) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_yw : Real.exp (w * h) * Real.exp y = Real.exp (y + w * h) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [fittedCoordFactor_eq_pos_sum, hB, hrw]
    conv_lhs => enter [1, 2, 1]; rw [hexp_split]
    have h1y : 1 + Real.exp y ≠ 0 := by positivity
    field_simp [h1y]
    have hmul_yw : Real.exp (-((1 + w) * h)) * Real.exp (w * h) * Real.exp y =
        Real.exp (-((1 + w) * h)) * Real.exp (y + w * h) := by rw [mul_assoc, hexp_yw]
    linarith
  have hexact : exactGuidedFactor 0 b w σn (Real.exp (-h) * σn) =
      Real.exp (-(1 + w) * h) * ((1 + Real.exp y) / (1 + Real.exp (y - 2 * h))) ^ (w / 2) := by
    rw [exactGuidedFactor_eq]
    have hσ2_pos : 0 < σn ^ 2 := sq_pos_of_pos hσn
    have h1 : ((0 + (Real.exp (-h) * σn) ^ 2) / (0 + σn ^ 2)) ^ ((1 + w) / 2) =
        Real.exp (-(1 + w) * h) := by
      have hexp2 : Real.exp (-h) ^ 2 = Real.exp (-2 * h) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [zero_add, zero_add, mul_pow, mul_div_cancel_right₀ _ hσ2_pos.ne', hexp2, ← Real.exp_mul]
      congr 1; ring
    have h2 : (b + σn ^ 2) / (b + (Real.exp (-h) * σn) ^ 2) =
        (1 + Real.exp y) / (1 + Real.exp (y - 2 * h)) := by
      have hσn1_sq : (Real.exp (-h) * σn) ^ 2 = b * Real.exp (y - 2 * h) := by
        rw [mul_pow, hσ2_eq]
        have hexp_sub : Real.exp (-h) ^ 2 * Real.exp y = Real.exp (y - 2 * h) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc
          Real.exp (-h) ^ 2 * (b * Real.exp y) = b * (Real.exp (-h) ^ 2 * Real.exp y) := by ring
          _ = b * Real.exp (y - 2 * h) := by rw [hexp_sub]
      rw [hσ2_eq, hσn1_sq]
      have hf1 : b + b * Real.exp y = b * (1 + Real.exp y) := by ring
      have hf2 : b + b * Real.exp (y - 2 * h) = b * (1 + Real.exp (y - 2 * h)) := by ring
      rw [hf1, hf2, mul_div_mul_left _ _ hb.ne']
    rw [h1, h2]
  rw [hfit, hexact, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hp1 : 0 < 1 + Real.exp (y + w * h) := by positivity
  have hp2 : 0 < 1 + Real.exp y := by positivity
  have hp3 : 0 < 1 + Real.exp (y - 2 * h) := by positivity
  have hrpos : 0 < (1 + Real.exp y) / (1 + Real.exp (y - 2 * h)) := div_pos hp2 hp3
  rw [Real.log_div (div_pos hp1 hp2).ne' (Real.rpow_pos_of_pos hrpos _).ne',
    Real.log_div hp1.ne' hp2.ne', Real.log_rpow hrpos, Real.log_div hp2.ne' hp3.ne',
    crossoverLogDefect, softplus, softplus, softplus]; ring

private theorem hasDerivAt_softplus (z : ℝ) :
    HasDerivAt softplus (logisticSigmoid z) z := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  exact hinner.log (by positivity)

private theorem hasDerivAt_logisticSigmoid (z : ℝ) :
    HasDerivAt logisticSigmoid (logisticSechSq z) z := by
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add 1
  convert (Real.hasDerivAt_exp z).div hden (by positivity) using 1
  · ext t; rfl
  · unfold logisticSechSq; ring

private theorem crossoverLogDefect_eq_integral (w h y : ℝ) :
    crossoverLogDefect w h y =
      ∫ s in (0 : ℝ)..h,
        (h - s) * (w ^ 2 * logisticSechSq (y + w * s) + 2 * w * logisticSechSq (y - 2 * s)) := by
  let d1 : ℝ → ℝ := fun s ↦ w * (logisticSigmoid (y + w * s) - logisticSigmoid (y - 2 * s))
  let d2 : ℝ → ℝ := fun s ↦
    w ^ 2 * logisticSechSq (y + w * s) + 2 * w * logisticSechSq (y - 2 * s)
  let G : ℝ → ℝ := fun s ↦ (h - s) * d1 s + crossoverLogDefect w s y
  have hl_pos : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y + w * t) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul w).const_add y
  have hl_neg : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y - 2 * t) (-2) s := fun s ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2)
    convert hm.const_add y using 1
    ext t; ring
  have hd0 : ∀ s : ℝ, HasDerivAt (fun t ↦ crossoverLogDefect w t y) (d1 s) s := by
    intro s
    have hc1 := (hasDerivAt_softplus (y + w * s)).comp s (hl_pos s)
    have hc2 := ((hasDerivAt_softplus (y - 2 * s)).comp s (hl_neg s)).const_mul (w / 2)
    convert (hc1.sub (hasDerivAt_const s ((1 + w / 2) * softplus y))).add hc2 using 1
    · ext t; simp [crossoverLogDefect]
    · ring
  have hd1 : ∀ s : ℝ, HasDerivAt d1 (d2 s) s := by
    intro s
    have hc1 := (hasDerivAt_logisticSigmoid (y + w * s)).comp s (hl_pos s)
    have hc2 := (hasDerivAt_logisticSigmoid (y - 2 * s)).comp s (hl_neg s)
    convert (hc1.sub hc2).const_mul w using 1
    · ext t; simp [d1]
    · ring
  have hdG : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt G ((h - s) * d2 s) s := by
    intro s _
    have hsub : HasDerivAt (fun t : ℝ ↦ h - t) (-1) s := by
      have hm : HasDerivAt (fun t : ℝ ↦ -1 * t) (-1) s := by
        simpa using (hasDerivAt_id s).const_mul (-1)
      convert hm.const_add h using 1
      ext t; ring
    convert (hsub.mul (hd1 s)).add (hd0 s) using 1
    ring
  have hcont_sech : Continuous logisticSechSq := by
    unfold logisticSechSq
    exact Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
      fun z ↦ by positivity
  have hint : IntervalIntegrable (fun s ↦ (h - s) * d2 s) volume 0 h := by
    refine Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul ?_) 0 h
    exact (continuous_const.mul (hcont_sech.comp (continuous_const.add
        (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (hcont_sech.comp (continuous_const.sub
        (continuous_const.mul continuous_id))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hint
  have hG0 : G 0 = 0 := by simp only [G, d1, crossoverLogDefect]; ring_nf
  have hGh : G h = crossoverLogDefect w h y := by simp [G]
  linarith

private theorem logisticSechSq_nonneg (z : ℝ) : 0 ≤ logisticSechSq z := by
  rw [logisticSechSq]; positivity

private theorem logisticSechSq_le_quarter (z : ℝ) : logisticSechSq z ≤ 1 / 4 := by
  rw [logisticSechSq, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - Real.exp z)]

private theorem logisticSechSq_neg (z : ℝ) : logisticSechSq (-z) = logisticSechSq z := by
  rw [logisticSechSq, logisticSechSq, Real.exp_neg]
  have hexp : 0 < Real.exp z := Real.exp_pos z
  field_simp [hexp.ne']; ring

private theorem logisticSechSq_mono_nonpos {z1 z2 : ℝ} (hz12 : z1 ≤ z2) (hz2 : z2 ≤ 0) :
    logisticSechSq z1 ≤ logisticSechSq z2 := by
  rw [logisticSechSq, logisticSechSq, div_le_div_iff₀ (by positivity) (by positivity)]
  have ht1 : 0 < Real.exp z1 := Real.exp_pos z1
  have ht12 : Real.exp z1 ≤ Real.exp z2 := Real.exp_le_exp.mpr hz12
  have ht21 : Real.exp z2 ≤ 1 := Real.exp_le_one_iff.mpr hz2
  have hident : Real.exp z2 * (1 + Real.exp z1) ^ 2 - Real.exp z1 * (1 + Real.exp z2) ^ 2 =
      (Real.exp z2 - Real.exp z1) * (1 - Real.exp z1 * Real.exp z2) := by ring
  have hprod : Real.exp z1 * Real.exp z2 ≤ 1 := by nlinarith
  nlinarith

private theorem step_mul_logisticSechSq_le_sub_sigmoid {a Δ : ℝ} (hΔ : 0 < Δ)
    (haΔ : a + Δ ≤ 0) :
    Δ * logisticSechSq a ≤ logisticSigmoid (a + Δ) - logisticSigmoid a := by
  have hcont : ContinuousOn logisticSigmoid (Set.Icc a (a + Δ)) :=
    fun z _ ↦ (hasDerivAt_logisticSigmoid z).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope logisticSigmoid logisticSechSq
    (by linarith) hcont fun z _ ↦ hasDerivAt_logisticSigmoid z
  have hmono : logisticSechSq a ≤ logisticSechSq ξ :=
    logisticSechSq_mono_nonpos hξ.1.le (le_trans hξ.2.le haΔ)
  have hΔ_eq : a + Δ - a = Δ := by ring
  rw [hΔ_eq, eq_div_iff hΔ.ne'] at hslope
  nlinarith

private theorem sum_filter_nonpos_logisticSechSq_le (x0 Δ : ℝ) (hΔ : 0 < Δ) (K : ℕ) :
    (∑ j ∈ (Finset.range K).filter (fun j : ℕ ↦ x0 + (j : ℝ) * Δ ≤ 0),
        Δ * logisticSechSq (x0 + (j : ℝ) * Δ)) ≤ 1 / 2 + Δ / 4 := by
  set S := (Finset.range K).filter (fun j : ℕ ↦ x0 + (j : ℝ) * Δ ≤ 0)
  by_cases hS : S.Nonempty
  · let M := S.max' hS
    have hM_mem : M ∈ S := Finset.max'_mem S hS
    have hM_lt : M < K := Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1
    have hM_nonpos : x0 + (M : ℝ) * Δ ≤ 0 := (Finset.mem_filter.mp hM_mem).2
    have hS_eq : S = Finset.range (M + 1) := by
      ext j
      constructor
      · exact fun hjS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hjS))
      · intro hj
        have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by nlinarith⟩
    rw [hS_eq, Finset.sum_range_succ]
    have htele : (∑ j ∈ Finset.range M, Δ * logisticSechSq (x0 + (j : ℝ) * Δ)) ≤
        logisticSigmoid (x0 + (M : ℝ) * Δ) - logisticSigmoid x0 := by
      calc
        (∑ j ∈ Finset.range M, Δ * logisticSechSq (x0 + (j : ℝ) * Δ)) ≤
            ∑ j ∈ Finset.range M,
              (logisticSigmoid (x0 + ((j + 1 : ℕ) : ℝ) * Δ) -
                logisticSigmoid (x0 + (j : ℝ) * Δ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : (j + 1 : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hstep : x0 + ((j + 1 : ℕ) : ℝ) * Δ = (x0 + (j : ℝ) * Δ) + Δ := by push_cast; ring
          rw [hstep]
          exact step_mul_logisticSechSq_le_sub_sigmoid hΔ (by nlinarith)
        _ = logisticSigmoid (x0 + (M : ℝ) * Δ) - logisticSigmoid (x0 + (0 : ℕ) * Δ) :=
          Finset.sum_range_sub (fun j : ℕ ↦ logisticSigmoid (x0 + (j : ℝ) * Δ)) M
        _ = logisticSigmoid (x0 + (M : ℝ) * Δ) - logisticSigmoid x0 := by simp
    have hsig_pos : 0 < logisticSigmoid x0 := by rw [logisticSigmoid]; positivity
    have hsig_le : logisticSigmoid (x0 + (M : ℝ) * Δ) ≤ 1 / 2 := by
      rw [logisticSigmoid, div_le_iff₀ (by positivity)]
      linarith [Real.exp_le_one_iff.mpr hM_nonpos]
    have hlast_le : Δ * logisticSechSq (x0 + (M : ℝ) * Δ) ≤ Δ / 4 := by
      nlinarith [logisticSechSq_le_quarter (x0 + (M : ℝ) * Δ)]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]; linarith

private theorem two_mul_h_sum_logisticSechSq_le (z0 h : ℝ) (hh : 0 < h) (K : ℕ) :
    2 * h * (∑ n ∈ Finset.range K, logisticSechSq (z0 - 2 * (n : ℝ) * h)) ≤ 1 + h := by
  rcases Nat.eq_zero_or_pos K with rfl | _
  · simp; linarith
  · set Δ := 2 * h
    have hΔ : 0 < Δ := by positivity
    have hrew : 2 * h * (∑ n ∈ Finset.range K, logisticSechSq (z0 - 2 * (n : ℝ) * h)) =
        ∑ n ∈ Finset.range K, Δ * logisticSechSq (z0 - (n : ℝ) * Δ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show z0 - 2 * (n : ℝ) * h = z0 - (n : ℝ) * Δ by simp [Δ]; ring]
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not (Finset.range K)
      (fun n : ℕ ↦ z0 - (n : ℝ) * Δ ≤ 0)]
    have hpart2 : (∑ n ∈ (Finset.range K).filter (fun n : ℕ ↦ ¬ (z0 - (n : ℝ) * Δ ≤ 0)),
        Δ * logisticSechSq (z0 - (n : ℝ) * Δ)) ≤ 1 / 2 + Δ / 4 := by
      have hsub : (Finset.range K).filter (fun n : ℕ ↦ ¬ (z0 - (n : ℝ) * Δ ≤ 0)) ⊆
          (Finset.range K).filter (fun n : ℕ ↦ -z0 + (n : ℝ) * Δ ≤ 0) := by
        intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, by linarith⟩
      calc
        (∑ n ∈ (Finset.range K).filter (fun n : ℕ ↦ ¬ (z0 - (n : ℝ) * Δ ≤ 0)),
            Δ * logisticSechSq (z0 - (n : ℝ) * Δ)) =
          ∑ n ∈ (Finset.range K).filter (fun n : ℕ ↦ ¬ (z0 - (n : ℝ) * Δ ≤ 0)),
            Δ * logisticSechSq (-z0 + (n : ℝ) * Δ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show z0 - (n : ℝ) * Δ = -(-z0 + (n : ℝ) * Δ) by ring, logisticSechSq_neg]
        _ ≤ ∑ n ∈ (Finset.range K).filter (fun n : ℕ ↦ -z0 + (n : ℝ) * Δ ≤ 0),
            Δ * logisticSechSq (-z0 + (n : ℝ) * Δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun n _ _ ↦ mul_nonneg hΔ.le (logisticSechSq_nonneg _)
        _ ≤ 1 / 2 + Δ / 4 := sum_filter_nonpos_logisticSechSq_le (-z0) Δ hΔ K
    have hpart1 : (∑ n ∈ (Finset.range K).filter (fun n : ℕ ↦ z0 - (n : ℝ) * Δ ≤ 0),
        Δ * logisticSechSq (z0 - (n : ℝ) * Δ)) ≤ 1 / 2 + Δ / 4 := by
      rw [Finset.sum_filter, ← Finset.sum_range_reflect]
      let x0 := z0 - ((K - 1 : ℕ) : ℝ) * Δ
      have hrefl : (∑ j ∈ Finset.range K,
          if z0 - ((K - 1 - j : ℕ) : ℝ) * Δ ≤ 0 then
            Δ * logisticSechSq (z0 - ((K - 1 - j : ℕ) : ℝ) * Δ) else 0) =
          ∑ j ∈ (Finset.range K).filter (fun j : ℕ ↦ x0 + (j : ℝ) * Δ ≤ 0),
            Δ * logisticSechSq (x0 + (j : ℝ) * Δ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ K - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
        rw [show z0 - ((K - 1 - j : ℕ) : ℝ) * Δ = x0 + (j : ℝ) * Δ by
          rw [Nat.cast_sub hj_le]; simp [x0]; ring]
      rw [hrefl]
      exact sum_filter_nonpos_logisticSechSq_le x0 Δ hΔ K
    have htot : (1 / 2 + Δ / 4) + (1 / 2 + Δ / 4) = 1 + h := by simp [Δ]; ring
    linarith

private theorem intervalIntegral_sum_range (f : ℕ → ℝ → ℝ) (a b : ℝ) (K : ℕ)
    (hf : ∀ n < K, IntervalIntegrable (f n) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ n ∈ Finset.range K, f n s) volume a b ∧
      (∑ n ∈ Finset.range K, ∫ s in a..b, f n s) =
        ∫ s in a..b, ∑ n ∈ Finset.range K, f n s := by
  induction K with
  | zero => simp [intervalIntegral.integral_zero]
  | succ k ih =>
    obtain ⟨hint_k, hsum_k⟩ := ih fun n hn ↦ hf n (Nat.lt_succ_of_lt hn)
    have hfk := hf k (Nat.lt_succ_self k)
    have heq : (fun s ↦ ∑ n ∈ Finset.range (k + 1), f n s) =
        fun s ↦ (∑ n ∈ Finset.range k, f n s) + f k s := by
      ext s; exact Finset.sum_range_succ (fun n ↦ f n s) k
    refine ⟨heq ▸ hint_k.add hfk, ?_⟩
    rw [Finset.sum_range_succ, hsum_k, heq, intervalIntegral.integral_add hint_k hfk]

/-! ### Uniform log-defect and 2-Wasserstein bounds on the discriminative crossover -/

/-- Uniform cumulative log-defect bounds on the discriminative crossover ($a = 0 < b$): for every
$w \ge 0$, $\sigma_0 > 0$, $h > 0$, and step count $K$,
$0 \le \log \Theta_K \le \frac{1 + h}{4} w(w + 2) h$, independent of $b$, $K$, and
$\sigma_{\min}$. -/
theorem log_discCrossoverMultiplier_bounds {b w σ0 h : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (hσ0 : 0 < σ0) (hh : 0 < h) (K : ℕ) :
    0 ≤ Real.log (discCrossoverMultiplier b w σ0 h K) ∧
      Real.log (discCrossoverMultiplier b w σ0 h K) ≤ (1 + h) / 4 * w * (w + 2) * h := by
  let y0 := Real.log (σ0 ^ 2 / b)
  let yn : ℕ → ℝ := fun n ↦ y0 - 2 * (n : ℝ) * h
  have hlog_sum : Real.log (discCrossoverMultiplier b w σ0 h K) =
      ∑ n ∈ Finset.range K, crossoverLogDefect w h (yn n) := by
    rw [discCrossoverMultiplier_eq, discFittedTotalFactor_eq, discExactTotalFactor_eq,
      ← Finset.prod_div_distrib]
    have hpos_div : ∀ n ∈ Finset.range K,
        fittedCoordFactor 1 (residualFactor b (σ0 * Real.exp (-(n : ℝ) * h))) w (Real.exp (-h)) /
          exactGuidedFactor 0 b w (σ0 * Real.exp (-(n : ℝ) * h))
            (σ0 * Real.exp (-((n + 1 : ℕ) : ℝ) * h)) ≠ 0 := by
      intro n _
      have hfit_pos := fittedCoordFactor_pos
        (residualFactor_nonneg hb.le (σ0 * Real.exp (-(n : ℝ) * h)))
        (residualFactor_le_one hb.le (σ0 * Real.exp (-(n : ℝ) * h))) le_rfl (Real.exp_pos (-h)) w
      have hex_pos := exactGuidedFactor_pos le_rfl hb.le
        (mul_pos hσ0 (Real.exp_pos (-(n : ℝ) * h)))
        (mul_pos hσ0 (Real.exp_pos (-((n + 1 : ℕ) : ℝ) * h))) w
      exact (div_pos hfit_pos hex_pos).ne'
    rw [Real.log_prod hpos_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hstep_σ : σ0 * Real.exp (-((n + 1 : ℕ) : ℝ) * h) =
        Real.exp (-h) * (σ0 * Real.exp (-(n : ℝ) * h)) := by
      push_cast
      rw [show -(n + 1 : ℝ) * h = -h + -(n : ℝ) * h by ring, Real.exp_add]; ring
    have hyn_eq : Real.log ((σ0 * Real.exp (-(n : ℝ) * h)) ^ 2 / b) = yn n := by
      have hrew : (σ0 * Real.exp (-(n : ℝ) * h)) ^ 2 / b =
          (σ0 ^ 2 / b) * Real.exp (-2 * (n : ℝ) * h) := by
        have hexp2 : Real.exp (-(n : ℝ) * h) ^ 2 = Real.exp (-2 * (n : ℝ) * h) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, hexp2]; ring
      rw [hrew, Real.log_mul (div_pos (sq_pos_of_pos hσ0) hb).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      simp [yn, y0]; ring
    rw [hstep_σ,
      log_fitted_div_exact_eq_crossoverLogDefect hb (mul_pos hσ0 (Real.exp_pos (-(n : ℝ) * h))),
      hyn_eq]
  rw [hlog_sum]
  have hcont_sech : Continuous logisticSechSq := by
    unfold logisticSechSq
    exact Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
      fun z ↦ by positivity
  let f : ℕ → ℝ → ℝ := fun n s ↦
    (h - s) * (w ^ 2 * logisticSechSq (yn n + w * s) + 2 * w * logisticSechSq (yn n - 2 * s))
  have hf_int : ∀ n < K, IntervalIntegrable (f n) volume 0 h := by
    intro n _
    refine Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul ?_) 0 h
    exact (continuous_const.mul (hcont_sech.comp (continuous_const.add
        (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (hcont_sech.comp (continuous_const.sub
        (continuous_const.mul continuous_id))))
  obtain ⟨hint_sum, hsum_int'⟩ := intervalIntegral_sum_range f 0 h K hf_int
  have hsum_int : (∑ n ∈ Finset.range K, crossoverLogDefect w h (yn n)) =
      ∫ s in (0 : ℝ)..h, ∑ n ∈ Finset.range K, f n s := by
    rw [← hsum_int']
    exact Finset.sum_congr rfl fun n _ ↦ crossoverLogDefect_eq_integral w h (yn n)
  rw [hsum_int]
  let C := (1 + h) / (2 * h) * w * (w + 2)
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..h, ∑ n ∈ Finset.range K, f n s := by
    refine intervalIntegral.integral_nonneg hh.le fun s hs ↦ Finset.sum_nonneg fun n _ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr hs.2)
      (add_nonneg (mul_nonneg (sq_nonneg w) (logisticSechSq_nonneg _))
        (mul_nonneg (by positivity) (logisticSechSq_nonneg _)))
  refine ⟨hnonneg, ?_⟩
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) h,
      (∑ n ∈ Finset.range K, f n s) ≤ C * (h - s) := by
    intro s hs
    have hsum_eq : (∑ n ∈ Finset.range K, f n s) =
        (h - s) * (w ^ 2 * (∑ n ∈ Finset.range K, logisticSechSq ((y0 + w * s) - 2 * (n : ℝ) * h)) +
          2 * w * (∑ n ∈ Finset.range K, logisticSechSq ((y0 - 2 * s) - 2 * (n : ℝ) * h))) := by
      dsimp only [f]
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have ha1 : yn n + w * s = (y0 + w * s) - 2 * (n : ℝ) * h := by simp [yn]; ring
      have ha2 : yn n - 2 * s = (y0 - 2 * s) - 2 * (n : ℝ) * h := by simp [yn]; ring
      rw [ha1, ha2]
    rw [hsum_eq]
    have hb1 : ∑ n ∈ Finset.range K, logisticSechSq ((y0 + w * s) - 2 * (n : ℝ) * h) ≤
        (1 + h) / (2 * h) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact two_mul_h_sum_logisticSechSq_le (y0 + w * s) h hh K
    have hb2 : ∑ n ∈ Finset.range K, logisticSechSq ((y0 - 2 * s) - 2 * (n : ℝ) * h) ≤
        (1 + h) / (2 * h) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact two_mul_h_sum_logisticSechSq_le (y0 - 2 * s) h hh K
    have hcomb : w ^ 2 * (∑ n ∈ Finset.range K, logisticSechSq ((y0 + w * s) - 2 * (n : ℝ) * h)) +
        2 * w * (∑ n ∈ Finset.range K, logisticSechSq ((y0 - 2 * s) - 2 * (n : ℝ) * h)) ≤ C := by
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      have h2w : 0 ≤ 2 * w := by positivity
      have hC_eq : w ^ 2 * ((1 + h) / (2 * h)) + 2 * w * ((1 + h) / (2 * h)) = C := by
        simp [C]; ring
      nlinarith
    calc
      (h - s) * (w ^ 2 * (∑ n ∈ Finset.range K, logisticSechSq ((y0 + w * s) - 2 * (n : ℝ) * h)) +
          2 * w * (∑ n ∈ Finset.range K, logisticSechSq ((y0 - 2 * s) - 2 * (n : ℝ) * h))) ≤
        (h - s) * C := mul_le_mul_of_nonneg_left hcomb (sub_nonneg.mpr hs.2)
      _ = C * (h - s) := mul_comm _ _
  have hint_rhs : IntervalIntegrable (fun s ↦ C * (h - s)) volume 0 h :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  have hmono := intervalIntegral.integral_mono_on hh.le hint_sum hint_rhs hpointwise
  have heval : (∫ s in (0 : ℝ)..h, C * (h - s)) = (1 + h) / 4 * w * (w + 2) * h := by
    let H : ℝ → ℝ := fun s ↦ -C * (h - s) ^ 2 / 2
    have hdH : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt H (C * (h - s)) s := by
      intro s _
      have hsub : HasDerivAt (fun t : ℝ ↦ h - t) (-1) s := by
        have hm : HasDerivAt (fun t : ℝ ↦ -1 * t) (-1) s := by
          simpa using (hasDerivAt_id s).const_mul (-1)
        convert hm.const_add h using 1
        ext t; ring
      convert ((hsub.pow 2).const_mul (-C)).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdH hint_rhs]
    simp only [H, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, zero_sub, C]
    field_simp [hh.ne']; ring
  linarith

/-- For $0 < h \le 1$ and $w \ge 0$, the crossover multiplier satisfies
$1 \le \Theta_K \le \mathrm{e}^{w(w+2)h/2}$. -/
theorem discCrossoverMultiplier_sub_one_le {b w σ0 h : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (hσ0 : 0 < σ0) (hh : 0 < h) (hh1 : h ≤ 1) (K : ℕ) :
    1 ≤ discCrossoverMultiplier b w σ0 h K ∧
      discCrossoverMultiplier b w σ0 h K ≤ Real.exp (w * (w + 2) * h / 2) := by
  have hfit_pos : 0 < discFittedTotalFactor b w σ0 h K := by
    rw [discFittedTotalFactor_eq]
    exact Finset.prod_pos fun n _ ↦ fittedCoordFactor_pos
      (residualFactor_nonneg hb.le _) (residualFactor_le_one hb.le _) le_rfl (Real.exp_pos _) w
  have hex_pos : 0 < discExactTotalFactor b w σ0 h K :=
    (discExactTotalFactor_pos_and_le_one hb hw hσ0 hh.le K).1
  have hΘ_pos : 0 < discCrossoverMultiplier b w σ0 h K := div_pos hfit_pos hex_pos
  obtain ⟨hlog0, hlog_le⟩ := log_discCrossoverMultiplier_bounds hb hw hσ0 hh K
  have h1h : (1 + h) / 4 * w * (w + 2) * h ≤ w * (w + 2) * h / 2 := by
    have hw_prod : 0 ≤ w * (w + 2) * h := by positivity
    nlinarith
  rw [← Real.exp_log hΘ_pos]
  exact ⟨Real.one_le_exp hlog0, Real.exp_le_exp.mpr (le_trans hlog_le h1h)⟩

/-- Pushforward laws of the fitted and exact terminal states on a probability space $(\Omega, P)$
are genuine probability measures on $\mathbb{R}$. -/
theorem isProbabilityMeasure_discFitted_and_discExact {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ0 : Ω → ℝ} (hξ0 : AEMeasurable ξ0 P)
    (b w σ0 h : ℝ) (K : ℕ) :
    IsProbabilityMeasure (P.map (fun ω ↦ discFittedTotalFactor b w σ0 h K * ξ0 ω)) ∧
      IsProbabilityMeasure (P.map (fun ω ↦ discExactTotalFactor b w σ0 h K * ξ0 ω)) :=
  ⟨⟨by rw [Measure.map_apply_of_aemeasurable (hξ0.const_mul _) MeasurableSet.univ]; simp⟩,
   ⟨by rw [Measure.map_apply_of_aemeasurable (hξ0.const_mul _) MeasurableSet.univ]; simp⟩⟩

/-- Extended 2-Wasserstein bound between the pushforward laws of the fitted step and the exact
guided flow on a discriminative coordinate ($a = 0 < b$) for a uniform $\lambda$-mesh of step
$0 < h \le 1$. -/
theorem wassersteinEDist_discFitted_discExact_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {ξ0 : Ω → ℝ} (hξ0 : MemLp ξ0 2 P)
    {b w σ0 h : ℝ} (hb : 0 < b) (hw : 0 ≤ w) (hσ0 : 0 < σ0) (hh : 0 < h) (hh1 : h ≤ 1)
    (K : ℕ) :
    TauCeti.wassersteinEDist 2
        (P.map (fun ω ↦ discFittedTotalFactor b w σ0 h K * ξ0 ω))
        (P.map (fun ω ↦ discExactTotalFactor b w σ0 h K * ξ0 ω)) ≤
      ENNReal.ofReal ((Real.exp (w * (w + 2) * h / 2) - 1) *
        Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P)) := by
  let ξFit : Ω → ℝ := fun ω ↦ discFittedTotalFactor b w σ0 h K * ξ0 ω
  let ξEx : Ω → ℝ := fun ω ↦ discExactTotalFactor b w σ0 h K * ξ0 ω
  have hFit_meas : AEMeasurable ξFit P := hξ0.aemeasurable.const_mul _
  have hEx_meas : AEMeasurable ξEx P := hξ0.aemeasurable.const_mul _
  let π := P.map (fun ω ↦ (ξFit ω, ξEx ω))
  have hcoup : TauCeti.IsCoupling π (P.map ξFit) (P.map ξEx) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hFit_meas hEx_meas rfl rfl
  have hw_le := TauCeti.wassersteinEDist_le hcoup 2
  have hed_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  rw [eLpNorm_map_measure hed_meas (hFit_meas.prodMk hEx_meas)] at hw_le
  let c := discFittedTotalFactor b w σ0 h K - discExactTotalFactor b w σ0 h K
  have hfn_eq : ((fun z : ℝ × ℝ ↦ edist z.1 z.2) ∘ fun ω ↦ (ξFit ω, ξEx ω)) =
      fun ω ↦ ‖(c • ξ0) ω‖ₑ := by
    ext ω
    simp only [Function.comp_apply, eDist_eq_eNorm_sub, Pi.smul_apply, smul_eq_mul, ξFit, ξEx, c]
    congr 1; ring
  rw [hfn_eq, eLpNorm_eNorm _ (hξ0.aestronglyMeasurable.const_smul c), eLpNorm_const_smul] at hw_le
  obtain ⟨hΘ1, hΘ_le⟩ := discCrossoverMultiplier_sub_one_le hb hw hσ0 hh hh1 K
  obtain ⟨hex_pos, hex_le⟩ := discExactTotalFactor_pos_and_le_one hb hw hσ0 hh.le K
  have hc_eq : c = (discCrossoverMultiplier b w σ0 h K - 1) * discExactTotalFactor b w σ0 h K := by
    rw [discCrossoverMultiplier_eq]; field_simp [hex_pos.ne']; simp [c]
  have hc_nonneg : 0 ≤ c := by rw [hc_eq]; exact mul_nonneg (sub_nonneg.mpr hΘ1) hex_pos.le
  have hc_le : c ≤ Real.exp (w * (w + 2) * h / 2) - 1 := by
    rw [hc_eq]
    calc
      (discCrossoverMultiplier b w σ0 h K - 1) * discExactTotalFactor b w σ0 h K ≤
          (discCrossoverMultiplier b w σ0 h K - 1) * 1 :=
        mul_le_mul_of_nonneg_left hex_le (sub_nonneg.mpr hΘ1)
      _ = discCrossoverMultiplier b w σ0 h K - 1 := mul_one _
      _ ≤ Real.exp (w * (w + 2) * h / 2) - 1 := by linarith
  have henorm_c : ‖c‖ₑ ≤ ENNReal.ofReal (Real.exp (w * (w + 2) * h / 2) - 1) := by
    rw [Real.eNorm_eq_ofReal hc_nonneg]; exact ENNReal.ofReal_le_ofReal hc_le
  have heLp_ξ0 : eLpNorm ξ0 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P)) := by
    rw [hξ0.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
    rw [Real.sqrt_eq_rpow, one_div]
  have hexp_nonneg : 0 ≤ Real.exp (w * (w + 2) * h / 2) - 1 := le_trans hc_nonneg hc_le
  calc
    TauCeti.wassersteinEDist 2 (P.map ξFit) (P.map ξEx) ≤ ‖c‖ₑ * eLpNorm ξ0 2 P := hw_le
    _ = ‖c‖ₑ * ENNReal.ofReal (Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P)) := by rw [heLp_ξ0]
    _ ≤ ENNReal.ofReal (Real.exp (w * (w + 2) * h / 2) - 1) *
          ENNReal.ofReal (Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P)) :=
      mul_le_mul_of_nonneg_right henorm_c zero_le
    _ = ENNReal.ofReal ((Real.exp (w * (w + 2) * h / 2) - 1) *
          Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P)) :=
      (ENNReal.ofReal_mul hexp_nonneg).symm

/-- Real-valued 2-Wasserstein bound
$W_2(\mathrm{Law}(\xi_K^{\mathrm{fit}}), \mathrm{Law}(\xi_K^{\mathrm{ex}})) \le
(\mathrm{e}^{w(w+2)h/2} - 1)(\mathbb{E}|\xi_0|^2)^{1/2}$ on the discriminative crossover. -/
theorem toReal_wassersteinEDist_discFitted_discExact_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {ξ0 : Ω → ℝ} (hξ0 : MemLp ξ0 2 P)
    {b w σ0 h : ℝ} (hb : 0 < b) (hw : 0 ≤ w) (hσ0 : 0 < σ0) (hh : 0 < h) (hh1 : h ≤ 1)
    (K : ℕ) :
    (TauCeti.wassersteinEDist 2
        (P.map (fun ω ↦ discFittedTotalFactor b w σ0 h K * ξ0 ω))
        (P.map (fun ω ↦ discExactTotalFactor b w σ0 h K * ξ0 ω))).toReal ≤
      (Real.exp (w * (w + 2) * h / 2) - 1) * Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P) := by
  have hle := wassersteinEDist_discFitted_discExact_le P hξ0 hb hw hσ0 hh hh1 K
  have hexp_nonneg : 0 ≤ Real.exp (w * (w + 2) * h / 2) - 1 := by
    have harg : 0 ≤ w * (w + 2) * h / 2 := by positivity
    linarith [Real.one_le_exp harg]
  have hrhs_nonneg : 0 ≤ (Real.exp (w * (w + 2) * h / 2) - 1) *
      Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P) :=
    mul_nonneg hexp_nonneg (Real.sqrt_nonneg _)
  calc
    (TauCeti.wassersteinEDist 2
        (P.map (fun ω ↦ discFittedTotalFactor b w σ0 h K * ξ0 ω))
        (P.map (fun ω ↦ discExactTotalFactor b w σ0 h K * ξ0 ω))).toReal ≤
      (ENNReal.ofReal ((Real.exp (w * (w + 2) * h / 2) - 1) *
        Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = (Real.exp (w * (w + 2) * h / 2) - 1) * Real.sqrt (∫ ω, |ξ0 ω| ^ 2 ∂P) :=
      ENNReal.toReal_ofReal hrhs_nonneg

/-! ### Intended-domain joint 3-layer and Gaussian Wasserstein non-vacuity witness -/

/-- Explicit 3-dimensional class covariance $\mathrm{diag}(0, 0, 1)$ exhibiting shared-normal,
discriminative-normal, and tangential coordinates simultaneously. -/
def exampleClassCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 0, 1]

theorem exampleClassCov_eq : exampleClassCov = Matrix.diagonal ![0, 0, 1] := by
  rfl

/-- Explicit 3-dimensional marginal covariance $\mathrm{diag}(0, 1, 2)$ paired with
`exampleClassCov`. -/
def exampleMarginalCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 1, 2]

theorem exampleMarginalCov_eq : exampleMarginalCov = Matrix.diagonal ![0, 1, 2] := by
  rfl

/-- `(exampleClassCov, exampleMarginalCov)` forms a genuine commuting class--marginal covariance
pair on $\mathbb{R}^3$. -/
theorem isCommutingClassMarginalPair_example :
    IsCommutingClassMarginalPair exampleClassCov exampleMarginalCov := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hCc_herm : exampleClassCov.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exampleClassCov_eq]
  have hCu_herm : exampleMarginalCov.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exampleMarginalCov_eq]
  refine isCommutingClassMarginalPair_of_shared_eigenbasis hCc_herm hCu_herm e
    ![0, 0, 1] ![0, 1, 2] (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · ext j
    fin_cases i <;> fin_cases j <;> simp [e, exampleClassCov_eq, EuclideanSpace.basisFun_apply]
  · ext j
    fin_cases i <;> fin_cases j <;> simp [e, exampleMarginalCov_eq, EuclideanSpace.basisFun_apply]
  · fin_cases i <;> norm_num

/-- Joint intended-domain witness verifying simultaneous presence of shared-normal ($a = b = 0$),
discriminative-normal ($a = 0 < b$), and tangential ($0 < a < b$) eigen-coordinates with coordinate
sign preservation on `EuclideanSpace ℝ (Fin 3)`, alongside the concrete standard Gaussian
$\mathcal{N}(0, 1)$ specialization of the uniform crossover $W_2$ error bound. -/
theorem example_three_layer_and_wasserstein_witness {w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h)
    (hh1 : h ≤ 1) (K : ℕ) :
    IsCommutingClassMarginalPair exampleClassCov exampleMarginalCov ∧
    (let e := EuclideanSpace.basisFun (Fin 3) ℝ
     let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 2]
     0 < ⟪e 0, guidedFittedStep w (Real.exp (-h)) x
          (gaussianDenoiser exampleClassCov 1 x)
          (gaussianDenoiser exampleMarginalCov 1 x)⟫_ℝ ∧
     ⟪e 1, guidedFittedStep w (Real.exp (-h)) x
          (gaussianDenoiser exampleClassCov 1 x)
          (gaussianDenoiser exampleMarginalCov 1 x)⟫_ℝ < 0 ∧
     0 < ⟪e 2, guidedFittedStep w (Real.exp (-h)) x
          (gaussianDenoiser exampleClassCov 1 x)
          (gaussianDenoiser exampleMarginalCov 1 x)⟫_ℝ) ∧
    (TauCeti.wassersteinEDist 2
        ((ProbabilityTheory.gaussianReal 0 1).map
          (fun z : ℝ ↦ discFittedTotalFactor 1 w 1 h K * z))
        ((ProbabilityTheory.gaussianReal 0 1).map
          (fun z : ℝ ↦ discExactTotalFactor 1 w 1 h K * z))).toReal ≤
      Real.exp (w * (w + 2) * h / 2) - 1 := by
  refine ⟨isCommutingClassMarginalPair_example, ?_, ?_⟩
  · let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 2]
    have hec : ∀ i : Fin 3, exampleClassCov.toEuclideanLin (e i) = (![(0 : ℝ), 0, 1] i) • e i := by
      intro i; ext j
      fin_cases i <;> fin_cases j <;> simp [e, exampleClassCov_eq, EuclideanSpace.basisFun_apply]
    have heu : ∀ i : Fin 3,
        exampleMarginalCov.toEuclideanLin (e i) = (![(0 : ℝ), 1, 2] i) • e i := by
      intro i; ext j
      fin_cases i <;> fin_cases j <;>
        simp [e, exampleMarginalCov_eq, EuclideanSpace.basisFun_apply]
    have hx0 : 0 < ⟪e 0, x⟫_ℝ := by simp [e, x, EuclideanSpace.inner_single_left]
    have hx1 : ⟪e 1, x⟫_ℝ < 0 := by simp [e, x, EuclideanSpace.inner_single_left]
    have hx2 : 0 < ⟪e 2, x⟫_ℝ := by simp [e, x, EuclideanSpace.inner_single_left]
    exact ⟨(inner_guidedFittedStep_pos_iff isCommutingClassMarginalPair_example zero_lt_one
        (Real.exp_pos _) w e ![(0 : ℝ), 0, 1] ![(0 : ℝ), 1, 2] hec heu x 0).mpr hx0,
      (inner_guidedFittedStep_neg_iff isCommutingClassMarginalPair_example zero_lt_one
        (Real.exp_pos _) w e ![(0 : ℝ), 0, 1] ![(0 : ℝ), 1, 2] hec heu x 1).mpr hx1,
      (inner_guidedFittedStep_pos_iff isCommutingClassMarginalPair_example zero_lt_one
        (Real.exp_pos _) w e ![(0 : ℝ), 0, 1] ![(0 : ℝ), 1, 2] hec heu x 2).mpr hx2⟩
  · have hmem : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    have hbound := toReal_wassersteinEDist_discFitted_discExact_le
      (ProbabilityTheory.gaussianReal 0 1) hmem zero_lt_one hw zero_lt_one hh hh1 K
    simp only [id_eq] at hbound
    have hint_sq : (∫ z : ℝ, |z| ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) = 1 := by
      have habs : (fun z : ℝ ↦ |z| ^ 2) = fun z : ℝ ↦ z ^ 2 := by ext z; exact sq_abs z
      rw [habs]
      have hvar := ProbabilityTheory.variance_eq_sub hmem
      simp only [ProbabilityTheory.variance_id_gaussianReal, Pi.pow_apply, id_eq,
        ProbabilityTheory.integral_id_gaussianReal] at hvar
      norm_num at hvar
      linarith
    rw [hint_sq, Real.sqrt_one, mul_one] at hbound
    exact hbound

end Papers.arxiv_2607_07665
