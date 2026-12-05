module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Papers.arxiv_2605_01586.Basic
public import Papers.arxiv_2605_01586.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance

/-!
# Pearson IV–NEF-CHS Conjugate Bayesian Statistical Model (§12)

Formalizes Section 12 of Luc Devroye and Joe R. Hill, *"The Pearson IV distribution: Random
variate generation and applications"* (`arXiv:2605.01586`), under standard Lean axioms:

* **Prior distribution and literal-constant note**: Literal normalizing constant
  `bayesPriorConstLiteral` with `Γ(m₀)` and Case-1 counterexample at `(μ₀, m₀) = (0, 2)`
  (`∫ = 2 ≠ 1`), alongside the corrected `bayesPriorConst` (`Γ(m₀ + 1)`), identification with
  `pearsonIVGamma`, probability measure instance, mean `μ₀`, and variance
  `(μ₀ ^ 2 + 1) / (m₀ - 1)`.
* **Sampling family `NEF-CHS(μ, n)`**: Mean `n * μ`, variance `n * (μ ^ 2 + 1)`, and sample-mean
  moments `𝔼[X / n] = μ`, `Var(X / n) = (μ ^ 2 + 1) / n`.
* **Conjugate Bayes updating**: Posterior kernel `bayesPosteriorKernel`, Markov kernel instance,
  joint composition-product reversal `(prior ⊗ₘ nefChsKernel n).map Prod.swap =
  pearsonIVNefChsMeasure ⊗ₘ bayesPosteriorKernel`, prior predictive law identification,
  `IsBayesPosterior`, and posterior mean and variance.
* **Prior predictive and posterior predictive**: Density normalization (`∫ = 1`), probability
  measure instance, `L¹` integrability, prior predictive mean `n * μ₀` and variance
  `n * (μ₀ ^ 2 + 1) * (m₀ + n) / (m₀ - 1)`, and hierarchical conditional-distribution
  identification for `(μ, (Y, Z))`.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set

/-! ### 1. Prior Normalizing Constant and Literal `Γ(m₀)` Counterexample -/

/-- Literal Section 12 normalizing constant `K(μ₀, m₀)` printed with `Γ(m₀)` instead of
`Γ(m₀ + 1)` (`main.tex:1197-1200`). -/
def bayesPriorConstLiteral (μ₀ m₀ : ℝ) : ℝ :=
  if 0 < m₀ then
    4 ^ (m₀ / 2) *
        ‖Complex.Gamma ((m₀ / 2 + 1 : ℝ) - (m₀ * μ₀ / 2 : ℝ) * Complex.I)‖ ^ 2 /
      (Real.pi * Real.Gamma m₀)
  else 0

/-- Definitional unfolding of `bayesPriorConstLiteral`. -/
theorem bayesPriorConstLiteral_def (μ₀ m₀ : ℝ) :
    bayesPriorConstLiteral μ₀ m₀ =
      if 0 < m₀ then
        4 ^ (m₀ / 2) *
            ‖Complex.Gamma ((m₀ / 2 + 1 : ℝ) - (m₀ * μ₀ / 2 : ℝ) * Complex.I)‖ ^ 2 /
          (Real.pi * Real.Gamma m₀)
      else 0 := by
  rw [bayesPriorConstLiteral]

/-- Case-1 discrepancy note for `main.tex:1199`: at `(μ₀, m₀) = (0, 2)`, the literal expression
`bayesPriorConstLiteral 0 2 = 4 / π` differs from `pearsonIVGamma (2 / 2 + 1) (2 * 0) = 2 / π`,
and the resulting unnormalized density integrates to `2` rather than `1`. -/
theorem bayesPriorConstLiteral_counterexample :
    bayesPriorConstLiteral 0 2 ≠ pearsonIVGamma (2 / 2 + 1) (2 * 0) ∧
      ∫ x : ℝ, bayesPriorConstLiteral 0 2 *
          Real.exp (2 * 0 * Real.arctan x - (2 / 2 + 1) * Real.log (1 + x ^ 2)) = 2 := by
  have hc2 : Complex.Gamma ((2 / 2 + 1 : ℝ) : ℂ) = 1 := by
    rw [show ((2 / 2 + 1 : ℝ) : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial]
    norm_num
  have hlit : bayesPriorConstLiteral 0 2 = 4 / Real.pi := by
    rw [bayesPriorConstLiteral_def, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim]
    simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero, hc2]
    have hr2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hr2, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hgam : pearsonIVGamma (2 / 2 + 1) (2 * 0) = 2 / Real.pi := by
    rw [pearsonIVGamma_of_gt (by norm_num : (1 / 2 : ℝ) < 2 / 2 + 1) (2 * 0)]
    simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero, hc2]
    have hr3 : Real.Gamma (2 * (2 / 2 + 1) - 1) = 2 := by
      rw [show 2 * (2 / 2 + 1 : ℝ) - 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [hr3, show (2 / 2 + 1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
    ring
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [hlit, hgam] at heq
    have h42 := congrArg (· * Real.pi) heq
    field_simp [Real.pi_ne_zero] at h42
    norm_num at h42
  · have hfn : (fun x : ℝ ↦ bayesPriorConstLiteral 0 2 *
        Real.exp (2 * 0 * Real.arctan x - (2 / 2 + 1) * Real.log (1 + x ^ 2))) =
        fun x : ℝ ↦ 2 * pearsonIVDensity (2 / 2 + 1) (2 * 0) x := by
      ext x
      rw [hlit, pearsonIVDensity_of_gt (by norm_num : (1 / 2 : ℝ) < 2 / 2 + 1) (2 * 0) x,
        hgam, mul_zero, zero_mul, Real.exp_zero, mul_one, zero_sub, Real.exp_neg,
        mul_comm (2 / 2 + 1 : ℝ), Real.exp_mul, Real.exp_log (by positivity : (0 : ℝ) < 1 + x ^ 2)]
      ring
    rw [hfn, integral_const_mul,
      integral_pearsonIVDensity_eq_one (by norm_num : (1 / 2 : ℝ) < 2 / 2 + 1) (2 * 0),
      mul_one]

/-- Identification of the corrected prior normalizing constant `bayesPriorConst μ₀ m₀` with
`pearsonIVGamma (m₀ / 2 + 1) (m₀ * μ₀)` for `m₀ > -1` (`main.tex:1190, 1197-1200`). -/
theorem bayesPriorConst_eq_pearsonIVGamma {m₀ : ℝ} (hm₀ : -1 < m₀) (μ₀ : ℝ) :
    bayesPriorConst μ₀ m₀ = pearsonIVGamma (m₀ / 2 + 1) (m₀ * μ₀) := by
  rw [bayesPriorConst_def, ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim,
    pearsonIVGamma_of_gt (by linarith : 1 / 2 < m₀ / 2 + 1) (m₀ * μ₀),
    show m₀ / 2 + 1 - 1 = m₀ / 2 by ring, show 2 * (m₀ / 2 + 1) - 1 = m₀ + 1 by ring]

/-- The `Pearson IV(μ₀, m₀)` prior measure is a probability measure for `m₀ > -1`. -/
theorem isProbabilityMeasure_bayesPriorMeasure {m₀ : ℝ} (hm₀ : -1 < m₀) (μ₀ : ℝ) :
    IsProbabilityMeasure (bayesPriorMeasure μ₀ m₀) := by
  rw [bayesPriorMeasure_def]
  exact isProbabilityMeasure_pearsonIVLaw (by linarith) (m₀ * μ₀)

/-- Mean of the `Pearson IV(μ₀, m₀)` prior for `m₀ > 0` (`main.tex:1207`). -/
theorem bayesPrior_mean {m₀ : ℝ} (hm₀ : 0 < m₀) (μ₀ : ℝ) :
    ∫ x, x ∂bayesPriorMeasure μ₀ m₀ = μ₀ := by
  rw [bayesPriorMeasure_def, pearsonIV_mean (by linarith : 1 < m₀ / 2 + 1)]
  field_simp [hm₀.ne']
  ring

/-- Variance of the `Pearson IV(μ₀, m₀)` prior for `m₀ > 1` (`main.tex:1207`). -/
theorem bayesPrior_variance {m₀ : ℝ} (hm₀ : 1 < m₀) (μ₀ : ℝ) :
    Var[id; bayesPriorMeasure μ₀ m₀] = (μ₀ ^ 2 + 1) / (m₀ - 1) := by
  rw [bayesPriorMeasure_def, pearsonIV_variance (by linarith : 3 / 2 < m₀ / 2 + 1),
    show m₀ / 2 + 1 - 1 = m₀ / 2 by ring, show 2 * (m₀ / 2 + 1) - 3 = m₀ - 1 by ring]
  field_simp [show m₀ ≠ 0 by linarith, show m₀ - 1 ≠ 0 by linarith]
  ring

/-! ### 2. `NEF-CHS(μ, n)` Sampling Moments -/

private lemma nefChsKernel_eq (n μ : ℝ) :
    nefChsKernel n μ = PaperLib.ProbabilityTheory.nefChsMeasure μ n :=
  PaperLib.ProbabilityTheory.nefChsKernel_apply n μ

/-- Mean `n * μ` of `nefChsKernel n μ` for `n > 0` (`main.tex:1225`). -/
theorem nefChs_mean {n : ℝ} (hn : 0 < n) (μ : ℝ) :
    ∫ x, x ∂nefChsKernel n μ = n * μ := by
  rw [nefChsKernel_eq]
  exact PaperLib.ProbabilityTheory.integral_id_nefChsMeasure hn μ

/-- Variance `n * (μ ^ 2 + 1)` of `nefChsKernel n μ` for `n > 0` (`main.tex:1225`). -/
theorem nefChs_variance {n : ℝ} (hn : 0 < n) (μ : ℝ) :
    Var[id; nefChsKernel n μ] = n * (μ ^ 2 + 1) := by
  rw [nefChsKernel_eq]
  exact PaperLib.ProbabilityTheory.variance_id_nefChsMeasure hn μ

/-- Sample-mean moments for `X / n` under `X ~ NEF-CHS(μ, n)` (`main.tex:1227`). -/
theorem nefChs_sampleMean_moments {n : ℝ} (hn : 0 < n) (μ : ℝ) :
    ∫ x, x / n ∂nefChsKernel n μ = μ ∧
      Var[fun x ↦ x / n; nefChsKernel n μ] = (μ ^ 2 + 1) / n := by
  refine ⟨?_, ?_⟩
  · rw [integral_div, nefChs_mean hn μ, mul_div_cancel_left₀ _ hn.ne']
  · have hdiv : (fun x : ℝ ↦ x / n) = fun x : ℝ ↦ n⁻¹ * id x := by
      ext x
      simp [div_eq_mul_inv, mul_comm]
    rw [hdiv, variance_const_mul, nefChs_variance hn μ]
    field_simp [hn.ne']

/-! ### 3. Measurability, Posterior Kernel, and Conjugate Bayes Disintegration -/

private lemma pearsonIVLaw_eq_withDensity (a s : ℝ) :
    pearsonIVLaw a s = volume.withDensity (ProbabilityTheory.pearsonIVPDF a s) :=
  ProbabilityTheory.pearsonIVMeasure_def a s

private lemma pearsonIVPDF_eq_ofReal (a s : ℝ) :
    ProbabilityTheory.pearsonIVPDF a s =
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.pearsonIVPDFReal a s x) :=
  funext (ProbabilityTheory.pearsonIVPDF_apply a s)

private lemma lintegral_mul_pearsonIVLaw (a s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂pearsonIVLaw a s = ∫⁻ x, ProbabilityTheory.pearsonIVPDF a s x * g x ∂volume := by
  rw [pearsonIVLaw_eq_withDensity, lintegral_withDensity_eq_lintegral_mul]
  · rfl
  · rw [pearsonIVPDF_eq_ofReal]
    exact (ProbabilityTheory.measurable_pearsonIVPDFReal a s).ennreal_ofReal
  · exact hg

private lemma continuous_pearsonIVGamma (a : ℝ) : Continuous (pearsonIVGamma a) := by
  by_cases ha : 1 / 2 < a
  · have hfn : pearsonIVGamma a = fun s ↦
        4 ^ (a - 1) * ‖Complex.Gamma ((a : ℂ) - (s / 2 : ℝ) * Complex.I)‖ ^ 2 /
          (Real.pi * Real.Gamma (2 * a - 1)) :=
      funext (ProbabilityTheory.pearsonIVConst_of_gt ha)
    rw [hfn]
    refine (continuous_const.mul ((Continuous.norm ?_).pow 2)).div_const _
    refine continuous_iff_continuousAt.mpr fun s ↦ ?_
    have hs : ∀ m : ℕ, (a : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.neg_re,
        Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcont : Continuous (fun s : ℝ ↦ (a : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma)
      (Complex.continuousAt_Gamma _ hs) hcont.continuousAt
  · rw [show pearsonIVGamma a = fun _ ↦ 0 from
      funext (ProbabilityTheory.pearsonIVConst_of_le (not_lt.mp ha))]
    exact continuous_zero

private lemma continuous_pearsonIVDensity_skew (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ pearsonIVDensity a p.1 p.2) := by
  by_cases ha : 1 / 2 < a
  · have hfn : (fun p : ℝ × ℝ ↦ pearsonIVDensity a p.1 p.2) = fun p : ℝ × ℝ ↦
        pearsonIVGamma a p.1 * Real.exp (p.1 * Real.arctan p.2) / (1 + p.2 ^ 2) ^ a := by
      ext p
      exact ProbabilityTheory.pearsonIVPDFReal_of_gt ha p.1 p.2
    rw [hfn]
    exact (((continuous_pearsonIVGamma a).comp continuous_fst).mul (Real.continuous_exp.comp
      (continuous_fst.mul (Real.continuous_arctan.comp continuous_snd)))).div
      (Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl (by positivity))
      fun p ↦ by positivity
  · have hfn : (fun p : ℝ × ℝ ↦ pearsonIVDensity a p.1 p.2) = fun _ ↦ 0 := by
      ext p
      exact ProbabilityTheory.pearsonIVPDFReal_of_le (not_lt.mp ha) p.1 p.2
    rw [hfn]
    exact continuous_zero

private lemma measurable_bayesPosteriorPDF (n μ₀ m₀ : ℝ) :
    Measurable (Function.uncurry (fun y μ ↦ ProbabilityTheory.pearsonIVPDF
      (bayesPosteriorDf m₀ n / 2 + 1)
      (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ)) := by
  have hs : Continuous (fun y : ℝ ↦ bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) := by
    simp_rw [bayesPosteriorLoc_def]
    fun_prop
  have hcomp : Continuous (fun p : ℝ × ℝ ↦ pearsonIVDensity (bayesPosteriorDf m₀ n / 2 + 1)
      (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ p.1 n) p.2) :=
    (continuous_pearsonIVDensity_skew (bayesPosteriorDf m₀ n / 2 + 1)).comp
      ((hs.comp continuous_fst).prodMk continuous_snd)
  simpa only [Function.uncurry_def, ProbabilityTheory.pearsonIVPDF_apply] using
    hcomp.measurable.ennreal_ofReal

private lemma measurable_pearsonIVNefChsPDFReal (n μ₀ m₀ : ℝ) :
    Measurable (pearsonIVNefChsPDFReal n μ₀ m₀) := by
  by_cases hcond : 0 < n ∧ 0 < m₀ + 1
  · have hfn : pearsonIVNefChsPDFReal n μ₀ m₀ = fun y ↦
        PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          (bayesPriorConst μ₀ m₀ /
            bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n)) := by
      ext y
      rw [pearsonIVNefChsPDFReal_def, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    rw [hfn]
    have hcont_den : Continuous (fun y : ℝ ↦
        bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n)) := by
      by_cases hmn : 0 < bayesPosteriorDf m₀ n + 1
      · have heq : (fun y : ℝ ↦
            bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n)) =
            fun y : ℝ ↦ pearsonIVGamma (bayesPosteriorDf m₀ n / 2 + 1)
              (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) := funext fun y ↦
          bayesPriorConst_eq_pearsonIVGamma (by linarith) _
        have hs : Continuous (fun y : ℝ ↦ bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) := by
          simp_rw [bayesPosteriorLoc_def]
          fun_prop
        rw [heq]
        exact (continuous_pearsonIVGamma _).comp hs
      · rw [show (fun y : ℝ ↦
            bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n)) = fun _ ↦ 0 from
          funext fun y ↦ by rw [bayesPriorConst_def, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]]
        exact continuous_zero
    exact (PaperLib.ProbabilityTheory.measurable_nefChsBasePDFReal n).mul
      (measurable_const.div hcont_den.measurable)
  · rw [show pearsonIVNefChsPDFReal n μ₀ m₀ = fun _ ↦ 0 from funext fun y ↦ by
      rw [pearsonIVNefChsPDFReal_def, ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]]
    exact measurable_zero

private lemma pearsonIVNefChsPDFReal_nonneg (n μ₀ m₀ y : ℝ) :
    0 ≤ pearsonIVNefChsPDFReal n μ₀ m₀ y := by
  rw [pearsonIVNefChsPDFReal_def]
  split_ifs with h
  · have hnum : 0 ≤ bayesPriorConst μ₀ m₀ := by
      rw [bayesPriorConst_eq_pearsonIVGamma (by linarith : -1 < m₀) μ₀]
      exact ProbabilityTheory.pearsonIVConst_nonneg _ _
    have hden : 0 ≤ bayesPriorConst (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n) := by
      rw [bayesPriorConst_def]
      split_ifs with h1
      · have hΓ : 0 < Real.Gamma (bayesPosteriorDf m₀ n + 1) := Real.Gamma_pos_of_pos h1
        positivity
      · exact le_rfl
    exact mul_nonneg (PaperLib.ProbabilityTheory.nefChsBasePDFReal_nonneg n y)
      (div_nonneg hnum hden)
  · exact le_rfl

/-- Conjugate Pearson IV posterior kernel `y ↦ Pearson IV(μ₁(y), m₀ + n)` (`main.tex:1240-1244`).
-/
def bayesPosteriorKernel (n μ₀ m₀ : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (fun y μ ↦
    ProbabilityTheory.pearsonIVPDF (bayesPosteriorDf m₀ n / 2 + 1)
      (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ)

/-- Definitional unfolding of `bayesPosteriorKernel`. -/
theorem bayesPosteriorKernel_def (n μ₀ m₀ : ℝ) :
    bayesPosteriorKernel n μ₀ m₀ =
      Kernel.withDensity (Kernel.const ℝ volume) (fun y μ ↦
        ProbabilityTheory.pearsonIVPDF (bayesPosteriorDf m₀ n / 2 + 1)
          (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ) := by
  rw [bayesPosteriorKernel]

/-- Pointwise evaluation of `bayesPosteriorKernel` at observation `y` (`main.tex:1242`). -/
@[simp]
theorem bayesPosteriorKernel_apply (n μ₀ m₀ y : ℝ) :
    bayesPosteriorKernel n μ₀ m₀ y =
      bayesPriorMeasure (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n) := by
  rw [bayesPosteriorKernel_def, Kernel.withDensity_apply _ (measurable_bayesPosteriorPDF n μ₀ m₀),
    Kernel.const_apply, bayesPriorMeasure_def, pearsonIVLaw_eq_withDensity]

/-- `bayesPosteriorKernel n μ₀ m₀` is a Markov kernel whenever `m₀ + n > -1`. -/
theorem isMarkovKernel_bayesPosteriorKernel {n μ₀ m₀ : ℝ} (hmn : -1 < m₀ + n) :
    IsMarkovKernel (bayesPosteriorKernel n μ₀ m₀) where
  isProbabilityMeasure y := by
    rw [bayesPosteriorKernel_apply]
    exact isProbabilityMeasure_bayesPriorMeasure (by rwa [bayesPosteriorDf_def]) _

private lemma bayesModel_instances {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : -1 < m₀ + n) (μ₀ : ℝ) :
    IsProbabilityMeasure (bayesPriorMeasure μ₀ m₀) ∧ IsMarkovKernel (nefChsKernel n) ∧
      IsMarkovKernel (bayesPosteriorKernel n μ₀ m₀) ∧ SFinite (pearsonIVNefChsMeasure n μ₀ m₀) :=
  ⟨isProbabilityMeasure_bayesPriorMeasure hm₀ μ₀,
    PaperLib.ProbabilityTheory.isMarkovKernel_nefChsKernel hn,
    isMarkovKernel_bayesPosteriorKernel hmn, by rw [pearsonIVNefChsMeasure_def]; infer_instance⟩

private lemma pearsonIV_mul_nefChsPDFReal_eq {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ μ y : ℝ) :
    pearsonIVDensity (m₀ / 2 + 1) (m₀ * μ₀) μ * PaperLib.ProbabilityTheory.nefChsPDFReal μ n y =
      pearsonIVNefChsPDFReal n μ₀ m₀ y *
        pearsonIVDensity (bayesPosteriorDf m₀ n / 2 + 1)
          (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ := by
  set m₁ : ℝ := bayesPosteriorDf m₀ n
  set μ₁ : ℝ := bayesPosteriorLoc μ₀ m₀ y n
  have hm₁ : -1 < m₁ := by dsimp [m₁]; rw [bayesPosteriorDf_def]; linarith
  have hm₁_a : 1 / 2 < m₁ / 2 + 1 := by linarith
  have hK₀ := (bayesPriorConst_eq_pearsonIVGamma hm₀ μ₀).symm
  have hK₁ := (bayesPriorConst_eq_pearsonIVGamma hm₁ μ₁).symm
  have hK₁_pos : 0 < bayesPriorConst μ₁ m₁ := by
    rw [← hK₁]
    exact ProbabilityTheory.pearsonIVConst_pos hm₁_a (m₁ * μ₁)
  have hm₁μ₁ : m₁ * μ₁ = m₀ * μ₀ + y := by
    dsimp [m₁, μ₁]
    rw [bayesPosteriorDf_def, bayesPosteriorLoc_def]
    field_simp [hmn.ne']
  have hpos1 : 0 < 1 + μ ^ 2 := by positivity
  have hrpow0 : (1 + μ ^ 2) ^ (m₀ / 2 + 1) = Real.exp ((m₀ / 2 + 1) * Real.log (1 + μ ^ 2)) := by
    rw [Real.rpow_def_of_pos hpos1, mul_comm]
  have hrpow1 : (1 + μ ^ 2) ^ (m₁ / 2 + 1) = Real.exp ((m₁ / 2 + 1) * Real.log (1 + μ ^ 2)) := by
    rw [Real.rpow_def_of_pos hpos1, mul_comm]
  have hexp_lhs :
      (Real.exp (m₀ * μ₀ * Real.arctan μ) / (1 + μ ^ 2) ^ (m₀ / 2 + 1)) *
          Real.exp (y * Real.arctan μ - n / 2 * Real.log (μ ^ 2 + 1)) =
        Real.exp ((m₀ * μ₀ + y) * Real.arctan μ - (m₁ / 2 + 1) * Real.log (1 + μ ^ 2)) := by
    rw [hrpow0, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    rw [show Real.log (μ ^ 2 + 1) = Real.log (1 + μ ^ 2) by ring_nf]
    dsimp [m₁]
    rw [bayesPosteriorDf_def]
    ring
  rw [pearsonIVDensity_of_gt (by linarith), PaperLib.ProbabilityTheory.nefChsPDFReal_of_pos hn,
    pearsonIVNefChsPDFReal_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hn, by linarith⟩).elim,
    pearsonIVDensity_of_gt hm₁_a, hK₀, hK₁]
  calc
    bayesPriorConst μ₀ m₀ * Real.exp (m₀ * μ₀ * Real.arctan μ) / (1 + μ ^ 2) ^ (m₀ / 2 + 1) *
        (PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          Real.exp (y * Real.arctan μ - n / 2 * Real.log (μ ^ 2 + 1)))
      = bayesPriorConst μ₀ m₀ * PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          ((Real.exp (m₀ * μ₀ * Real.arctan μ) / (1 + μ ^ 2) ^ (m₀ / 2 + 1)) *
            Real.exp (y * Real.arctan μ - n / 2 * Real.log (μ ^ 2 + 1))) := by ring
    _ = bayesPriorConst μ₀ m₀ * PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          Real.exp ((m₀ * μ₀ + y) * Real.arctan μ - (m₁ / 2 + 1) * Real.log (1 + μ ^ 2)) := by
        rw [hexp_lhs]
    _ = PaperLib.ProbabilityTheory.nefChsBasePDFReal n y *
          (bayesPriorConst μ₀ m₀ / bayesPriorConst μ₁ m₁) *
          (bayesPriorConst μ₁ m₁ * Real.exp (m₁ * μ₁ * Real.arctan μ) /
            (1 + μ ^ 2) ^ (m₁ / 2 + 1)) := by
        rw [hrpow1, mul_div_assoc, div_eq_mul_inv (Real.exp (m₁ * μ₁ * Real.arctan μ)),
          ← Real.exp_neg, ← Real.exp_add, hm₁μ₁, ← sub_eq_add_neg]
        field_simp [hK₁_pos.ne']

/-- Joint composition-product reversal for the `Pearson IV` prior and `NEF-CHS` likelihood
(`main.tex:1240-1248`). -/
theorem bayes_compProd_eq_map_swap {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n).map Prod.swap =
      pearsonIVNefChsMeasure n μ₀ m₀ ⊗ₘ bayesPosteriorKernel n μ₀ m₀ := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  ext S hS
  let f : ℝ × ℝ → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_one.indicator hS
  have hlhs : ((bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n).map Prod.swap) S =
      ∫⁻ μ, ∫⁻ y, ProbabilityTheory.pearsonIVPDF (m₀ / 2 + 1) (m₀ * μ₀) μ *
        (PaperLib.ProbabilityTheory.nefChsPDF μ n y * f (y, μ)) ∂volume ∂volume := by
    rw [← lintegral_indicator_one hS, lintegral_map hf measurable_swap]
    change ∫⁻ p, (f ∘ Prod.swap) p ∂(bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n) = _
    rw [Measure.lintegral_compProd (hf.comp measurable_swap)]
    have hinner : ∀ μ, ∫⁻ y, f (y, μ) ∂nefChsKernel n μ =
        ∫⁻ y, PaperLib.ProbabilityTheory.nefChsPDF μ n y * f (y, μ) ∂volume := fun μ ↦ by
      rw [nefChsKernel_eq, PaperLib.ProbabilityTheory.nefChsMeasure_def]
      have hg : Measurable (fun y ↦ f (y, μ)) := hf.comp (measurable_id.prodMk measurable_const)
      simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul volume
        (PaperLib.ProbabilityTheory.measurable_nefChsPDF μ n) hg
    simp_rw [Function.comp_apply, Prod.swap_prod_mk, hinner, bayesPriorMeasure_def]
    have hg_lhs : Measurable (fun μ : ℝ ↦
        ∫⁻ y, PaperLib.ProbabilityTheory.nefChsPDF μ n y * f (y, μ) ∂volume) :=
      ((PaperLib.ProbabilityTheory.measurable_nefChsPDF_uncurry n).mul
        (hf.comp measurable_swap)).lintegral_prod_right'
    rw [lintegral_mul_pearsonIVLaw _ _ hg_lhs]
    refine lintegral_congr fun μ ↦ (lintegral_const_mul _
      ((PaperLib.ProbabilityTheory.measurable_nefChsPDF μ n).mul
        (hf.comp (measurable_id.prodMk measurable_const)))).symm
  have hswap_int :
      (∫⁻ μ, ∫⁻ y, ProbabilityTheory.pearsonIVPDF (m₀ / 2 + 1) (m₀ * μ₀) μ *
          (PaperLib.ProbabilityTheory.nefChsPDF μ n y * f (y, μ)) ∂volume ∂volume) =
        ∫⁻ y, ∫⁻ μ, ProbabilityTheory.pearsonIVPDF (m₀ / 2 + 1) (m₀ * μ₀) μ *
          (PaperLib.ProbabilityTheory.nefChsPDF μ n y * f (y, μ)) ∂volume ∂volume := by
    refine lintegral_lintegral_swap ?_
    have hm1 : Measurable (fun p : ℝ × ℝ ↦
        ProbabilityTheory.pearsonIVPDF (m₀ / 2 + 1) (m₀ * μ₀) p.1) := by
      simp_rw [ProbabilityTheory.pearsonIVPDF_apply]
      exact ((ProbabilityTheory.measurable_pearsonIVPDFReal _ _).ennreal_ofReal).comp
        measurable_fst
    exact (hm1.mul ((PaperLib.ProbabilityTheory.measurable_nefChsPDF_uncurry n).mul
      (hf.comp measurable_swap))).aemeasurable
  have hrhs : (pearsonIVNefChsMeasure n μ₀ m₀ ⊗ₘ bayesPosteriorKernel n μ₀ m₀) S =
      ∫⁻ y, ∫⁻ μ, ENNReal.ofReal (pearsonIVNefChsPDFReal n μ₀ m₀ y) *
        (ProbabilityTheory.pearsonIVPDF (bayesPosteriorDf m₀ n / 2 + 1)
          (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ * f (y, μ)) ∂volume ∂volume := by
    rw [← lintegral_indicator_one hS, Measure.lintegral_compProd hf]
    have hinner : ∀ y, ∫⁻ μ, f (y, μ) ∂bayesPosteriorKernel n μ₀ m₀ y =
        ∫⁻ μ, ProbabilityTheory.pearsonIVPDF (bayesPosteriorDf m₀ n / 2 + 1)
          (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ * f (y, μ) ∂volume := fun y ↦ by
      rw [bayesPosteriorKernel_apply, bayesPriorMeasure_def]
      exact lintegral_mul_pearsonIVLaw _ _ (hf.comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    rw [pearsonIVNefChsMeasure_def, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun y ↦ ?_
      have hm_in : Measurable (fun μ ↦
          ProbabilityTheory.pearsonIVPDF (bayesPosteriorDf m₀ n / 2 + 1)
            (bayesPosteriorDf m₀ n * bayesPosteriorLoc μ₀ m₀ y n) μ * f (y, μ)) := by
        simp_rw [ProbabilityTheory.pearsonIVPDF_apply]
        exact ((ProbabilityTheory.measurable_pearsonIVPDFReal _ _).ennreal_ofReal).mul
          (hf.comp (measurable_const.prodMk measurable_id))
      exact (lintegral_const_mul _ hm_in).symm
    · exact (measurable_pearsonIVNefChsPDFReal n μ₀ m₀).ennreal_ofReal
    · exact ((measurable_bayesPosteriorPDF n μ₀ m₀).mul hf).lintegral_prod_right'
  rw [hlhs, hswap_int, hrhs]
  refine lintegral_congr fun y ↦ lintegral_congr fun μ ↦ ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  simp only [ProbabilityTheory.pearsonIVPDF_apply, PaperLib.ProbabilityTheory.nefChsPDF_apply]
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (pearsonIVNefChsPDFReal_nonneg n μ₀ m₀ y)]
  exact congrArg ENNReal.ofReal (pearsonIV_mul_nefChsPDFReal_eq hn hm₀ hmn μ₀ μ y)

/-- Identification of the prior predictive law `priorPredictive (bayesPriorMeasure μ₀ m₀)
(nefChsKernel n)` with `pearsonIVNefChsMeasure n μ₀ m₀` (`main.tex:1248, 1257`). -/
theorem priorPredictive_bayesPrior_eq {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    priorPredictive (bayesPriorMeasure μ₀ m₀) (nefChsKernel n) =
      pearsonIVNefChsMeasure n μ₀ m₀ := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  have hfst := congrArg Measure.fst (bayes_compProd_eq_map_swap hn hm₀ hmn μ₀)
  rw [Measure.fst_compProd] at hfst
  rw [← hfst, priorPredictive_def, ← Measure.snd_compProd]
  ext s hs
  rw [Measure.snd_apply hs, Measure.fst_apply hs,
    Measure.map_apply measurable_swap (measurable_fst hs)]
  rfl

/-- `bayesPosteriorKernel n μ₀ m₀` satisfies `IsBayesPosterior` for prior `bayesPriorMeasure μ₀ m₀`
and likelihood `nefChsKernel n` (`main.tex:1240-1244`). -/
theorem isBayesPosterior_bayesPosteriorKernel {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    IsBayesPosterior (bayesPriorMeasure μ₀ m₀) (nefChsKernel n)
      (bayesPosteriorKernel n μ₀ m₀) := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  refine isBayesPosterior_of_compProd_eq ?_
  rw [priorPredictive_bayesPrior_eq hn hm₀ hmn μ₀]
  exact (bayes_compProd_eq_map_swap hn hm₀ hmn μ₀).symm

/-- `pearsonIVNefChsMeasure n μ₀ m₀` is a probability measure whenever `n > 0`, `m₀ > -1`, and
`m₀ + n > 0` (`main.tex:1248, 1257`). -/
theorem isProbabilityMeasure_pearsonIVNefChsMeasure {n : ℝ} (hn : 0 < n) {m₀ : ℝ}
    (hm₀ : -1 < m₀) (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    IsProbabilityMeasure (pearsonIVNefChsMeasure n μ₀ m₀) := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  rw [← priorPredictive_bayesPrior_eq hn hm₀ hmn μ₀]
  infer_instance

/-- The prior predictive density `pearsonIVNefChsPDFReal n μ₀ m₀` integrates to `1` over `ℝ`
(`main.tex:1248`). -/
theorem integral_pearsonIVNefChsPDFReal_eq_one {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    ∫ y, pearsonIVNefChsPDFReal n μ₀ m₀ y = 1 := by
  have := isProbabilityMeasure_pearsonIVNefChsMeasure hn hm₀ hmn μ₀
  have hlint : ∫⁻ y, ENNReal.ofReal (pearsonIVNefChsPDFReal n μ₀ m₀ y) = 1 := by
    have hu := measure_univ (μ := pearsonIVNefChsMeasure n μ₀ m₀)
    rwa [pearsonIVNefChsMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  have hint : Integrable (pearsonIVNefChsPDFReal n μ₀ m₀) volume := by
    refine ⟨(measurable_pearsonIVNefChsPDFReal n μ₀ m₀).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_of_nonneg (pearsonIVNefChsPDFReal_nonneg n μ₀ m₀ _)]
    rw [hlint]
    exact ENNReal.one_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (pearsonIVNefChsPDFReal_nonneg n μ₀ m₀))
    hint.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Posterior mean `𝔼[μ | Y = y] = μ₁` (`main.tex:1244`). -/
theorem bayesPosterior_mean {n : ℝ} (_hn : 0 < n) {m₀ : ℝ} (_hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ y : ℝ) :
    ∫ μ, μ ∂bayesPosteriorKernel n μ₀ m₀ y = bayesPosteriorLoc μ₀ m₀ y n := by
  rw [bayesPosteriorKernel_apply]
  exact bayesPrior_mean (by rwa [bayesPosteriorDf_def]) (bayesPosteriorLoc μ₀ m₀ y n)

/-- Posterior variance `Var(μ | Y = y) = (μ₁ ^ 2 + 1) / (m₁ - 1)` (`main.tex:1244`). -/
theorem bayesPosterior_variance {n : ℝ} (_hn : 0 < n) {m₀ : ℝ} (_hm₀ : -1 < m₀)
    (hmn : 1 < m₀ + n) (μ₀ y : ℝ) :
    Var[id; bayesPosteriorKernel n μ₀ m₀ y] =
      (bayesPosteriorLoc μ₀ m₀ y n ^ 2 + 1) / (bayesPosteriorDf m₀ n - 1) := by
  rw [bayesPosteriorKernel_apply]
  exact bayesPrior_variance (by rwa [bayesPosteriorDf_def]) (bayesPosteriorLoc μ₀ m₀ y n)

/-! ### 4. Prior Predictive Moments and Hierarchical Posterior Predictive -/

private lemma integrable_id_pearsonIVLaw {a : ℝ} (ha : 1 < a) (s : ℝ) :
    Integrable id (pearsonIVLaw a s) := by
  have ha12 : 1 / 2 < a := by linarith
  have h1 : Integrable id (pearsonIVLaw a 1) := by
    by_contra hnot
    have h0 : ∫ x, x ∂pearsonIVLaw a 1 = 0 := integral_undef hnot
    rw [pearsonIV_mean ha 1] at h0
    linarith [show (0 : ℝ) < 1 / (2 * (a - 1)) by positivity]
  have hm_eq : ∀ s' : ℝ, Integrable id (pearsonIVLaw a s') ↔
      Integrable (fun x ↦ pearsonIVDensity a s' x * x) volume := fun s' ↦ by
    rw [pearsonIVLaw_eq_withDensity, pearsonIVPDF_eq_ofReal]
    have h := integrable_withDensity_iff_integrable_smul₀' (μ := volume)
      (f := fun x ↦ ENNReal.ofReal (ProbabilityTheory.pearsonIVPDFReal a s' x))
      (ProbabilityTheory.measurable_pearsonIVPDFReal a s').ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (g := id)
    simp_rw [ENNReal.toReal_ofReal (ProbabilityTheory.pearsonIVPDFReal_nonneg a s' _),
      smul_eq_mul, id_eq] at h
    exact h
  rw [hm_eq s]
  set C : ℝ := (pearsonIVGamma a s / pearsonIVGamma a 1) * Real.exp (|s - 1| * (Real.pi / 2))
  refine (((hm_eq 1).mp h1).norm.const_mul C).mono'
    ((ProbabilityTheory.measurable_pearsonIVPDFReal a s).mul measurable_id).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hdens_le : pearsonIVDensity a s x ≤ C * pearsonIVDensity a 1 x := by
    rw [pearsonIVDensity_of_gt ha12 s x, pearsonIVDensity_of_gt ha12 1 x]
    have hK1 : pearsonIVGamma a 1 ≠ 0 := (ProbabilityTheory.pearsonIVConst_pos ha12 1).ne'
    have hexp : Real.exp ((s - 1) * Real.arctan x) ≤ Real.exp (|s - 1| * (Real.pi / 2)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩)
          (abs_nonneg _)))
    calc
      pearsonIVGamma a s * Real.exp (s * Real.arctan x) / (1 + x ^ 2) ^ a
          = (pearsonIVGamma a s / pearsonIVGamma a 1) * Real.exp ((s - 1) * Real.arctan x) *
              (pearsonIVGamma a 1 * Real.exp (1 * Real.arctan x) / (1 + x ^ 2) ^ a) := by
            rw [sub_mul, Real.exp_sub]
            field_simp [hK1, (Real.exp_pos _).ne']
      _ ≤ C * (pearsonIVGamma a 1 * Real.exp (1 * Real.arctan x) / (1 + x ^ 2) ^ a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (div_nonneg
              (ProbabilityTheory.pearsonIVConst_nonneg a s)
              (ProbabilityTheory.pearsonIVConst_nonneg a 1)))
              (mul_nonneg (mul_nonneg (ProbabilityTheory.pearsonIVConst_nonneg a 1)
                (Real.exp_pos _).le) (inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity) _).le))
  rw [norm_mul, norm_mul,
    Real.norm_of_nonneg (ProbabilityTheory.pearsonIVPDFReal_nonneg a s x),
    Real.norm_of_nonneg (ProbabilityTheory.pearsonIVPDFReal_nonneg a 1 x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdens_le (norm_nonneg x)

private lemma memLp_id_pearsonIVLaw {a : ℝ} (ha : 3 / 2 < a) (s : ℝ) :
    MemLp id 2 (pearsonIVLaw a s) := by
  have : IsProbabilityMeasure (pearsonIVLaw a s) :=
    isProbabilityMeasure_pearsonIVLaw (by linarith) s
  refine memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable ?_
  rw [pearsonIV_variance ha s]
  have ha1 : 0 < a - 1 := by linarith
  have ha3 : 0 < 2 * a - 3 := by linarith
  exact (div_pos (by positivity) (by positivity)).ne'

private lemma nefChsKernel_integral_sq {n : ℝ} (hn : 0 < n) (μ : ℝ) :
    ∫ y, y ^ 2 ∂nefChsKernel n μ = (n + n ^ 2) * μ ^ 2 + n := by
  rw [nefChsKernel_eq]
  have := PaperLib.ProbabilityTheory.isProbabilityMeasure_nefChsMeasure hn μ
  have hv := PaperLib.ProbabilityTheory.variance_id_nefChsMeasure hn μ
  rw [variance_eq_sub (PaperLib.ProbabilityTheory.memLp_id_nefChsMeasure hn μ)] at hv
  change (∫ y, y ^ 2 ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n) -
    (∫ y, y ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n) ^ 2 = n * (μ ^ 2 + 1) at hv
  rw [PaperLib.ProbabilityTheory.integral_id_nefChsMeasure hn μ] at hv
  linarith

private lemma pearsonIVNefChsMeasure_eq_map_snd {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀)
    (hmn : 0 < m₀ + n) (μ₀ : ℝ) :
    pearsonIVNefChsMeasure n μ₀ m₀ = (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n).map Prod.snd := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  rw [← priorPredictive_bayesPrior_eq hn hm₀ hmn μ₀, priorPredictive_def, ← Measure.snd_compProd,
    Measure.snd]

/-- The identity function is integrable with respect to `pearsonIVNefChsMeasure n μ₀ m₀` for
`n > 0`, `m₀ > 0` (`main.tex:1252`). -/
theorem integrable_id_pearsonIVNefChsMeasure {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (μ₀ : ℝ) :
    Integrable id (pearsonIVNefChsMeasure n μ₀ m₀) := by
  have hm₀' : -1 < m₀ := by linarith
  have hmn : 0 < m₀ + n := by linarith
  rcases bayesModel_instances hn hm₀' (by linarith) μ₀ with ⟨_, _, _, _⟩
  rw [← priorPredictive_bayesPrior_eq hn hm₀' hmn μ₀, priorPredictive_eq_comp]
  refine (Measure.integrable_compProd_snd_iff measurable_id.aestronglyMeasurable).mp ?_
  change Integrable (fun z : ℝ × ℝ ↦ z.2) (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n)
  rw [Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun μ ↦ ?_, ?_⟩
  · rw [nefChsKernel_eq]
    exact PaperLib.ProbabilityTheory.integrable_id_nefChsMeasure hn μ
  · have hbound : ∀ μ : ℝ, ∫ y, ‖y‖ ∂nefChsKernel n μ ≤
        Real.sqrt (n ^ 2 + n) * |μ| + Real.sqrt n := fun μ ↦ by
      have hsq : (∫ y, |y| ∂nefChsKernel n μ) ^ 2 ≤ ∫ y, y ^ 2 ∂nefChsKernel n μ := by
        rw [nefChsKernel_eq]
        have := PaperLib.ProbabilityTheory.isProbabilityMeasure_nefChsMeasure hn μ
        have hv := variance_nonneg |id| (PaperLib.ProbabilityTheory.nefChsMeasure μ n)
        rw [variance_eq_sub (PaperLib.ProbabilityTheory.memLp_id_nefChsMeasure hn μ).abs] at hv
        have hsq_id : ∫ y, (|y| ^ 2) ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n =
            ∫ y, y ^ 2 ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n :=
          integral_congr_ae (ae_of_all _ fun y ↦ sq_abs y)
        change 0 ≤ (∫ y, |y| ^ 2 ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n) -
          (∫ y, |y| ∂PaperLib.ProbabilityTheory.nefChsMeasure μ n) ^ 2 at hv
        linarith
      have hle_sq : (∫ y, |y| ∂nefChsKernel n μ) ^ 2 ≤
          (Real.sqrt (n ^ 2 + n) * |μ| + Real.sqrt n) ^ 2 := by
        have hcr : 0 ≤ 2 * (Real.sqrt (n ^ 2 + n) * |μ| * Real.sqrt n) := by positivity
        calc (∫ y, |y| ∂nefChsKernel n μ) ^ 2 ≤ (n + n ^ 2) * μ ^ 2 + n :=
              hsq.trans_eq (nefChsKernel_integral_sq hn μ)
          _ ≤ (n + n ^ 2) * μ ^ 2 + n + 2 * (Real.sqrt (n ^ 2 + n) * |μ| * Real.sqrt n) := by
              linarith
          _ = (Real.sqrt (n ^ 2 + n) * |μ| + Real.sqrt n) ^ 2 := by
              rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs, Real.sq_sqrt hn.le]; ring
      simpa only [Real.norm_eq_abs] using (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _)
        (by positivity : 0 ≤ Real.sqrt (n ^ 2 + n) * |μ| + Real.sqrt n)).mp hle_sq
    have hs : MeasureTheory.StronglyMeasurable (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦ ‖y‖) :=
      (measurable_norm.comp measurable_snd).stronglyMeasurable
    have hprior_int : Integrable (fun μ : ℝ ↦ Real.sqrt (n ^ 2 + n) * |μ| + Real.sqrt n)
        (bayesPriorMeasure μ₀ m₀) := by
      rw [bayesPriorMeasure_def]
      exact ((integrable_id_pearsonIVLaw (by linarith) (m₀ * μ₀)).norm.const_mul
        (Real.sqrt (n ^ 2 + n))).add (integrable_const _)
    refine hprior_int.mono' hs.integral_kernel_prod_right.measurable.aestronglyMeasurable
      (ae_of_all _ fun μ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hbound μ

/-- Mean `n * μ₀` of `pearsonIVNefChsMeasure n μ₀ m₀` for `n > 0`, `m₀ > 0`
(`main.tex:1252`). -/
theorem pearsonIVNefChs_mean {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : 0 < m₀) (μ₀ : ℝ) :
    ∫ y, y ∂pearsonIVNefChsMeasure n μ₀ m₀ = n * μ₀ := by
  have hm₀' : -1 < m₀ := by linarith
  have hmn : 0 < m₀ + n := by linarith
  rcases bayesModel_instances hn hm₀' (by linarith) μ₀ with ⟨_, _, _, _⟩
  have hint_nu := integrable_id_pearsonIVNefChsMeasure hn hm₀ μ₀
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ z.2) (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n)
    := by
    rw [← priorPredictive_bayesPrior_eq hn hm₀' hmn μ₀, priorPredictive_eq_comp] at hint_nu
    change Integrable (fun z : ℝ × ℝ ↦ id z.2) (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n)
    exact (Measure.integrable_compProd_snd_iff measurable_id.aestronglyMeasurable).mpr hint_nu
  rw [pearsonIVNefChsMeasure_eq_map_snd hn hm₀' hmn μ₀]
  change ∫ y, id y ∂(bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n).map Prod.snd = _
  rw [integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable]
  change ∫ z : ℝ × ℝ, z.2 ∂(bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n) = _
  rw [Measure.integral_compProd hint_prod]
  simp_rw [nefChs_mean hn]
  rw [integral_const_mul, bayesPrior_mean hm₀ μ₀]

/-- Variance `n * (μ₀ ^ 2 + 1) * (m₀ + n) / (m₀ - 1)` of `pearsonIVNefChsMeasure n μ₀ m₀`
for `n > 0`, `m₀ > 1` (`main.tex:1253`). -/
theorem pearsonIVNefChs_variance {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : 1 < m₀) (μ₀ : ℝ) :
    Var[id; pearsonIVNefChsMeasure n μ₀ m₀] =
      n * (μ₀ ^ 2 + 1) * (m₀ + n) / (m₀ - 1) := by
  have hm₀' : -1 < m₀ := by linarith
  have hm₀0 : 0 < m₀ := by linarith
  have hmn : 0 < m₀ + n := by linarith
  rcases bayesModel_instances hn hm₀' (by linarith) μ₀ with ⟨_, _, _, _⟩
  have := isProbabilityMeasure_pearsonIVNefChsMeasure hn hm₀' hmn μ₀
  have hπ_mem : MemLp id 2 (bayesPriorMeasure μ₀ m₀) := by
    rw [bayesPriorMeasure_def]; exact memLp_id_pearsonIVLaw (by linarith) (m₀ * μ₀)
  have hprod_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2)
      (bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n) := by
    rw [Measure.integrable_compProd_iff (measurable_snd.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun μ ↦ ?_, ?_⟩
    · rw [nefChsKernel_eq]
      exact (PaperLib.ProbabilityTheory.memLp_id_nefChsMeasure hn μ).integrable_sq
    · simp_rw [Real.norm_of_nonneg (sq_nonneg _), nefChsKernel_integral_sq hn]
      exact (hπ_mem.integrable_sq.const_mul (n + n ^ 2)).add (integrable_const n)
  have hν_mem : MemLp id 2 (pearsonIVNefChsMeasure n μ₀ m₀) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable,
      ← priorPredictive_bayesPrior_eq hn hm₀' hmn μ₀, priorPredictive_eq_comp]
    exact (Measure.integrable_compProd_snd_iff
      ((measurable_id.pow_const 2).aestronglyMeasurable)).mp hprod_sq
  have hmom2_nu : ∫ y, y ^ 2 ∂pearsonIVNefChsMeasure n μ₀ m₀ =
      (n + n ^ 2) * ((μ₀ ^ 2 + 1) / (m₀ - 1) + μ₀ ^ 2) + n := by
    rw [pearsonIVNefChsMeasure_eq_map_snd hn hm₀' hmn μ₀,
      integral_map measurable_snd.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
    change ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n) = _
    rw [Measure.integral_compProd hprod_sq]
    simp_rw [nefChsKernel_integral_sq hn]
    have hsq : Integrable (fun μ : ℝ ↦ μ ^ 2) (bayesPriorMeasure μ₀ m₀) := hπ_mem.integrable_sq
    rw [integral_add (hsq.const_mul (n + n ^ 2)) (integrable_const n), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hv := bayesPrior_variance hm₀ μ₀
    rw [variance_eq_sub hπ_mem] at hv
    change (∫ μ, μ ^ 2 ∂bayesPriorMeasure μ₀ m₀) -
      (∫ μ, μ ∂bayesPriorMeasure μ₀ m₀) ^ 2 = (μ₀ ^ 2 + 1) / (m₀ - 1) at hv
    rw [bayesPrior_mean hm₀0 μ₀] at hv
    rw [show ∫ μ, μ ^ 2 ∂bayesPriorMeasure μ₀ m₀ = (μ₀ ^ 2 + 1) / (m₀ - 1) + μ₀ ^ 2 by linarith]
  rw [variance_eq_sub hν_mem]
  change (∫ y, y ^ 2 ∂pearsonIVNefChsMeasure n μ₀ m₀) -
    (∫ y, y ∂pearsonIVNefChsMeasure n μ₀ m₀) ^ 2 = _
  rw [hmom2_nu, pearsonIVNefChs_mean hn hm₀0 μ₀]
  field_simp [show m₀ - 1 ≠ 0 by linarith]; ring

/-- Conditional posterior `μ | Y = y ~ Pearson IV(μ₁, m₁)` and posterior predictive
`Z | Y = y ~ Pearson IV--NEF-CHS(n, μ₁, m₁)` in the hierarchical model
`μ ~ Pearson IV(μ₀, m₀)`, `Y, Z | μ ~ind NEF-CHS(μ, n)` (`main.tex:1260-1266`). -/
theorem condDistrib_posteriorPredictive_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℝ} (hn : 0 < n) {m₀ : ℝ} (hm₀ : -1 < m₀) (hmn : 0 < m₀ + n)
    (μ₀ : ℝ) {μ Y Z : Ω → ℝ} (hμ : Measurable μ) (hY : Measurable Y) (hZ : Measurable Z)
    (hjoint : P.map (fun ω ↦ (μ ω, (Y ω, Z ω))) =
      bayesPriorMeasure μ₀ m₀ ⊗ₘ (nefChsKernel n ×ₖ nefChsKernel n)) :
    condDistrib μ Y P =ᵐ[P.map Y] bayesPosteriorKernel n μ₀ m₀ ∧
      condDistrib Z Y P =ᵐ[P.map Y]
        fun y ↦ pearsonIVNefChsMeasure n (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n) := by
  rcases bayesModel_instances hn hm₀ (by linarith) μ₀ with ⟨_, _, _, _⟩
  have hμY_map : P.map (fun ω ↦ (μ ω, Y ω)) = bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n := by
    have h1 : P.map (fun ω ↦ (μ ω, Y ω)) =
        (P.map (fun ω ↦ (μ ω, (Y ω, Z ω)))).map (Prod.map id Prod.fst) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) (hμ.prodMk (hY.prodMk hZ))]; rfl
    rw [h1, hjoint, ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  have hY_map : P.map Y = pearsonIVNefChsMeasure n μ₀ m₀ := by
    rw [← Measure.snd_map_prodMk hμ hY, hμY_map, Measure.snd_compProd, ← priorPredictive_def,
      priorPredictive_bayesPrior_eq hn hm₀ hmn μ₀]
  have hcond_mu : condDistrib μ Y P =ᵐ[P.map Y] bayesPosteriorKernel n μ₀ m₀ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hμ.aemeasurable ?_
    have h1 : P.map (fun ω ↦ (Y ω, μ ω)) = (P.map (fun ω ↦ (μ ω, Y ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hμ.prodMk hY)]; rfl
    rw [h1, hμY_map, bayes_compProd_eq_map_swap hn hm₀ hmn μ₀, hY_map]
  refine ⟨hcond_mu, ?_⟩
  let η : Kernel ℝ ℝ := (nefChsKernel n) ∘ₖ (bayesPosteriorKernel n μ₀ m₀)
  have hη_eq : ∀ y : ℝ, η y =
      pearsonIVNefChsMeasure n (bayesPosteriorLoc μ₀ m₀ y n) (bayesPosteriorDf m₀ n) := fun y ↦ by
    rw [Kernel.comp_apply, bayesPosteriorKernel_apply]
    exact priorPredictive_bayesPrior_eq hn (by rw [bayesPosteriorDf_def]; linarith)
      (by rw [bayesPosteriorDf_def]; linarith) _
  have hYZ_map : P.map (fun ω ↦ (Y ω, Z ω)) = P.map Y ⊗ₘ η := by
    rw [show P.map (fun ω ↦ (Y ω, Z ω)) =
        (bayesPriorMeasure μ₀ m₀).bind (nefChsKernel n ×ₖ nefChsKernel n) from by
      rw [← Measure.snd_map_prodMk hμ (hY.prodMk hZ), hjoint, Measure.snd_compProd]]
    ext S hS
    rw [Measure.bind_apply hS (nefChsKernel n ×ₖ nefChsKernel n).aemeasurable,
      Measure.compProd_apply hS]
    let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ nefChsKernel n p.2 (Prod.mk p.1 ⁻¹' S)
    have hg : Measurable g := by
      have hge : g = fun p : ℝ × ℝ ↦
          ∫⁻ z, PaperLib.ProbabilityTheory.nefChsPDF p.2 n z * S.indicator 1 (p.1, z) ∂volume := by
        ext p
        dsimp only [g]
        rw [nefChsKernel_eq, PaperLib.ProbabilityTheory.nefChsMeasure_def,
          withDensity_apply _ (measurable_prodMk_left hS),
          ← lintegral_indicator (measurable_prodMk_left hS)]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : (p.1, z) ∈ S <;> simp [hz]
      rw [hge]
      exact (((PaperLib.ProbabilityTheory.measurable_nefChsPDF_uncurry n).comp
        (measurable_fst.snd.prodMk measurable_snd)).mul ((measurable_one.indicator hS).comp
          (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
    have hinner1 : ∀ y : ℝ, η y (Prod.mk y ⁻¹' S) =
        ∫⁻ μ', g (y, μ') ∂bayesPosteriorKernel n μ₀ m₀ y := fun y ↦ by
      rw [Kernel.comp_apply, Measure.bind_apply (measurable_prodMk_left hS)
        (nefChsKernel n).aemeasurable]
    have hinner2 : ∀ μ' : ℝ, (nefChsKernel n ×ₖ nefChsKernel n) μ' S =
        ∫⁻ y, g (y, μ') ∂nefChsKernel n μ' := fun μ' ↦
      Kernel.prod_apply' (nefChsKernel n) (nefChsKernel n) μ' hS
    simp_rw [hinner1, hinner2]
    symm
    rw [← Measure.lintegral_compProd hg, hY_map, ← bayes_compProd_eq_map_swap hn hm₀ hmn μ₀,
      lintegral_map hg measurable_swap]
    change ∫⁻ q, (g ∘ Prod.swap) q ∂(bayesPriorMeasure μ₀ m₀ ⊗ₘ nefChsKernel n) = _
    rw [Measure.lintegral_compProd (hg.comp measurable_swap)]
    rfl
  exact (condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hZ.aemeasurable hYZ_map).trans
    (Filter.Eventually.of_forall hη_eq)

end Papers.arxiv_2605_01586
