module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.BlackwellComparison
public import PaperLib.Statistics.Sufficiency.Factorization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Bayesian Adversarial Privacy: Core Decision-Theoretic Framework

This module formalizes the three-agent Bayesian Adversarial Privacy (BAP) framework of
`arXiv:2603.04199v2` (`sections/introduction_v6.tex` Section 2.1 and `sections/agents_v5.tex`
Sections 3.1--3.3) on canonical `Mathlib` Markov kernels, `ProbabilityTheory.posterior`,
`ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`,
`ProbabilityTheory.IsBlackwellSufficient`, and `ProbabilityTheory.IsSufficientStatistic`.

## Main declarations

- `Papers.arxiv_2603_04199.dataPosterior`, `Papers.arxiv_2603_04199.paramPosterior`,
  `Papers.arxiv_2603_04199.paramPosterior_ae_eq_comp`: induced posteriors
  $p(\mathrm{d}x\mid\eta,q)$ and
  $\pi(\mathrm{d}\theta\mid\eta,q) = \int \pi(\mathrm{d}\theta\mid x)\,p(\mathrm{d}x\mid\eta,q)$.
- `Papers.arxiv_2603_04199.bobPostRisk`, `Papers.arxiv_2603_04199.evePostRisk`,
  `Papers.arxiv_2603_04199.alicePointLoss`, `Papers.arxiv_2603_04199.aliceIntegratedRisk`,
  `Papers.arxiv_2603_04199.aliceIntegratedRisk_eq_sub`,
  `Papers.arxiv_2603_04199.bobIntegratedRisk_eq_postRisk`,
  `Papers.arxiv_2603_04199.eveIntegratedRisk_eq_postRisk`: posterior risks, pointwise and
  ex-ante mechanism risks, and equivalence with `Mathlib` `avgRisk` and `bayesRisk`.
- `Papers.arxiv_2603_04199.calibrationLambda`,
  `Papers.arxiv_2603_04199.nonlocality_counterexample`: null-vs-full indifference calibration and
  the $\mathcal{X}=\{0,1\}$ non-locality counterexample.
- `Papers.arxiv_2603_04199.sufficiency_weak_dominance`,
  `Papers.arxiv_2603_04199.decisionSufficiency_weak_dominance`,
  `Papers.arxiv_2603_04199.optimalDecisionRelease_weak_dominance`,
  `Papers.arxiv_2603_04199.eveBayesRiskReal_deterministic_comp_ge`,
  `Papers.arxiv_2603_04199.eveBayesRiskReal_full_le_optimalDecisionRelease`,
  `Papers.arxiv_2603_04199.decisionSufficiency_coarsening_dominance`: weak dominance and
  coarsening monotonicity of releasing a sufficient statistic or Bob's optimal decision rule.
- `Papers.arxiv_2603_04199.binaryBayesRiskFun_le_integral_binaryZeroOneLoss`,
  `Papers.arxiv_2603_04199.integral_quadLoss_ge_integral_mean`,
  `Papers.arxiv_2603_04199.SatisfiesApproxDP`: $0$-$1$ and quadratic Bayes optimality and
  differential privacy comparison predicates.

## Source correspondence

- `sections/introduction_v6.tex:47-51`: `SatisfiesApproxDP`,
  `SatisfiesEpsilonDP`.
- `sections/agents_v5.tex:24-62`:
  `dataPosterior`, `paramPosterior`, `paramPosterior_ae_eq_comp`, `bobPostRisk`, `evePostRisk`.
- `sections/agents_v5.tex:79-105, 144-165`: `fullRelease`, `nullRelease`, `alicePointLoss`,
  `alicePointLoss_deterministic`, `nonlocality_counterexample`.
- `sections/agents_v5.tex:107-128, 140-142, 183-199, 204-214, 249-265`:
  `aliceIntegratedRisk_eq_sub`,
  `bobIntegratedRisk_eq_comp`, `bobIntegratedRisk_eq_postRisk`, `eveIntegratedRisk_eq_postRisk`,
  `bobBayesRiskReal`, `eveBayesRiskReal`, `aliceBayesRiskReal`, `calibrationLambda`,
  `aliceRisk_full_eq_null_of_calibrationLambda`, `aliceBayesRiskReal_zero_full_le`,
  `aliceBayesRiskReal_null_le_of_large_lambda`.
- `sections/agents_v5.tex:273-284`: `sufficiency_weak_dominance`,
  `decisionSufficiency_weak_dominance`, `optimalDecisionRelease_weak_dominance`,
  `eveBayesRiskReal_deterministic_comp_ge`, `eveBayesRiskReal_full_le_optimalDecisionRelease`,
  `decisionSufficiency_coarsening_dominance`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Posterior Kernels and Agent Posterior Risks -/

section Posteriors

variable {Θ X H D_B D_E : Type*}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H]

/-- Eve's induced posterior distribution on the data $x$ given the release $\eta$ and mechanism
$q$: $p(\mathrm{d}x \mid \eta, q) = q^\dagger(p \circ_m \pi)(\eta)$. -/
def dataPosterior (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] : Kernel H X :=
  q†(p ∘ₘ π)

lemma dataPosterior_def (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] :
    dataPosterior p q π = q†(p ∘ₘ π) := by rfl

@[simp]
lemma dataPosterior_apply (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] (η : H) :
    dataPosterior p q π η = (q†(p ∘ₘ π)) η := by rfl

instance instIsMarkovKernelDataPosterior (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] : IsMarkovKernel (dataPosterior p q π) := by
  rw [dataPosterior_def]; infer_instance

/-- Bob's induced posterior distribution on the parameter $\theta$ given $(\eta, q)$:
$\pi(\mathrm{d}\theta \mid \eta, q) = (q \circ_k p)^\dagger \pi (\eta)$. -/
def paramPosterior (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] : Kernel H Θ :=
  (q ∘ₖ p)†π

lemma paramPosterior_def (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] :
    paramPosterior p q π = (q ∘ₖ p)†π := by rfl

@[simp]
lemma paramPosterior_apply (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] (η : H) :
    paramPosterior p q π η = ((q ∘ₖ p)†π) η := by rfl

instance instIsMarkovKernelParamPosterior (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] : IsMarkovKernel (paramPosterior p q π) := by
  rw [paramPosterior_def]; infer_instance

/-- Disintegration identity for Bob's posterior (`sections/agents_v5.tex:31-33`):
$\pi(\mathrm{d}\theta \mid \eta, q) = \int_{\mathcal{X}} \pi(\mathrm{d}\theta \mid x)\,
p(\mathrm{d}x \mid \eta, q)$ almost everywhere under $q \circ_m p \circ_m \pi$. -/
theorem paramPosterior_ae_eq_comp (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace X] [Nonempty X] :
    paramPosterior p q π =ᵐ[q ∘ₘ p ∘ₘ π] (p†π) ∘ₖ dataPosterior p q π := by
  rw [paramPosterior_def, dataPosterior_def]
  exact posterior_comp

/-- Bob's posterior expected loss $\rho_B((\eta, q), \delta)
= \int_\Theta L_B(\theta, \delta)\,\pi(\mathrm{d}\theta \mid \eta, q)$. -/
def bobPostRisk (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] (η : H) (d : D_B) : ℝ :=
  ∫ θ, L_B θ d ∂(paramPosterior p q π η)

lemma bobPostRisk_def (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] :
    bobPostRisk L_B p q π = fun η d ↦ ∫ θ, L_B θ d ∂(paramPosterior p q π η) := by rfl

/-- Eve's posterior expected loss $\rho_E((\eta, q), \delta)
= \int_{\mathcal{X}} L_E(x, \delta)\,p(\mathrm{d}x \mid \eta, q)$. -/
def evePostRisk (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] (η : H) (d : D_E) : ℝ :=
  ∫ x, L_E x d ∂(dataPosterior p q π η)

lemma evePostRisk_def (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q]
    [StandardBorelSpace X] [Nonempty X] :
    evePostRisk L_E p q π = fun η d ↦ ∫ x, L_E x d ∂(dataPosterior p q π η) := by rfl

/-- Almost everywhere under $q \circ_m p \circ_m \pi$, Bob's posterior expected loss equals the
average over Eve's data posterior $p(\mathrm{d}x \mid \eta, q)$ of Bob's full-data posterior
expected loss $\int_\Theta L_B(\theta, d)\,\pi(\mathrm{d}\theta \mid x)$. -/
theorem bobPostRisk_ae_eq_integral_dataPosterior (L_B : Θ → D_B → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace X] [Nonempty X]
    (d : D_B) (hInt : Integrable (fun θ ↦ L_B θ d) π) :
    ∀ᵐ η ∂(q ∘ₘ p ∘ₘ π),
      bobPostRisk L_B p q π η d =
        ∫ x, (∫ θ, L_B θ d ∂((p†π) x)) ∂(dataPosterior p q π η) := by
  have h_ae : (p†π) ∘ₖ dataPosterior p q π =ᵐ[q ∘ₘ p ∘ₘ π] paramPosterior p q π :=
    (paramPosterior_ae_eq_comp p q π).symm
  have hassoc : q ∘ₘ p ∘ₘ π = (q ∘ₖ p) ∘ₘ π := Measure.comp_assoc
  have hcomp_self : paramPosterior p q π ∘ₘ (q ∘ₘ p ∘ₘ π) = π := by
    rw [paramPosterior_def, hassoc]
    exact posterior_comp_self
  have hcomp_eq : ((p†π) ∘ₖ dataPosterior p q π) ∘ₘ (q ∘ₘ p ∘ₘ π) = π := by
    calc ((p†π) ∘ₖ dataPosterior p q π) ∘ₘ (q ∘ₘ p ∘ₘ π)
        = paramPosterior p q π ∘ₘ (q ∘ₘ p ∘ₘ π) := Measure.comp_congr h_ae
      _ = π := hcomp_self
  have hInt_comp : Integrable (fun θ ↦ L_B θ d)
      (((p†π) ∘ₖ dataPosterior p q π) ∘ₘ (q ∘ₘ p ∘ₘ π)) := by
    rwa [hcomp_eq]
  have h_ae_int := Measure.ae_integrable_of_integrable_comp hInt_comp
  filter_upwards [paramPosterior_ae_eq_comp p q π, h_ae_int] with η hη hInt_η
  rw [bobPostRisk_def]
  dsimp only
  rw [hη, Kernel.integral_comp hInt_η]

end Posteriors

/-! ### Classical 0–1 and Quadratic Bayes Optimality -/

section LossOptimality

/-- Binary $0$-$1$ loss $\mathbbm{1}\{\delta \neq s\}$ for $s, \delta \in \mathrm{Bool}$. -/
def binaryZeroOneLoss (s d : Bool) : ℝ :=
  if s = d then 0 else 1

lemma binaryZeroOneLoss_def (s d : Bool) :
    binaryZeroOneLoss s d = if s = d then 0 else 1 := by rfl

@[simp]
lemma binaryZeroOneLoss_self (s : Bool) : binaryZeroOneLoss s s = 0 := by
  simp [binaryZeroOneLoss_def]

lemma binaryZeroOneLoss_nonneg (s d : Bool) : 0 ≤ binaryZeroOneLoss s d := by
  rw [binaryZeroOneLoss_def]; split_ifs <;> norm_num

lemma binaryZeroOneLoss_le_one (s d : Bool) : binaryZeroOneLoss s d ≤ 1 := by
  rw [binaryZeroOneLoss_def]; split_ifs <;> norm_num

/-- Minimal $0$-$1$ Bayes risk function $r(p) = \min\{p, 1 - p\}$. -/
def binaryBayesRiskFun (p : ℝ) : ℝ :=
  min p (1 - p)

lemma binaryBayesRiskFun_def (p : ℝ) : binaryBayesRiskFun p = min p (1 - p) := by rfl

lemma binaryBayesRiskFun_symm (p : ℝ) : binaryBayesRiskFun (1 - p) = binaryBayesRiskFun p := by
  simp [binaryBayesRiskFun_def, min_comm]

lemma binaryBayesRiskFun_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryBayesRiskFun p := by
  rw [binaryBayesRiskFun_def]
  exact le_min hp0 (sub_nonneg.mpr hp1)

lemma binaryBayesRiskFun_le_half (p : ℝ) : binaryBayesRiskFun p ≤ 1 / 2 := by
  rw [binaryBayesRiskFun_def]
  rcases le_total p (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Posterior majority rule $\mathbbm{1}\{p > 1/2\}$. -/
def binaryMajorityRule (p : ℝ) : Bool :=
  decide (1 / 2 < p)

lemma binaryMajorityRule_def (p : ℝ) : binaryMajorityRule p = decide (1 / 2 < p) := by rfl

lemma integral_binaryZeroOneLoss_eq (μ : Measure Bool) [IsProbabilityMeasure μ] (d : Bool) :
    ∫ s, binaryZeroOneLoss s d ∂μ =
      if d then 1 - μ.real {true} else μ.real {true} := by
  rw [integral_fintype (Integrable.of_finite)]
  have htot : μ.real {false} + μ.real {true} = 1 := by
    have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
    have hunion : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b; cases b <;> simp
    rw [← measureReal_union hdisj (measurableSet_singleton true), hunion, measureReal_def,
      measure_univ, ENNReal.toReal_one]
  cases d
  · simp [binaryZeroOneLoss_def]
  · simp [binaryZeroOneLoss_def]
    linarith

/-- Under $0$-$1$ loss on $\mathrm{Bool}$, $r(\mu\{1\}) = \min\{\mu\{1\}, 1 - \mu\{1\}\}$
lower-bounds the expected loss of every decision $d \in \mathrm{Bool}$. -/
theorem binaryBayesRiskFun_le_integral_binaryZeroOneLoss
    (μ : Measure Bool) [IsProbabilityMeasure μ] (d : Bool) :
    binaryBayesRiskFun (μ.real {true}) ≤ ∫ s, binaryZeroOneLoss s d ∂μ := by
  rw [binaryBayesRiskFun_def, integral_binaryZeroOneLoss_eq]
  cases d
  · simp
  · simp

/-- The posterior majority rule `binaryMajorityRule (μ.real {true})` attains the minimal $0$-$1$
Bayes risk `binaryBayesRiskFun (μ.real {true})`. -/
theorem integral_binaryZeroOneLoss_majority (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∫ s, binaryZeroOneLoss s (binaryMajorityRule (μ.real {true})) ∂μ =
      binaryBayesRiskFun (μ.real {true}) := by
  rw [integral_binaryZeroOneLoss_eq, binaryBayesRiskFun_def, binaryMajorityRule_def]
  by_cases h : (1 / 2 : ℝ) < μ.real {true}
  · simp only [h, decide_true, ↓reduceIte]
    exact (min_eq_right (by linarith)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : μ.real {true} ≤ 1 / 2 := le_of_not_gt h
    exact (min_eq_left (by linarith)).symm

/-- For a measurable indicator $S : \Omega \to \mathrm{Bool}$ on any probability space, the
expected $0$-$1$ loss $\mathbb{E}[\mathbbm{1}\{d \neq S(\omega)\}]$ is bounded below by
$r(\mu\{S = \mathrm{true}\})$ and minimized by `binaryMajorityRule`. -/
theorem binaryBayesRiskFun_le_integral_indicator_loss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Bool} (hS : Measurable S) (d : Bool) :
    binaryBayesRiskFun (μ.real {ω | S ω = true}) ≤
      ∫ ω, binaryZeroOneLoss (S ω) d ∂μ := by
  have hmap : ∫ ω, binaryZeroOneLoss (S ω) d ∂μ =
      ∫ s, binaryZeroOneLoss s d ∂(μ.map S) :=
    (integral_map (f := fun s : Bool ↦ binaryZeroOneLoss s d)
      hS.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  have hreal : (μ.map S).real {true} = μ.real {ω | S ω = true} := by
    rw [map_measureReal_apply hS (measurableSet_singleton true)]
    rfl
  rw [hmap, ← hreal]
  exact binaryBayesRiskFun_le_integral_binaryZeroOneLoss (μ.map S) d

/-- Attainment of the minimal $0$-$1$ risk on an event indicator $S : \Omega \to \mathrm{Bool}$. -/
theorem integral_indicator_loss_majority {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Bool} (hS : Measurable S) :
    ∫ ω, binaryZeroOneLoss (S ω) (binaryMajorityRule (μ.real {ω | S ω = true})) ∂μ =
      binaryBayesRiskFun (μ.real {ω | S ω = true}) := by
  set d := binaryMajorityRule (μ.real {ω | S ω = true})
  have hmap : ∫ ω, binaryZeroOneLoss (S ω) d ∂μ =
      ∫ s, binaryZeroOneLoss s d ∂(μ.map S) :=
    (integral_map (f := fun s : Bool ↦ binaryZeroOneLoss s d)
      hS.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  have hreal : (μ.map S).real {true} = μ.real {ω | S ω = true} := by
    rw [map_measureReal_apply hS (measurableSet_singleton true)]
    rfl
  rw [hmap, show d = binaryMajorityRule ((μ.map S).real {true}) by rw [hreal]]
  rw [integral_binaryZeroOneLoss_majority (μ.map S), hreal]

/-- Quadratic loss $L(\theta, \delta) = (\theta - \delta)^2$. -/
def quadLoss (θ d : ℝ) : ℝ :=
  (θ - d) ^ 2

lemma quadLoss_def (θ d : ℝ) : quadLoss θ d = (θ - d) ^ 2 := by rfl

/-- Under quadratic loss (`sections/agents_v5.tex:49`), the posterior mean
$\int \theta\,\mathrm{d}\mu$ minimizes posterior expected loss $\int (\theta - d)^2\,\mathrm{d}\mu$.
-/
theorem integral_quadLoss_ge_integral_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun θ : ℝ ↦ θ ^ 2) μ) (h1 : Integrable (fun θ : ℝ ↦ θ) μ) (d : ℝ) :
    ∫ θ, quadLoss θ (∫ t, t ∂μ) ∂μ ≤ ∫ θ, quadLoss θ d ∂μ := by
  set m : ℝ := ∫ t, t ∂μ
  have h_id : ∀ d' : ℝ, ∫ θ, quadLoss θ d' ∂μ =
      (∫ θ, θ ^ 2 ∂μ) - 2 * d' * m + d' ^ 2 := by
    intro d'
    have hfun : (fun θ : ℝ ↦ quadLoss θ d') =
        fun θ ↦ (θ ^ 2 - (2 * d') * θ) + d' ^ 2 := by
      ext θ; rw [quadLoss_def]; ring
    have hint12 : Integrable (fun θ : ℝ ↦ θ ^ 2 - (2 * d') * θ) μ :=
      h2.sub (h1.const_mul (2 * d'))
    rw [hfun, integral_add hint12 (integrable_const _),
      integral_sub h2 (h1.const_mul (2 * d')), integral_const_mul, integral_const]
    simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one]
    ring
  rw [h_id m, h_id d]
  nlinarith [sq_nonneg (d - m)]

end LossOptimality

/-! ### Alice's Objective, Integrated Risks, and Exact Decompositions -/

section Mechanisms

/-- Full release mechanism $q^{\mathrm{full}}(\cdot \mid x) = \delta_x$. -/
def fullRelease (X : Type*) [MeasurableSpace X] : Kernel X X :=
  Kernel.id

lemma fullRelease_def (X : Type*) [MeasurableSpace X] :
    fullRelease X = Kernel.id := by rfl

@[simp]
lemma fullRelease_apply (X : Type*) [MeasurableSpace X] (x : X) :
    fullRelease X x = Measure.dirac x := by rfl

instance instIsMarkovKernelFullRelease (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (fullRelease X) := by
  rw [fullRelease_def]; infer_instance

/-- Null release mechanism $q^\dagger(\cdot \mid x) = \delta_\dagger$ (constant cemetery output). -/
def nullRelease (X : Type*) [MeasurableSpace X] : Kernel X Unit :=
  Kernel.const X (Measure.dirac ())

lemma nullRelease_def (X : Type*) [MeasurableSpace X] :
    nullRelease X = Kernel.const X (Measure.dirac ()) := by rfl

@[simp]
lemma nullRelease_apply (X : Type*) [MeasurableSpace X] (x : X) :
    nullRelease X x = Measure.dirac () := by rfl

instance instIsMarkovKernelNullRelease (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (nullRelease X) := by
  rw [nullRelease_def]; infer_instance

end Mechanisms

section Risks

variable {Θ X H D_B D_E : Type*}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H]

/-- Alice's pointwise conditional loss (`sections/agents_v5.tex:79-91`):
$L_A((\theta, x), q) = \int_{\mathcal H} L_B(\theta, \delta_B(\eta))\,q(\mathrm{d}\eta\mid x)
- \lambda \int_{\mathcal H} L_E(x, \delta_E(\eta))\,q(\mathrm{d}\eta\mid x)$. -/
def alicePointLoss (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (q : Kernel X H)
    (δ_B : H → D_B) (δ_E : H → D_E) (lam : ℝ) (θ : Θ) (x : X) : ℝ :=
  (∫ η, L_B θ (δ_B η) ∂(q x)) - lam * ∫ η, L_E x (δ_E η) ∂(q x)

omit [MeasurableSpace Θ] in
lemma alicePointLoss_def (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (q : Kernel X H)
    (δ_B : H → D_B) (δ_E : H → D_E) (lam : ℝ) (θ : Θ) (x : X) :
    alicePointLoss L_B L_E q δ_B δ_E lam θ x =
      (∫ η, L_B θ (δ_B η) ∂(q x)) - lam * ∫ η, L_E x (δ_E η) ∂(q x) := by rfl

omit [MeasurableSpace Θ] in
/-- Deterministic reduction of Alice's pointwise loss (`sections/agents_v5.tex:97-105`). -/
theorem alicePointLoss_deterministic (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    {f : X → H} (hf : Measurable f) (δ_B : H → D_B) (δ_E : H → D_E)
    (lam : ℝ) (θ : Θ) (x : X)
    (hB_meas : StronglyMeasurable (fun η ↦ L_B θ (δ_B η)))
    (hE_meas : StronglyMeasurable (fun η ↦ L_E x (δ_E η))) :
    alicePointLoss L_B L_E (Kernel.deterministic f hf) δ_B δ_E lam θ x =
      L_B θ (δ_B (f x)) - lam * L_E x (δ_E (f x)) := by
  rw [alicePointLoss_def, Kernel.deterministic_apply,
    integral_dirac' _ (f x) hB_meas, integral_dirac' _ (f x) hE_meas]

/-- Bob's integrated inference risk $R_B(\pi, q) = \iiint L_B(\theta, \delta_B(\eta))\,
q(\mathrm{d}\eta\mid x)\,p(\mathrm{d}x\mid \theta)\,\pi(\mathrm{d}\theta)$. -/
def bobIntegratedRisk (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (δ_B : H → D_B) (π : Measure Θ) : ℝ :=
  ∫ θ, ∫ x, ∫ η, L_B θ (δ_B η) ∂(q x) ∂(p θ) ∂π

lemma bobIntegratedRisk_def (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (δ_B : H → D_B) (π : Measure Θ) :
    bobIntegratedRisk L_B p q δ_B π =
      ∫ θ, ∫ x, ∫ η, L_B θ (δ_B η) ∂(q x) ∂(p θ) ∂π := by rfl

/-- Eve's integrated privacy risk $R_E(\pi, q) = \iint L_E(x, \delta_E(\eta))\,
q(\mathrm{d}\eta\mid x)\,(p \circ_m \pi)(\mathrm{d}x)$. -/
def eveIntegratedRisk (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (δ_E : H → D_E) (π : Measure Θ) : ℝ :=
  ∫ x, ∫ η, L_E x (δ_E η) ∂(q x) ∂(p ∘ₘ π)

lemma eveIntegratedRisk_def (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (δ_E : H → D_E) (π : Measure Θ) :
    eveIntegratedRisk L_E p q δ_E π =
      ∫ x, ∫ η, L_E x (δ_E η) ∂(q x) ∂(p ∘ₘ π) := by rfl

/-- Alice's integrated mechanism risk (ex-ante risk) $R_A(\pi, q) = \iint L_A((\theta, x), q)\,
\pi(\mathrm{d}\theta, \mathrm{d}x)$. -/
def aliceIntegratedRisk (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (δ_B : H → D_B) (δ_E : H → D_E) (lam : ℝ) (π : Measure Θ) : ℝ :=
  ∫ pθx, alicePointLoss L_B L_E q δ_B δ_E lam pθx.1 pθx.2 ∂(π ⊗ₘ p)

lemma aliceIntegratedRisk_def (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (δ_B : H → D_B) (δ_E : H → D_E) (lam : ℝ) (π : Measure Θ) :
    aliceIntegratedRisk L_B L_E p q δ_B δ_E lam π =
      ∫ pθx, alicePointLoss L_B L_E q δ_B δ_E lam pθx.1 pθx.2 ∂(π ⊗ₘ p) := by rfl

private lemma integrable_of_bounded_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    {f : α × β → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ z, |f z| ≤ C) :
    Integrable f (μ ⊗ₘ κ) :=
  Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
    simpa [Real.norm_eq_abs] using hf_bd z)

/-- Decomposition `R_A = R_B - λ R_E` (`sections/agents_v5.tex:183-191`). -/
theorem aliceIntegratedRisk_eq_sub (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p]
    (δ_B : H → D_B) (δ_E : H → D_E) (lam : ℝ)
    (hB_int : Integrable (fun pθx : Θ × X ↦ ∫ η, L_B pθx.1 (δ_B η) ∂(q pθx.2)) (π ⊗ₘ p))
    (hE_int : Integrable (fun x : X ↦ ∫ η, L_E x (δ_E η) ∂(q x)) (p ∘ₘ π)) :
    aliceIntegratedRisk L_B L_E p q δ_B δ_E lam π =
      bobIntegratedRisk L_B p q δ_B π - lam * eveIntegratedRisk L_E p q δ_E π := by
  have hE_snd : Integrable (fun pθx : Θ × X ↦ ∫ η, L_E pθx.2 (δ_E η) ∂(q pθx.2)) (π ⊗ₘ p) :=
    (Measure.integrable_compProd_snd_iff hE_int.aestronglyMeasurable).mpr hE_int
  have hE_comp : Integrable (fun pθx : Θ × X ↦ lam * ∫ η, L_E pθx.2 (δ_E η) ∂(q pθx.2))
      (π ⊗ₘ p) :=
    hE_snd.const_mul lam
  rw [aliceIntegratedRisk_def]
  simp_rw [alicePointLoss_def]
  rw [integral_sub hB_int hE_comp, integral_const_mul]
  congr 1
  · rw [Measure.integral_compProd hB_int, bobIntegratedRisk_def]
  · rw [eveIntegratedRisk_def, ← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable (by
        rw [← Measure.snd, Measure.snd_compProd]
        exact hE_int.aestronglyMeasurable)]

/-- Second representation of Bob's risk (`sections/agents_v5.tex:193-199`):
$R_B(\pi, q) = \iint L_B(\theta, \delta_B(\eta))\,(q \circ_k p)(\mathrm{d}\eta\mid\theta)\,
\pi(\mathrm{d}\theta)$. -/
theorem bobIntegratedRisk_eq_comp (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (δ_B : H → D_B) (π : Measure Θ)
    (hInt : ∀ θ, Integrable (fun η ↦ L_B θ (δ_B η)) ((q ∘ₖ p) θ)) :
    bobIntegratedRisk L_B p q δ_B π =
      ∫ θ, ∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ) ∂π := by
  rw [bobIntegratedRisk_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  exact (Kernel.integral_comp (hInt θ)).symm

/-- Posterior-risk representation of Bob's risk (`sections/agents_v5.tex:38-47, 193-199`):
$R_B(\pi, q) =
  \int \rho_B((\eta, q), \delta_B(\eta))\,(q \circ_m p \circ_m \pi)(\mathrm{d}\eta)$. -/
theorem bobIntegratedRisk_eq_postRisk (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (π : Measure Θ) [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ]
    (δ_B : H → D_B)
    (hJoint : Integrable (fun z : Θ × H ↦ L_B z.1 (δ_B z.2)) (π ⊗ₘ (q ∘ₖ p))) :
    bobIntegratedRisk L_B p q δ_B π =
      ∫ η, bobPostRisk L_B p q π η (δ_B η) ∂(q ∘ₘ p ∘ₘ π) := by
  have hθ_int : ∀ᵐ θ ∂π, Integrable (fun η ↦ L_B θ (δ_B η)) ((q ∘ₖ p) θ) :=
    (Measure.integrable_compProd_iff hJoint.aestronglyMeasurable).mp hJoint |>.1
  have h1 : bobIntegratedRisk L_B p q δ_B π =
      ∫ θ, ∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ) ∂π := by
    rw [bobIntegratedRisk_def]
    refine integral_congr_ae ?_
    filter_upwards [hθ_int] with θ hθ
    exact (Kernel.integral_comp hθ).symm
  have hswap : Integrable (fun z : H × Θ ↦ L_B z.2 (δ_B z.1))
      (((q ∘ₖ p) ∘ₘ π) ⊗ₘ (q ∘ₖ p)†π) := by
    rw [compProd_posterior_eq_map_swap]
    exact (integrable_map_equiv (MeasurableEquiv.prodComm : Θ × H ≃ᵐ H × Θ)
      (fun z : H × Θ ↦ L_B z.2 (δ_B z.1))).mpr hJoint
  have hmap_eq : ∫ z : Θ × H, L_B z.1 (δ_B z.2) ∂(π ⊗ₘ (q ∘ₖ p)) =
      ∫ z : H × Θ, L_B z.2 (δ_B z.1) ∂((π ⊗ₘ (q ∘ₖ p)).map Prod.swap) :=
    (integral_map_equiv (MeasurableEquiv.prodComm : Θ × H ≃ᵐ H × Θ)
      (fun z : H × Θ ↦ L_B z.2 (δ_B z.1))).symm
  have hassoc : q ∘ₘ p ∘ₘ π = (q ∘ₖ p) ∘ₘ π := Measure.comp_assoc
  rw [h1, ← Measure.integral_compProd hJoint, hmap_eq, ← compProd_posterior_eq_map_swap,
    Measure.integral_compProd hswap, hassoc]
  rfl

/-- Posterior-risk representation of Eve's risk (`sections/agents_v5.tex:52-62, 204-210`):
$R_E(\pi, q) = \int \rho_E((\eta, q), \delta_E(\eta))\,(q \circ_m p \circ_m \pi)(\mathrm{d}\eta)$.
-/
theorem eveIntegratedRisk_eq_postRisk (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (π : Measure Θ) [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    [StandardBorelSpace X] [Nonempty X]
    (δ_E : H → D_E)
    (hJoint : Integrable (fun z : X × H ↦ L_E z.1 (δ_E z.2)) ((p ∘ₘ π) ⊗ₘ q)) :
    eveIntegratedRisk L_E p q δ_E π =
      ∫ η, evePostRisk L_E p q π η (δ_E η) ∂(q ∘ₘ p ∘ₘ π) := by
  have hswap : Integrable (fun z : H × X ↦ L_E z.2 (δ_E z.1))
      ((q ∘ₘ p ∘ₘ π) ⊗ₘ q†(p ∘ₘ π)) := by
    rw [compProd_posterior_eq_map_swap]
    exact (integrable_map_equiv (MeasurableEquiv.prodComm : X × H ≃ᵐ H × X)
      (fun z : H × X ↦ L_E z.2 (δ_E z.1))).mpr hJoint
  have hmap_eq : ∫ z : X × H, L_E z.1 (δ_E z.2) ∂((p ∘ₘ π) ⊗ₘ q) =
      ∫ z : H × X, L_E z.2 (δ_E z.1) ∂(((p ∘ₘ π) ⊗ₘ q).map Prod.swap) :=
    (integral_map_equiv (MeasurableEquiv.prodComm : X × H ≃ᵐ H × X)
      (fun z : H × X ↦ L_E z.2 (δ_E z.1))).symm
  rw [eveIntegratedRisk_def, ← Measure.integral_compProd hJoint, hmap_eq,
    ← compProd_posterior_eq_map_swap, Measure.integral_compProd hswap]
  rfl

/-- Canonical `Mathlib.Probability.Decision.bayesRisk` value for Bob under mechanism $q$
(real-valued from nonnegative loss). -/
def bobBayesRiskReal [MeasurableSpace D_B] (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) : ℝ :=
  (bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π).toReal

lemma bobBayesRiskReal_def [MeasurableSpace D_B] (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) :
    bobBayesRiskReal L_B p q π =
      (bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π).toReal := by rfl

/-- Canonical `Mathlib.Probability.Decision.bayesRisk` value for Eve under mechanism $q$. -/
def eveBayesRiskReal [MeasurableSpace D_E] (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) : ℝ :=
  (bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π)).toReal

lemma eveBayesRiskReal_def [MeasurableSpace D_E] (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) :
    eveBayesRiskReal L_E p q π =
      (bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π)).toReal := by rfl

/-- Alice's optimal ex-ante Bayes risk $R_A(\pi, q) = R_B(\pi, q) - \lambda R_E(\pi, q)$ evaluated
at Bayes-optimal agent decisions (`Mathlib` `bayesRisk`). -/
def aliceBayesRiskReal [MeasurableSpace D_B] [MeasurableSpace D_E]
    (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (lam : ℝ) (π : Measure Θ) : ℝ :=
  bobBayesRiskReal L_B p q π - lam * eveBayesRiskReal L_E p q π

lemma aliceBayesRiskReal_def [MeasurableSpace D_B] [MeasurableSpace D_E]
    (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (lam : ℝ) (π : Measure Θ) :
    aliceBayesRiskReal L_B L_E p q lam π =
      bobBayesRiskReal L_B p q π - lam * eveBayesRiskReal L_E p q π := by rfl

/-- Real-valued average risk equals `(avgRisk ...).toReal` for a nonnegative deterministic rule and
bounded measurable loss. -/
theorem bobIntegratedRisk_eq_toReal_avgRisk [MeasurableSpace D_B]
    (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_B : H → D_B} (hδ_B : Measurable δ_B) (hL_meas : Measurable (uncurry L_B))
    (hL_nn : ∀ θ d, 0 ≤ L_B θ d) {C : ℝ} (hL_bd : ∀ θ d, L_B θ d ≤ C) :
    bobIntegratedRisk L_B p q δ_B π =
      (avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p)
        (Kernel.deterministic δ_B hδ_B) π).toReal := by
  have hcomp_int : ∀ θ, Integrable (fun η ↦ L_B θ (δ_B η)) ((q ∘ₖ p) θ) := fun θ ↦
    Integrable.of_bound (hL_meas.comp (measurable_const.prodMk hδ_B)).aestronglyMeasurable
      C (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (hL_nn θ (δ_B η))]; exact hL_bd θ (δ_B η))
  rw [bobIntegratedRisk_eq_comp L_B p q δ_B π hcomp_int]
  have h_avg : avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p)
      (Kernel.deterministic δ_B hδ_B) π =
      ∫⁻ θ, ∫⁻ η, ENNReal.ofReal (L_B θ (δ_B η)) ∂((q ∘ₖ p) θ) ∂π := by
    rw [avgRisk]
    refine lintegral_congr fun θ ↦ ?_
    rw [Kernel.lintegral_comp (Kernel.deterministic δ_B hδ_B) (q ∘ₖ p) θ
      (g := fun y ↦ ENNReal.ofReal (L_B θ y))
      ((hL_meas.comp measurable_prodMk_left).ennreal_ofReal)]
    simp_rw [Kernel.lintegral_deterministic' hδ_B (f := fun c ↦ ENNReal.ofReal (L_B θ c))
      ((hL_meas.comp measurable_prodMk_left).ennreal_ofReal)]
  rw [h_avg]
  have h_inner_eq : ∀ θ,
      ENNReal.ofReal (∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ)) =
        ∫⁻ η, ENNReal.ofReal (L_B θ (δ_B η)) ∂((q ∘ₖ p) θ) := fun θ ↦
    ofReal_integral_eq_lintegral_ofReal (hcomp_int θ) (ae_of_all _ fun η ↦ hL_nn θ (δ_B η))
  have h_outer_int : Integrable (fun θ ↦ ∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ)) π := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun θ ↦ ?_)
    · have hmeas : Measurable (fun z : Θ × H ↦ L_B z.1 (δ_B z.2)) :=
        hL_meas.comp (measurable_fst.prodMk (hδ_B.comp measurable_snd))
      have hInt_cp : Integrable (fun z : Θ × H ↦ L_B z.1 (δ_B z.2)) (π ⊗ₘ (q ∘ₖ p)) :=
        integrable_of_bounded_compProd π (q ∘ₖ p) hmeas fun z ↦ by
          rw [abs_of_nonneg (hL_nn _ _)]; exact hL_bd _ _
      exact hInt_cp.integral_compProd.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun η ↦ hL_nn θ (δ_B η))]
      calc ∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ)
          ≤ ∫ _ : H, C ∂((q ∘ₖ p) θ) :=
            integral_mono (hcomp_int θ) (integrable_const C) (fun η ↦ hL_bd θ (δ_B η))
        _ = C := by simp
  have h_outer_eq : ENNReal.ofReal (∫ θ, ∫ η, L_B θ (δ_B η) ∂((q ∘ₖ p) θ) ∂π) =
      ∫⁻ θ, ∫⁻ η, ENNReal.ofReal (L_B θ (δ_B η)) ∂((q ∘ₖ p) θ) ∂π := by
    simp_rw [← h_inner_eq]
    exact ofReal_integral_eq_lintegral_ofReal h_outer_int
      (ae_of_all _ fun θ ↦ integral_nonneg fun η ↦ hL_nn θ (δ_B η))
  rw [← h_outer_eq, ENNReal.toReal_ofReal (integral_nonneg fun θ ↦
    integral_nonneg fun η ↦ hL_nn θ (δ_B η))]

/-- Real-valued average risk for Eve equals `(avgRisk ...).toReal` for a nonnegative deterministic
rule and bounded measurable loss. -/
theorem eveIntegratedRisk_eq_toReal_avgRisk [MeasurableSpace D_E]
    (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_E : H → D_E} (hδ_E : Measurable δ_E) (hL_meas : Measurable (uncurry L_E))
    (hL_nn : ∀ x d, 0 ≤ L_E x d) {C : ℝ} (hL_bd : ∀ x d, L_E x d ≤ C) :
    eveIntegratedRisk L_E p q δ_E π =
      (avgRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q
        (Kernel.deterministic δ_E hδ_E) (p ∘ₘ π)).toReal := by
  have hcomp_int : ∀ x, Integrable (fun η ↦ L_E x (δ_E η)) (q x) := fun x ↦
    Integrable.of_bound (hL_meas.comp (measurable_const.prodMk hδ_E)).aestronglyMeasurable
      C (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (hL_nn x (δ_E η))]; exact hL_bd x (δ_E η))
  have h_avg : avgRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q
      (Kernel.deterministic δ_E hδ_E) (p ∘ₘ π) =
      ∫⁻ x, ∫⁻ η, ENNReal.ofReal (L_E x (δ_E η)) ∂(q x) ∂(p ∘ₘ π) := by
    rw [avgRisk]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.lintegral_comp (Kernel.deterministic δ_E hδ_E) q x
      (g := fun y ↦ ENNReal.ofReal (L_E x y))
      ((hL_meas.comp measurable_prodMk_left).ennreal_ofReal)]
    simp_rw [Kernel.lintegral_deterministic' hδ_E (f := fun c ↦ ENNReal.ofReal (L_E x c))
      ((hL_meas.comp measurable_prodMk_left).ennreal_ofReal)]
  rw [eveIntegratedRisk_def, h_avg]
  have h_inner_eq : ∀ x, ENNReal.ofReal (∫ η, L_E x (δ_E η) ∂(q x)) =
      ∫⁻ η, ENNReal.ofReal (L_E x (δ_E η)) ∂(q x) := fun x ↦
    ofReal_integral_eq_lintegral_ofReal (hcomp_int x) (ae_of_all _ fun η ↦ hL_nn x (δ_E η))
  have h_outer_int : Integrable (fun x ↦ ∫ η, L_E x (δ_E η) ∂(q x)) (p ∘ₘ π) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun x ↦ ?_)
    · have hmeas : Measurable (fun z : X × H ↦ L_E z.1 (δ_E z.2)) :=
        hL_meas.comp (measurable_fst.prodMk (hδ_E.comp measurable_snd))
      have hInt_cp : Integrable (fun z : X × H ↦ L_E z.1 (δ_E z.2)) ((p ∘ₘ π) ⊗ₘ q) :=
        integrable_of_bounded_compProd (p ∘ₘ π) q hmeas fun z ↦ by
          rw [abs_of_nonneg (hL_nn _ _)]; exact hL_bd _ _
      exact hInt_cp.integral_compProd.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun η ↦ hL_nn x (δ_E η))]
      calc ∫ η, L_E x (δ_E η) ∂(q x)
          ≤ ∫ _ : H, C ∂(q x) :=
            integral_mono (hcomp_int x) (integrable_const C) (fun η ↦ hL_bd x (δ_E η))
        _ = C := by simp
  have h_outer_eq : ENNReal.ofReal (∫ x, ∫ η, L_E x (δ_E η) ∂(q x) ∂(p ∘ₘ π)) =
      ∫⁻ x, ∫⁻ η, ENNReal.ofReal (L_E x (δ_E η)) ∂(q x) ∂(p ∘ₘ π) := by
    simp_rw [← h_inner_eq]
    exact ofReal_integral_eq_lintegral_ofReal h_outer_int
      (ae_of_all _ fun x ↦ integral_nonneg fun η ↦ hL_nn x (δ_E η))
  rw [← h_outer_eq, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
    integral_nonneg fun η ↦ hL_nn x (δ_E η))]

/-- When `δ_B` and `δ_E` are Bayes-optimal (`IsArgminEstimator`) for bounded nonnegative losses,
`aliceIntegratedRisk` agrees identically with `aliceBayesRiskReal`. -/
theorem aliceIntegratedRisk_eq_aliceBayesRiskReal
    [MeasurableSpace D_B] [MeasurableSpace D_E]
    (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace X] [Nonempty X]
    {δ_B : H → D_B} {δ_E : H → D_E}
    (hB_meas : Measurable (uncurry L_B)) (hE_meas : Measurable (uncurry L_E))
    (hB_nn : ∀ θ d, 0 ≤ L_B θ d) (hE_nn : ∀ x d, 0 ≤ L_E x d)
    {C_B C_E : ℝ} (hB_bd : ∀ θ d, L_B θ d ≤ C_B) (hE_bd : ∀ x d, L_E x d ≤ C_E)
    (hδ_B : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π δ_B)
    (hδ_E : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) δ_E)
    (lam : ℝ) :
    aliceIntegratedRisk L_B L_E p q δ_B δ_E lam π =
      aliceBayesRiskReal L_B L_E p q lam π := by
  have hB_cp : Integrable (fun pθx : Θ × X ↦ ∫ η, L_B pθx.1 (δ_B η) ∂(q pθx.2)) (π ⊗ₘ p) := by
    refine Integrable.of_bound ?_ C_B (ae_of_all _ fun pθx ↦ ?_)
    · have hmeas : Measurable (fun z : (Θ × X) × H ↦ L_B z.1.1 (δ_B z.2)) :=
        hB_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (hδ_B.measurable.comp measurable_snd))
      have hInt : Integrable (fun z : (Θ × X) × H ↦ L_B z.1.1 (δ_B z.2))
          ((π ⊗ₘ p) ⊗ₘ q.prodMkLeft Θ) :=
        integrable_of_bounded_compProd (π ⊗ₘ p) (q.prodMkLeft Θ) hmeas fun z ↦ by
          rw [abs_of_nonneg (hB_nn _ _)]; exact hB_bd _ _
      exact hInt.integral_compProd.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun η ↦ hB_nn _ _)]
      calc ∫ η, L_B pθx.1 (δ_B η) ∂(q pθx.2)
          ≤ ∫ _ : H, C_B ∂(q pθx.2) :=
            integral_mono (Integrable.of_bound
              (hB_meas.comp (measurable_const.prodMk hδ_B.measurable)).aestronglyMeasurable C_B
              (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (hB_nn _ _)]; exact hB_bd _ _))
              (integrable_const C_B) (fun η ↦ hB_bd _ _)
        _ = C_B := by simp
  have hE_int : Integrable (fun x : X ↦ ∫ η, L_E x (δ_E η) ∂(q x)) (p ∘ₘ π) := by
    refine Integrable.of_bound ?_ C_E (ae_of_all _ fun x ↦ ?_)
    · have hmeas : Measurable (fun z : X × H ↦ L_E z.1 (δ_E z.2)) :=
        hE_meas.comp (measurable_fst.prodMk (hδ_E.measurable.comp measurable_snd))
      have hInt : Integrable (fun z : X × H ↦ L_E z.1 (δ_E z.2)) ((p ∘ₘ π) ⊗ₘ q) :=
        integrable_of_bounded_compProd (p ∘ₘ π) q hmeas fun z ↦ by
          rw [abs_of_nonneg (hE_nn _ _)]; exact hE_bd _ _
      exact hInt.integral_compProd.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun η ↦ hE_nn _ _)]
      calc ∫ η, L_E x (δ_E η) ∂(q x)
          ≤ ∫ _ : H, C_E ∂(q x) :=
            integral_mono (Integrable.of_bound
              (hE_meas.comp (measurable_const.prodMk hδ_E.measurable)).aestronglyMeasurable C_E
              (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg (hE_nn _ _)]; exact hE_bd _ _))
              (integrable_const C_E) (fun η ↦ hE_bd _ _)
        _ = C_E := by simp
  rw [aliceIntegratedRisk_eq_sub _ _ _ _ _ _ _ _ hB_cp hE_int, aliceBayesRiskReal_def,
    bobIntegratedRisk_eq_toReal_avgRisk L_B p q π hδ_B.measurable hB_meas hB_nn hB_bd,
    eveIntegratedRisk_eq_toReal_avgRisk L_E p q π hδ_E.measurable hE_meas hE_nn hE_bd,
    (hδ_B.isBayesEstimator hB_meas.ennreal_ofReal),
    (hδ_E.isBayesEstimator hE_meas.ennreal_ofReal)]
  rfl

end Risks

/-! ### Calibration, Non-Locality Counterexample, and Sufficiency Dominance -/

section StructuralTheorems

variable {Θ X S H D_B D_E : Type*}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace H]
  [MeasurableSpace D_B] [MeasurableSpace D_E]

/-- Calibration multiplier (`sections/agents_v5.tex:258-264`, `\eqref{equ-lambda-full=dagger}`)
equating full and null release risks:
$\lambda = (R_B(\pi, q^\dagger) - R_B(\pi, q^{\mathrm{full}})) /
(R_E(\pi, q^\dagger) - R_E(\pi, q^{\mathrm{full}}))$. -/
def calibrationLambda (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (π : Measure Θ) : ℝ :=
  (bobBayesRiskReal L_B p (nullRelease X) π - bobBayesRiskReal L_B p (fullRelease X) π) /
    (eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p (fullRelease X) π)

lemma calibrationLambda_def (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (π : Measure Θ) :
    calibrationLambda L_B L_E p π =
      (bobBayesRiskReal L_B p (nullRelease X) π - bobBayesRiskReal L_B p (fullRelease X) π) /
        (eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p (fullRelease X) π) := by
  rfl

/-- When $R_E(\pi, q^\dagger) \neq R_E(\pi, q^{\mathrm{full}})$, the calibrated multiplier gives
exact indifference $R_A(\pi, q^{\mathrm{full}}) = R_A(\pi, q^\dagger)$
(`sections/agents_v5.tex:251-265`). -/
theorem aliceRisk_full_eq_null_of_calibrationLambda (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (π : Measure Θ)
    (hne : eveBayesRiskReal L_E p (nullRelease X) π -
      eveBayesRiskReal L_E p (fullRelease X) π ≠ 0) :
    aliceBayesRiskReal L_B L_E p (fullRelease X) (calibrationLambda L_B L_E p π) π =
      aliceBayesRiskReal L_B L_E p (nullRelease X) (calibrationLambda L_B L_E p π) π := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, calibrationLambda_def]
  field_simp [hne]
  ring

/-- When $\lambda = 0$, $R_A(\pi, q) = R_B(\pi, q)$ is minimized by the full release
$q^{\mathrm{full}}$ (`sections/agents_v5.tex:249`). -/
theorem aliceBayesRiskReal_zero_full_le (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (h_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤) :
    aliceBayesRiskReal L_B L_E p (fullRelease X) 0 π ≤ aliceBayesRiskReal L_B L_E p q 0 π := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, zero_mul, sub_zero, zero_mul, sub_zero,
    bobBayesRiskReal_def, bobBayesRiskReal_def, fullRelease_def, Kernel.id_comp]
  exact ENNReal.toReal_mono h_ne_top (bayesRisk_le_bayesRisk_comp _ p π q)

/-- For sufficiently large $\lambda$, the null release dominates any mechanism $q$ achieving
strictly lower privacy risk $R_E(\pi, q) < R_E(\pi, q^\dagger)$ (`sections/agents_v5.tex:249`). -/
theorem aliceBayesRiskReal_null_le_of_large_lambda (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) {lam : ℝ}
    (hE : eveBayesRiskReal L_E p q π < eveBayesRiskReal L_E p (nullRelease X) π)
    (hlam : (bobBayesRiskReal L_B p (nullRelease X) π - bobBayesRiskReal L_B p q π) /
      (eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p q π) ≤ lam) :
    aliceBayesRiskReal L_B L_E p (nullRelease X) lam π ≤
      aliceBayesRiskReal L_B L_E p q lam π := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def]
  have hpos : 0 < eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p q π :=
    sub_pos.mpr hE
  have hmul : bobBayesRiskReal L_B p (nullRelease X) π - bobBayesRiskReal L_B p q π ≤
      lam * (eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p q π) :=
    (div_le_iff₀ hpos).mp hlam
  linarith

/-- For every Markov mechanism $q$, full disclosure yields the smallest (best for Eve) privacy risk:
$R_E(\pi, q^{\mathrm{full}}) \le R_E(\pi, q)$ whenever Eve's Bayes risk under $q$ is finite. -/
theorem eveBayesRiskReal_full_le_of_markov (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (h_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal L_E p (fullRelease X) π ≤ eveBayesRiskReal L_E p q π := by
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def, fullRelease_def]
  have hle : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (Kernel.id : Kernel X X) (p ∘ₘ π) ≤
      bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) := by
    simpa using bayesRisk_le_bayesRisk_comp (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.id : Kernel X X) (p ∘ₘ π) q
  exact ENNReal.toReal_mono h_ne_top hle

/-- **Sufficiency Weak-Dominance Theorem** (`sections/agents_v5.tex:280`):
if $T : \mathcal{X} \to S$ is sufficient for $p(\cdot \mid \theta)$, then releasing
$q^T = \delta_{T(x)}$ gives Bob identical Bayes risk to the full release, increases Eve's privacy
risk $R_E(\pi, q^{\mathrm{full}}) \le R_E(\pi, q^T)$, and therefore weakly dominates full release:
$R_A(\pi, q^T) \le R_A(\pi, q^{\mathrm{full}})$ for all $\lambda \ge 0$. -/
theorem sufficiency_weak_dominance (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) {T : X → S} (hT : Measurable T)
    (hSuff : IsSufficientStatistic (fun θ ↦ p θ) T) (π : Measure Θ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic T hT) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (Kernel.deterministic T hT) π =
        bobBayesRiskReal L_B p (fullRelease X) π ∧
      eveBayesRiskReal L_E p (fullRelease X) π ≤
        eveBayesRiskReal L_E p (Kernel.deterministic T hT) π ∧
      aliceBayesRiskReal L_B L_E p (Kernel.deterministic T hT) lam π ≤
        aliceBayesRiskReal L_B L_E p (fullRelease X) lam π := by
  have hBlack : IsBlackwellSufficient (p.map T) p :=
    (isBlackwellSufficient_map_iff_isSufficientStatistic p hT).mpr hSuff
  have hcomp_map : Kernel.deterministic T hT ∘ₖ p = p.map T :=
    Kernel.deterministic_comp_eq_map hT p
  have hB_le₁ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (p.map T) π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π :=
    hBlack.bayesRisk_le _ π
  have hB_le₂ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (p.map T) π :=
    bayesRisk_le_bayesRisk_map _ p π hT
  have hB_eq : bobBayesRiskReal L_B p (Kernel.deterministic T hT) π =
      bobBayesRiskReal L_B p (fullRelease X) π := by
    rw [bobBayesRiskReal_def, bobBayesRiskReal_def, hcomp_map, fullRelease_def, Kernel.id_comp]
    exact congrArg ENNReal.toReal (le_antisymm hB_le₁ hB_le₂)
  have hE_le : eveBayesRiskReal L_E p (fullRelease X) π ≤
      eveBayesRiskReal L_E p (Kernel.deterministic T hT) π :=
    eveBayesRiskReal_full_le_of_markov L_E p (Kernel.deterministic T hT) π hE_ne_top
  refine ⟨hB_eq, hE_le, ?_⟩
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB_eq]
  linarith [mul_le_mul_of_nonneg_left hE_le hlam]

/-- **Decision-Sufficiency Dominance Theorem** (`sections/agents_v5.tex:280-283`):
if Bob admits a full-data Bayes-optimal rule $\delta_B^{\mathrm{full}} = f \circ T$ factoring
through a measurable statistic $T : \mathcal{X} \to S$, then releasing $T(x)$ preserves Bob's Bayes
risk and weakly dominates the full release for all $\lambda \ge 0$. -/
theorem decisionSufficiency_weak_dominance (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ]
    {T : X → S} (hT : Measurable T) {f : S → D_B} (hf : Measurable f)
    {δ_full : X → D_B} (hfac : f ∘ T = δ_full)
    (hB_meas : Measurable (uncurry L_B))
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic T hT) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (Kernel.deterministic T hT) π =
        bobBayesRiskReal L_B p (fullRelease X) π ∧
      eveBayesRiskReal L_E p (fullRelease X) π ≤
        eveBayesRiskReal L_E p (Kernel.deterministic T hT) π ∧
      aliceBayesRiskReal L_B L_E p (Kernel.deterministic T hT) lam π ≤
        aliceBayesRiskReal L_B L_E p (fullRelease X) lam π := by
  have hcomp_map : Kernel.deterministic T hT ∘ₖ p = p.map T :=
    Kernel.deterministic_comp_eq_map hT p
  have h_det_comp : Kernel.deterministic f hf ∘ₖ (p.map T) =
      Kernel.deterministic δ_full hδ_full.measurable ∘ₖ p := by
    rw [← hcomp_map, ← Kernel.comp_assoc]
    congr 1
    ext x s hs
    simp only [Kernel.comp_apply, Kernel.deterministic_apply,
      Measure.dirac_bind (Kernel.measurable _)]
    rw [← hfac]; rfl
  have h_avg_eq : avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (p.map T)
      (Kernel.deterministic f hf) π =
      avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p
        (Kernel.deterministic δ_full hδ_full.measurable) π := by
    simp only [avgRisk, h_det_comp]
  have h_opt : avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p
      (Kernel.deterministic δ_full hδ_full.measurable) π =
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π :=
    hδ_full.isBayesEstimator hB_meas.ennreal_ofReal
  have hB_le₁ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (p.map T) π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π := by
    rw [← h_opt, ← h_avg_eq]
    exact bayesRisk_le_avgRisk _ (p.map T) (Kernel.deterministic f hf) π
  have hB_le₂ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (p.map T) π :=
    bayesRisk_le_bayesRisk_map _ p π hT
  have hB_eq : bobBayesRiskReal L_B p (Kernel.deterministic T hT) π =
      bobBayesRiskReal L_B p (fullRelease X) π := by
    rw [bobBayesRiskReal_def, bobBayesRiskReal_def, hcomp_map, fullRelease_def, Kernel.id_comp]
    exact congrArg ENNReal.toReal (le_antisymm hB_le₁ hB_le₂)
  have hE_le : eveBayesRiskReal L_E p (fullRelease X) π ≤
      eveBayesRiskReal L_E p (Kernel.deterministic T hT) π :=
    eveBayesRiskReal_full_le_of_markov L_E p (Kernel.deterministic T hT) π hE_ne_top
  refine ⟨hB_eq, hE_le, ?_⟩
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB_eq]
  linarith [mul_le_mul_of_nonneg_left hE_le hlam]

/-- Corollary (`sections/agents_v5.tex:282-283`): directly releasing Bob's optimal full-data
decision $T(x) = \delta_B(x, q^{\mathrm{full}})$ weakly dominates full release for $\lambda \ge 0$.
-/
theorem optimalDecisionRelease_weak_dominance (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ]
    {δ_full : X → D_B}
    (hB_meas : Measurable (uncurry L_B))
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic δ_full hδ_full.measurable) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (Kernel.deterministic δ_full hδ_full.measurable) π =
        bobBayesRiskReal L_B p (fullRelease X) π ∧
      aliceBayesRiskReal L_B L_E p (Kernel.deterministic δ_full hδ_full.measurable) lam π ≤
        aliceBayesRiskReal L_B L_E p (fullRelease X) lam π := by
  have h := decisionSufficiency_weak_dominance L_B L_E p π hδ_full.measurable measurable_id
    (f := id) rfl hB_meas hδ_full hlam hE_ne_top
  exact ⟨h.1, h.2.2⟩

/-- Coarsening a deterministic release `T : X → S` by postcomposition `f ∘ T` cannot decrease
Eve's Bayes risk (`sections/agents_v5.tex:282-283`):
$R_E(\pi, q^T) \le R_E(\pi, q^{f \circ T})$. -/
theorem eveBayesRiskReal_deterministic_comp_ge {S' : Type*} [MeasurableSpace S']
    (L_E : X → D_E → ℝ) (p : Kernel Θ X) {T : X → S} (hT : Measurable T)
    {f : S → S'} (hf : Measurable f) (π : Measure Θ)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic (f ∘ T) (hf.comp hT)) (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal L_E p (Kernel.deterministic T hT) π ≤
      eveBayesRiskReal L_E p (Kernel.deterministic (f ∘ T) (hf.comp hT)) π := by
  have hBlack : IsBlackwellSufficient (Kernel.deterministic T hT)
      (Kernel.deterministic (f ∘ T) (hf.comp hT)) :=
    isBlackwellSufficient_iff.mpr ⟨Kernel.deterministic f hf, inferInstance,
      (Kernel.deterministic_comp_deterministic hT hf).symm⟩
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def]
  exact ENNReal.toReal_mono hE_ne_top (hBlack.bayesRisk_le _ (p ∘ₘ π))

/-- Releasing Bob's optimal full-data decision $\delta_B(x, q^{\mathrm{full}})$ cannot decrease
Eve's privacy risk relative to full release (`sections/agents_v5.tex:282-283`):
$R_E(\pi, q^{\mathrm{full}}) \le R_E(\pi, q^{\delta_B^{\mathrm{full}}})$. -/
theorem eveBayesRiskReal_full_le_optimalDecisionRelease (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ] {δ_full : X → D_B}
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic δ_full hδ_full.measurable) (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal L_E p (fullRelease X) π ≤
      eveBayesRiskReal L_E p (Kernel.deterministic δ_full hδ_full.measurable) π :=
  eveBayesRiskReal_full_le_of_markov L_E p
    (Kernel.deterministic δ_full hδ_full.measurable) π hE_ne_top

/-- **Coarsening Dominance over Any Sufficient or Decision-Sufficient Statistic**
(`sections/agents_v5.tex:282-283`): if Bob's optimal full-data decision factors through a
measurable statistic $T : \mathcal{X} \to S$ as $\delta_{\mathrm{full}} = f \circ T$, then
releasing $\delta_{\mathrm{full}}(x)$ preserves Bob's risk, gives Eve at least as much risk as
releasing $T(x)$, and weakly dominates releasing $T(x)$ for all $\lambda \ge 0$. -/
theorem decisionSufficiency_coarsening_dominance (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ]
    {T : X → S} (hT : Measurable T) {f : S → D_B} (hf : Measurable f)
    {δ_full : X → D_B} (hfac : f ∘ T = δ_full)
    (hB_meas : Measurable (uncurry L_B))
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic δ_full hδ_full.measurable) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (Kernel.deterministic δ_full hδ_full.measurable) π =
        bobBayesRiskReal L_B p (Kernel.deterministic T hT) π ∧
      eveBayesRiskReal L_E p (Kernel.deterministic T hT) π ≤
        eveBayesRiskReal L_E p (Kernel.deterministic δ_full hδ_full.measurable) π ∧
      aliceBayesRiskReal L_B L_E p (Kernel.deterministic δ_full hδ_full.measurable) lam π ≤
        aliceBayesRiskReal L_B L_E p (Kernel.deterministic T hT) lam π := by
  have hdet_eq : Kernel.deterministic (f ∘ T) (hf.comp hT) =
      Kernel.deterministic δ_full hδ_full.measurable :=
    Kernel.deterministic_congr hfac
  have hE_ne_top_comp : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic (f ∘ T) (hf.comp hT)) (p ∘ₘ π) ≠ ⊤ := by
    rwa [hdet_eq]
  have hE_comp : eveBayesRiskReal L_E p (Kernel.deterministic T hT) π ≤
      eveBayesRiskReal L_E p (Kernel.deterministic δ_full hδ_full.measurable) π := by
    simpa only [hdet_eq] using
      eveBayesRiskReal_deterministic_comp_ge L_E p hT hf π hE_ne_top_comp
  have hE_ne_top_T : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic T hT) (p ∘ₘ π) ≠ ⊤ := by
    have hBlack : IsBlackwellSufficient (Kernel.deterministic T hT)
        (Kernel.deterministic δ_full hδ_full.measurable) :=
      isBlackwellSufficient_iff.mpr ⟨Kernel.deterministic f hf, inferInstance,
        by rw [← hdet_eq, Kernel.deterministic_comp_deterministic hT hf]⟩
    exact ne_top_of_le_ne_top hE_ne_top (hBlack.bayesRisk_le _ (p ∘ₘ π))
  have hT_dom := decisionSufficiency_weak_dominance L_B L_E p π hT hf hfac hB_meas hδ_full hlam
    hE_ne_top_T
  have hopt_dom := optimalDecisionRelease_weak_dominance L_B L_E p π hB_meas hδ_full hlam
    hE_ne_top
  have hB_eq : bobBayesRiskReal L_B p (Kernel.deterministic δ_full hδ_full.measurable) π =
      bobBayesRiskReal L_B p (Kernel.deterministic T hT) π :=
    hopt_dom.1.trans hT_dom.1.symm
  refine ⟨hB_eq, hE_comp, ?_⟩
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def, hB_eq]
  linarith [mul_le_mul_of_nonneg_left hE_comp hlam]

private lemma bool_measure_apply (μ : Measure Bool) (s : Set Bool) :
    μ s = s.indicator (fun _ ↦ 1) false * μ {false} +
      s.indicator (fun _ ↦ 1) true * μ {true} := by
  have h : μ s = ∫⁻ x, s.indicator (fun _ ↦ 1) x ∂μ := by
    rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_one]
  rw [h, lintegral_fintype, Fintype.sum_bool, add_comm]

private lemma bool_measure_ext_singleton {μ ν : Measure Bool}
    (h0 : μ {false} = ν {false}) (h1 : μ {true} = ν {true}) : μ = ν := by
  refine Measure.ext fun s _ ↦ ?_
  rw [bool_measure_apply μ s, bool_measure_apply ν s, h0, h1]

private lemma bool_indicator_mul {α : Type*} (u : Set α) (f : α → ℝ≥0∞) (x : α) :
    u.indicator f x = u.indicator (fun _ ↦ 1) x * f x := by
  classical
  by_cases hx : x ∈ u <;> simp [hx]

private lemma bool_posterior_singleton {κ : Kernel Bool Bool} {η : Kernel Bool Bool}
    [IsMarkovKernel κ] [IsMarkovKernel η] (π : Measure Bool) [IsProbabilityMeasure π]
    (hsingle : ∀ a b : Bool, (κ ∘ₘ π) {a} * η a {b} = π {b} * κ b {a}) :
    η =ᵐ[κ ∘ₘ π] κ†π := by
  refine ae_eq_posterior_of_compProd_eq ?_
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs]
  have h1 : (∫⁻ a in s, η a t ∂(κ ∘ₘ π)) =
      s.indicator (fun _ ↦ 1) false * (κ ∘ₘ π) {false} * η false t +
        s.indicator (fun _ ↦ 1) true * (κ ∘ₘ π) {true} * η true t := by
    rw [← lintegral_indicator hs, lintegral_fintype, Fintype.sum_bool, add_comm,
      bool_indicator_mul s _ false, bool_indicator_mul s _ true]
    ring
  have h2 : (∫⁻ b in t, κ b s ∂π) =
      t.indicator (fun _ ↦ 1) false * π {false} * κ false s +
        t.indicator (fun _ ↦ 1) true * π {true} * κ true s := by
    rw [← lintegral_indicator ht, lintegral_fintype, Fintype.sum_bool, add_comm,
      bool_indicator_mul t _ false, bool_indicator_mul t _ true]
    ring
  rw [h1, h2]
  simp_rw [bool_measure_apply (η _) t, bool_measure_apply (κ _) s, mul_add]
  have h00 := hsingle false false
  have h01 := hsingle false true
  have h10 := hsingle true false
  have h11 := hsingle true true
  calc _ = (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) false) *
        ((κ ∘ₘ π) {false} * η false {false}) +
      (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) true) *
        ((κ ∘ₘ π) {false} * η false {true}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) false) *
        ((κ ∘ₘ π) {true} * η true {false}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) true) *
        ((κ ∘ₘ π) {true} * η true {true}) := by ring
    _ = (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) false) *
        (π {false} * κ false {false}) +
      (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) true) *
        (π {true} * κ true {false}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) false) *
        (π {false} * κ false {true}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) true) *
        (π {true} * κ true {true}) := by rw [h00, h01, h10, h11]
    _ = _ := by ring

private lemma bool_ae_eq_eval {α : Type*} {μ : Measure Bool} {f g : Bool → α}
    (hae : f =ᵐ[μ] g) {b : Bool} (hb : μ {b} ≠ 0) : f b = g b := by
  by_contra hne
  exact hb (measure_mono_null (fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact hne) hae)

private lemma measure_comp_const_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) :
    Kernel.const α ν ∘ₘ μ = ν := by
  ext s hs
  simp

private lemma bool_two_dirac_apply (a b : ℝ) (c : Bool) :
    (ENNReal.ofReal a • Measure.dirac false + ENNReal.ofReal b • Measure.dirac true) {c} =
      if c then ENNReal.ofReal b else ENNReal.ofReal a := by
  cases c <;> simp

/-- **Non-locality counterexample** (`sections/agents_v5.tex:144-152`): on $\mathcal{X} = \{0, 1\}$,
full release $q_1(x) = \delta_x$ and constant release $q_2(x) = \delta_0$ have identical
conditional distributions at $x = 0$, yet distinct induced posteriors at $\eta = 0$ and strictly
different pointwise losses $L_A((\theta, 0), q_1) \neq L_A((\theta, 0), q_2)$ for every $\lambda$.
-/
theorem nonlocality_counterexample (lam : ℝ) :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π)
      (p : Kernel Bool Bool) (_ : IsMarkovKernel p)
      (q₁ q₂ : Kernel Bool Bool) (_ : IsMarkovKernel q₁) (_ : IsMarkovKernel q₂)
      (L_B : Bool → Bool → ℝ) (L_E : Bool → Bool → ℝ)
      (δ_B₁ δ_B₂ δ_E₁ δ_E₂ : Bool → Bool),
      q₁ false = q₂ false ∧
      dataPosterior p q₁ π false ≠ dataPosterior p q₂ π false ∧
      (∀ η, bobPostRisk L_B p q₁ π η (δ_B₁ η) = ⨅ d, bobPostRisk L_B p q₁ π η d) ∧
      (∀ η, bobPostRisk L_B p q₂ π η (δ_B₂ η) = ⨅ d, bobPostRisk L_B p q₂ π η d) ∧
      (∀ η, evePostRisk L_E p q₁ π η (δ_E₁ η) = ⨅ d, evePostRisk L_E p q₁ π η d) ∧
      (∀ η, evePostRisk L_E p q₂ π η (δ_E₂ η) = ⨅ d, evePostRisk L_E p q₂ π η d) ∧
      alicePointLoss L_B L_E q₁ δ_B₁ δ_E₁ lam false false ≠
        alicePointLoss L_B L_E q₂ δ_B₂ δ_E₂ lam false false := by
  let π : Measure Bool := ENNReal.ofReal (1 / 3) • Measure.dirac false +
    ENNReal.ofReal (2 / 3) • Measure.dirac true
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let mT : Measure Bool := ENNReal.ofReal (1 / 3) • Measure.dirac false +
    ENNReal.ofReal (2 / 3) • Measure.dirac true
  have hmT_prob : IsProbabilityMeasure mT := hπ_prob
  let p : Kernel Bool Bool := Kernel.boolKernel (Measure.dirac false) mT
  have hp_markov : IsMarkovKernel p := inferInstance
  let q₂ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
  let δ_B₁ : Bool → Bool := id
  let δ_B₂ : Bool → Bool := fun η ↦ binaryMajorityRule ((paramPosterior p q₂ π η).real {true})
  let δ_E₁ : Bool → Bool := id
  let δ_E₂ : Bool → Bool := fun η ↦ binaryMajorityRule ((dataPosterior p q₂ π η).real {true})
  have hq_eq : fullRelease Bool false = q₂ false := rfl
  have hpi_false : π {false} = ENNReal.ofReal (1 / 3) := by simp [π]
  have hpi_true : π {true} = ENNReal.ofReal (2 / 3) := by simp [π]
  have hp_false : p false = Measure.dirac false := rfl
  have hp_true : p true = mT := rfl
  have hm_comp : p ∘ₘ π = ENNReal.ofReal (5 / 9) • Measure.dirac false +
      ENNReal.ofReal (4 / 9) • Measure.dirac true := by
    refine bool_measure_ext_singleton ?_ ?_
    · rw [Measure.bind_apply (measurableSet_singleton false) p.aemeasurable,
        lintegral_fintype, Fintype.sum_bool, hp_true, hp_false,
        show mT {false} = ENNReal.ofReal (1 / 3) from hpi_false, hpi_true,
        Measure.dirac_apply_of_mem rfl, bool_two_dirac_apply]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [one_mul, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [Measure.bind_apply (measurableSet_singleton true) p.aemeasurable,
        lintegral_fintype, Fintype.sum_bool, hp_true, hp_false,
        show mT {true} = ENNReal.ofReal (2 / 3) from hpi_true, hpi_false,
        Measure.dirac_apply, bool_two_dirac_apply]
      simp only [↓reduceIte, Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
        zero_mul]
      rw [add_zero, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
  have hm_false : (p ∘ₘ π) {false} = ENNReal.ofReal (5 / 9) := by
    rw [hm_comp, bool_two_dirac_apply]; simp
  have hm_true : (p ∘ₘ π) {true} = ENNReal.ofReal (4 / 9) := by
    rw [hm_comp, bool_two_dirac_apply]; simp
  have hm_pos : ∀ x : Bool, (p ∘ₘ π) {x} ≠ 0 := by
    intro x; cases x
    · rw [hm_false]; positivity
    · rw [hm_true]; positivity
  have hpost_data_q1 : ∀ x : Bool, dataPosterior p (fullRelease Bool) π x = Measure.dirac x := by
    intro x
    have hae : (fullRelease Bool)†(p ∘ₘ π) =ᵐ[p ∘ₘ π] Kernel.id := posterior_id (p ∘ₘ π)
    exact bool_ae_eq_eval hae (hm_pos x)
  have hpost_data_q2 : dataPosterior p q₂ π false = p ∘ₘ π := by
    have hae : q₂†(p ∘ₘ π) =ᵐ[q₂ ∘ₘ (p ∘ₘ π)] Kernel.const Bool (p ∘ₘ π) := by
      refine (bool_posterior_singleton (p ∘ₘ π) fun a b ↦ ?_).symm
      rw [measure_comp_const_prob]
      cases a <;> cases b <;> simp [q₂]
    have hq2_comp : (q₂ ∘ₘ (p ∘ₘ π)) {false} ≠ 0 := by
      rw [measure_comp_const_prob]; simp
    exact bool_ae_eq_eval hae hq2_comp
  have hpost_ne : dataPosterior p (fullRelease Bool) π false ≠ dataPosterior p q₂ π false := by
    rw [hpost_data_q1 false, hpost_data_q2]
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) {true}
    simp [hm_true] at h1
    norm_num at h1
  let post_p : Kernel Bool Bool :=
    Kernel.boolKernel (ENNReal.ofReal (3 / 5) • Measure.dirac false +
      ENNReal.ofReal (2 / 5) • Measure.dirac true) (Measure.dirac true)
  have hpost_p_markov : IsMarkovKernel post_p := ⟨fun b ↦ by
    cases b
    · refine ⟨?_⟩
      simp only [post_p, Kernel.boolKernel_apply, Bool.false_eq_true, ↓reduceIte, add_apply,
        smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [post_p, Kernel.boolKernel_apply, ↓reduceIte]
      infer_instance⟩
  have hpost_false : post_p false = ENNReal.ofReal (3 / 5) • Measure.dirac false +
      ENNReal.ofReal (2 / 5) • Measure.dirac true := rfl
  have hpost_true : post_p true = Measure.dirac true := rfl
  have hpost_p_eq : ∀ x : Bool, (p†π) x = post_p x := by
    have hae : post_p =ᵐ[p ∘ₘ π] p†π := by
      refine bool_posterior_singleton π fun a b ↦ ?_
      cases a <;> cases b
      · rw [hm_false, hpi_false, hpost_false, bool_two_dirac_apply,
          hp_false, Measure.dirac_apply_of_mem rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · rw [hm_false, hpi_true, hpost_false, bool_two_dirac_apply, hp_true, hpi_false]
        simp only [↓reduceIte]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · rw [hm_true, hpi_false, hpost_true, hp_false, Measure.dirac_apply]
        simp
      · rw [hm_true, hpi_true, hpost_true, hp_true, hpi_true,
          Measure.dirac_apply_of_mem rfl, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    intro x
    exact (bool_ae_eq_eval hae (hm_pos x)).symm
  have hpost_param_q1 : ∀ η : Bool, paramPosterior p (fullRelease Bool) π η = post_p η := by
    intro η
    have hae := paramPosterior_ae_eq_comp p (fullRelease Bool) π
    have hη_pos : ((fullRelease Bool) ∘ₘ p ∘ₘ π) {η} ≠ 0 := by
      simpa [fullRelease_def] using hm_pos η
    have heq := bool_ae_eq_eval hae hη_pos
    rw [heq, Kernel.comp_apply, hpost_data_q1 η, Measure.dirac_bind (Kernel.measurable _),
      hpost_p_eq η]
  have hpost_param_q2 : paramPosterior p q₂ π false = π := by
    have hq2p : q₂ ∘ₖ p = Kernel.const Bool (Measure.dirac false) := by
      ext b s hs
      simp [q₂]
    have hcomp_eq : paramPosterior p q₂ π =ᵐ[(q₂ ∘ₖ p) ∘ₘ π] Kernel.const Bool π := by
      refine (bool_posterior_singleton π fun a b ↦ ?_).symm
      rw [hq2p, measure_comp_const_prob]
      cases a <;> cases b <;> simp [hpi_false, hpi_true]
    have hfalse_pos : ((q₂ ∘ₖ p) ∘ₘ π) {false} ≠ 0 := by
      rw [hq2p, measure_comp_const_prob]; simp
    exact bool_ae_eq_eval hcomp_eq hfalse_pos
  have hbob1 : ∀ η, bobPostRisk binaryZeroOneLoss p (fullRelease Bool) π η (δ_B₁ η) =
      ⨅ d, bobPostRisk binaryZeroOneLoss p (fullRelease Bool) π η d := by
    intro η
    refine le_antisymm (le_ciInf fun d ↦ ?_) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) _)
    simp only [bobPostRisk_def, hpost_param_q1 η]
    cases η
    · have hp_t : (post_p false).real {true} = 2 / 5 := by
        simp [post_p, measureReal_def]
        norm_num
      have hmin := binaryBayesRiskFun_le_integral_binaryZeroOneLoss (post_p false) d
      have hmaj := integral_binaryZeroOneLoss_majority (post_p false)
      have hmaj_eq : binaryMajorityRule ((post_p false).real {true}) = false := by
        rw [hp_t, binaryMajorityRule_def]; norm_num
      rw [hmaj_eq] at hmaj
      simpa [δ_B₁, hmaj] using hmin
    · simp [post_p, δ_B₁, binaryZeroOneLoss_nonneg]
  have hbob2 : ∀ η, bobPostRisk binaryZeroOneLoss p q₂ π η (δ_B₂ η) =
      ⨅ d, bobPostRisk binaryZeroOneLoss p q₂ π η d := by
    intro η
    refine le_antisymm (le_ciInf fun d ↦ ?_) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) _)
    simp only [bobPostRisk_def]
    have hmaj := integral_binaryZeroOneLoss_majority (paramPosterior p q₂ π η)
    have hmin := binaryBayesRiskFun_le_integral_binaryZeroOneLoss (paramPosterior p q₂ π η) d
    change ∫ s, binaryZeroOneLoss s (binaryMajorityRule ((paramPosterior p q₂ π η).real {true}))
      ∂(paramPosterior p q₂ π η) ≤ ∫ s, binaryZeroOneLoss s d ∂(paramPosterior p q₂ π η)
    exact hmaj.symm ▸ hmin
  have heve1 : ∀ η, evePostRisk binaryZeroOneLoss p (fullRelease Bool) π η (δ_E₁ η) =
      ⨅ d, evePostRisk binaryZeroOneLoss p (fullRelease Bool) π η d := by
    intro η
    refine le_antisymm (le_ciInf fun d ↦ ?_) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) _)
    simp only [evePostRisk_def, hpost_data_q1 η]
    simp [δ_E₁, binaryZeroOneLoss_nonneg]
  have heve2 : ∀ η, evePostRisk binaryZeroOneLoss p q₂ π η (δ_E₂ η) =
      ⨅ d, evePostRisk binaryZeroOneLoss p q₂ π η d := by
    intro η
    refine le_antisymm (le_ciInf fun d ↦ ?_) (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) _)
    simp only [evePostRisk_def]
    have hmaj := integral_binaryZeroOneLoss_majority (dataPosterior p q₂ π η)
    have hmin := binaryBayesRiskFun_le_integral_binaryZeroOneLoss (dataPosterior p q₂ π η) d
    change ∫ s, binaryZeroOneLoss s (binaryMajorityRule ((dataPosterior p q₂ π η).real {true}))
      ∂(dataPosterior p q₂ π η) ≤ ∫ s, binaryZeroOneLoss s d ∂(dataPosterior p q₂ π η)
    exact hmaj.symm ▸ hmin
  have hB2_false : δ_B₂ false = true := by
    have hpt : (paramPosterior p q₂ π false).real {true} = 2 / 3 := by
      rw [hpost_param_q2, measureReal_def, hpi_true, ENNReal.toReal_ofReal (by norm_num)]
    simp only [δ_B₂, hpt, binaryMajorityRule_def]
    norm_num
  have hE2_false : δ_E₂ false = false := by
    have hpt : (dataPosterior p q₂ π false).real {true} = 4 / 9 := by
      rw [hpost_data_q2, measureReal_def, hm_true, ENNReal.toReal_ofReal (by norm_num)]
    simp only [δ_E₂, hpt, binaryMajorityRule_def]
    norm_num
  have hloss_ne : alicePointLoss binaryZeroOneLoss binaryZeroOneLoss (fullRelease Bool) δ_B₁ δ_E₁
      lam false false ≠
      alicePointLoss binaryZeroOneLoss binaryZeroOneLoss q₂ δ_B₂ δ_E₂ lam false false := by
    have hL1 : alicePointLoss binaryZeroOneLoss binaryZeroOneLoss (fullRelease Bool) δ_B₁ δ_E₁
        lam false false = 0 := by
      simp [alicePointLoss_def, δ_B₁, δ_E₁, binaryZeroOneLoss_def]
    have hL2 : alicePointLoss binaryZeroOneLoss binaryZeroOneLoss q₂ δ_B₂ δ_E₂
        lam false false = 1 := by
      simp [alicePointLoss_def, q₂, hB2_false, hE2_false, binaryZeroOneLoss_def]
    rw [hL1, hL2]
    norm_num
  exact ⟨π, hπ_prob, p, hp_markov, fullRelease Bool, q₂, inferInstance, inferInstance,
    binaryZeroOneLoss, binaryZeroOneLoss, δ_B₁, δ_B₂, δ_E₁, δ_E₂,
    hq_eq, hpost_ne, hbob1, hbob2, heve1, heve2, hloss_ne⟩

end StructuralTheorems

/-! ### Differential Privacy Comparison -/

section Comparison

variable {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]

/-- Approximate $(\epsilon, \delta)$-differential privacy (`sections/introduction_v6.tex:47-51`). -/
def SatisfiesApproxDP (Neighbor : X → X → Prop) (q : Kernel X H) (eps delta : ℝ) : Prop :=
  ∀ ⦃x x' : X⦄, Neighbor x x' → ∀ ⦃A : Set H⦄, MeasurableSet A →
    q x A ≤ ENNReal.ofReal (Real.exp eps) * q x' A + ENNReal.ofReal delta

lemma satisfiesApproxDP_iff {Neighbor : X → X → Prop} {q : Kernel X H} {eps delta : ℝ} :
    SatisfiesApproxDP Neighbor q eps delta ↔
      ∀ ⦃x x' : X⦄, Neighbor x x' → ∀ ⦃A : Set H⦄, MeasurableSet A →
        q x A ≤ ENNReal.ofReal (Real.exp eps) * q x' A + ENNReal.ofReal delta := by
  rfl

/-- Pure $\epsilon$-differential privacy (`sections/introduction_v6.tex:47-51`). -/
def SatisfiesEpsilonDP (Neighbor : X → X → Prop) (q : Kernel X H) (eps : ℝ) : Prop :=
  SatisfiesApproxDP Neighbor q eps 0

lemma satisfiesEpsilonDP_iff {Neighbor : X → X → Prop} {q : Kernel X H} {eps : ℝ} :
    SatisfiesEpsilonDP Neighbor q eps ↔
      ∀ ⦃x x' : X⦄, Neighbor x x' → ∀ ⦃A : Set H⦄, MeasurableSet A →
        q x A ≤ ENNReal.ofReal (Real.exp eps) * q x' A := by
  simp [SatisfiesEpsilonDP, SatisfiesApproxDP]

end Comparison

end Papers.arxiv_2603_04199
