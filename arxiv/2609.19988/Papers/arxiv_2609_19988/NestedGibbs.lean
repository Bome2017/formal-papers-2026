module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_19988.LogLinear

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Nested Gibbs Measures and Log-Linear Equivalence (`arXiv:2609.19988v1`)

Formalization of Section 3.3 (`\label{DefNestedGibbsMeasures}` through
`\label{CorollaryApril16at15h20in2026Antibes}`: nested Gibbs probability measures, explicit
Radon–Nikodym representation via `Papers.arxiv_2609_19988.effectiveObjective`, zero relative
entropy gap, variational characterizations relative to both the inner Gibbs reference $P_1$ and the
outer reference $Q_1$, sharp global conditional extension on $X \times X$ with a Gaussian
counterexample to unguarded global conditioning, and equivalence with $(1, 1, Q_1, Q_2,
Q_1)$-normalized log-linear combinations) of Bermudez, Perlaza, and Esnaola
(`arXiv:2609.19988v1`).

## Main declarations

- **Nested Gibbs probability measures**:
  - `Papers.arxiv_2609_19988.IsNestedGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isNestedGibbsProbMeasure_def`,
    `Papers.arxiv_2609_19988.isNestedGibbsProbMeasure_iff`,
    `Papers.arxiv_2609_19988.IsNestedGibbsProbMeasure.of_isGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.not_isNestedGibbsProbMeasure_volume`: predicate characterizing
    when an $(h, Q_1, \lambda)$-Gibbs probability measure has a Gibbs probability reference $Q_1$,
    together with projections, arbitrary outer-index constructor, and non-example on Lebesgue
    `volume`.
  - `Papers.arxiv_2609_19988.nestedGibbsMeasure`,
    `Papers.arxiv_2609_19988.nestedGibbsMeasure_def`,
    `Papers.arxiv_2609_19988.nestedGibbsMeasure_eq_gibbsMeasure`: canonical nested Gibbs measure
    construction.
- **Effective Gibbs representation, densities, support, and zero relative entropy**:
  - `Papers.arxiv_2609_19988.integrable_exp_nested_iff_effectiveObjective`,
    `Papers.arxiv_2609_19988.integrable_exp_effectiveObjective_of_nested`,
    `Papers.arxiv_2609_19988.nestedGibbsMeasure_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.gibbsMeasure_nested_eq`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_nested`,
    `Papers.arxiv_2609_19988.rnDeriv_nested_eq`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_nested_eq`,
    `Papers.arxiv_2609_19988.klDiv_nested_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.support_nested_eq`: automatic $Q_1$-exponential integrability of
    `effectiveObjective`, identification with
    `gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))`,
    Radon–Nikodym and support formulas, and vanishing relative entropy.
- **Variational characterizations**:
  - `Papers.arxiv_2609_19988.absolutelyContinuous_iff_of_isGibbsProbMeasure`: mutual absolute
    continuity equivalence $(P \ll P_1) \leftrightarrow (P \ll Q_1)$ for an
    $(h_1, Q_1, \lambda_1)$-Gibbs measure $P_1$.
  - `Papers.arxiv_2609_19988.isGibbsMinimizer_nested_inner`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_toReal_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_eq_nested_inner`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_nested_inner`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_toReal_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff_eq_nested_inner`,
    `Papers.arxiv_2609_19988.integral_add_mul_klDiv_eq_iff_eq_nested_inner`,
    `Papers.arxiv_2609_19988.integral_add_mul_toReal_klDiv_eq_iff_eq_nested_inner`: inner
    variational characterizations relative to $P_1$ over $\{P \in \triangle_{Q_1}(Y)\}$ for both
    $\lambda_2 > 0$ and $\lambda_2 < 0$.
  - `Papers.arxiv_2609_19988.variationalFreeEnergy_nested`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_nested`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_eq_nested`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_nested`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_nested`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_toReal_klDiv_nested`,
    `Papers.arxiv_2609_19988.integral_add_klDiv_eq_iff_eq_nested`,
    `Papers.arxiv_2609_19988.integral_add_toReal_klDiv_eq_iff_eq_nested`: outer effective
    variational characterizations relative to $Q_1$.
- **Sharp global conditional extension and counterexample**:
  - `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_nested`: sharp global conditional Gibbs
    representation on $X \times X$ via `Papers.arxiv_2609_19988.gibbsCondProbKernel` under
    global nested exponential integrability.
  - `Papers.arxiv_2609_19988.counterexample_theorem3_global_conditional_fails`: Gaussian witness
    on $\mathbb{R}$ showing that global $P_1$ and a global $x_1 = 0$ slice kernel do not suffice
    for a global $(\hat{h}_{1,1}, Q_1, 1)$-Gibbs conditional probability measure.
- **Equivalence with $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations and real witness**:
  - `Papers.arxiv_2609_19988.logLinearPartition_one_one_pos_iff_integrable_nested`,
    `Papers.arxiv_2609_19988.logLinearCombination_one_one_eq_nested`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombination_one_one_eq_nested`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_logLinearCombination_one_one_eq_nested`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombination_one_one_nested_eq_zero`,
    `Papers.arxiv_2609_19988.eq_and_klDiv_eq_zero_of_isLogLinearCombination_nested`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_one_one_iff_isGibbsProbMeasure_nested`,
    `Papers.arxiv_2609_19988.exists_nestedGibbs_real_witness`: equivalence with log-linear
    combinations and concrete intended-domain witness on $\mathbb{R}$.

## Source correspondence

- Section 3.3 in `ArXiv_BERMUDEZ_ITW2026.tex`:
  - Definition 4 (`\label{DefNestedGibbsMeasures}`, lines 394–397) and the nested Gibbs formula
    `\label{EqApril15at18h06in2026Sophia}` (lines 399–405):
    `Papers.arxiv_2609_19988.IsNestedGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.nestedGibbsMeasure`.
  - Theorem 3 (`\label{TheoremApril16at15h22in2026Antibes}`, lines 411–438):
    `Papers.arxiv_2609_19988.integrable_exp_nested_iff_effectiveObjective`,
    `Papers.arxiv_2609_19988.integrable_exp_effectiveObjective_of_nested`,
    `Papers.arxiv_2609_19988.nestedGibbsMeasure_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.gibbsMeasure_nested_eq`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_nested`,
    `Papers.arxiv_2609_19988.rnDeriv_nested_eq`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_nested_eq`,
    `Papers.arxiv_2609_19988.klDiv_nested_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.support_nested_eq`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_nested`.
  - Variational characterizations (`\label{EqApril22at15h33in2026Nice}`, lines 450–465):
    `Papers.arxiv_2609_19988.isGibbsMinimizer_nested_inner`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_nested_inner`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_klDiv_nested_inner`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_nested`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_nested`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_nested`.
  - Corollary 1 (`\label{CorollaryApril16at15h20in2026Antibes}`,
    lines 468–501):
    `Papers.arxiv_2609_19988.logLinearPartition_one_one_pos_iff_integrable_nested`,
    `Papers.arxiv_2609_19988.logLinearCombination_one_one_eq_nested`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombination_one_one_eq_nested`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombination_one_one_nested_eq_zero`,
    `Papers.arxiv_2609_19988.eq_and_klDiv_eq_zero_of_isLogLinearCombination_nested`.

## Formalization Notes

A pointwise-vs-global statement discrepancy appears on line 426 of
`ArXiv_BERMUDEZ_ITW2026.tex`:

- **Pointwise vs. global conditional extension**: Line 426 characterizes the effective Gibbs
  measure in `\label{EqMarch18at9h48in2026Sophia}` (lines 421–425) as arising from an
  $(\hat{h}_{1/\lambda_1, 1/\lambda_2}, Q_1, 1)$-Gibbs conditional probability measure in
  $\triangle(\mathcal{Y} \mid \mathcal{X} \times \mathcal{X})$.
  Under Definition 1, a global conditional Gibbs probability measure
  on $\mathcal{X} \times \mathcal{X}$ requires combined exponential integrability
  $\int \exp(-\hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), y))\,\mathrm{d}Q_1(y) < +\infty$
  for every $(x_1, x_2) \in \mathcal{X} \times \mathcal{X}$ (equivalently, $\exp(-\lambda_2^{-1}
  h_2(x_2, \cdot))$ must be $P^{(h_1, Q_1, \lambda_1)}_{Y_1 \mid X_1 = x_1}$-integrable for
  every $(x_1, x_2)$). Even when the first conditional kernel $P_1 \in \triangle(\mathcal{Y} \mid
  \mathcal{X})$ is a global Gibbs conditional probability measure and the $x_1 = 0$ nested slice
  kernel is also a global Gibbs conditional probability measure, combined exponential integrability
  can fail elsewhere on $\mathcal{X} \times \mathcal{X}$;
  `Papers.arxiv_2609_19988.counterexample_theorem3_global_conditional_fails` constructs an
  explicit Gaussian witness on $\mathbb{R}$ where $Q_1 = \mathcal{N}(0, 1)$, $P_1$ is a global
  $(h, Q_1, 1)$-Gibbs conditional probability measure, and the $x_1 = 0$ slice yields a global
  $(h, P_1(0), 1)$-Gibbs conditional probability measure, yet no global
  $(\hat{h}_{1, 1}, Q_1, 1)$-Gibbs conditional probability measure exists on
  $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

/-! ### Definition and canonical construction of nested Gibbs probability measures -/

section NestedGibbsDef

variable {X Y : Type*} [MeasurableSpace Y]

/-- An $(h, Q_1, \lambda)$-Gibbs probability measure $P$ at $x \in X$ is a **nested Gibbs
probability measure** if its reference measure $Q_1$ is itself a Gibbs probability measure on $Y$
for some objective, reference measure, and regularization factor. -/
def IsNestedGibbsProbMeasure (h : X × Y → ℝ) (Q₁ : Measure Y) (lam : ℝ) (x : X)
    (P : Measure Y) : Prop :=
  IsGibbsProbMeasure h Q₁ lam x P ∧
    ∃ (h₀ : Unit × Y → ℝ) (Q₀ : Measure Y) (lam₀ : ℝ), IsGibbsProbMeasure h₀ Q₀ lam₀ () Q₁

/-- Defining characterization of `Papers.arxiv_2609_19988.IsNestedGibbsProbMeasure`. -/
theorem isNestedGibbsProbMeasure_def (h : X × Y → ℝ) (Q₁ : Measure Y) (lam : ℝ) (x : X)
    (P : Measure Y) :
    IsNestedGibbsProbMeasure h Q₁ lam x P ↔
      IsGibbsProbMeasure h Q₁ lam x P ∧
        ∃ (h₀ : Unit × Y → ℝ) (Q₀ : Measure Y) (lam₀ : ℝ), IsGibbsProbMeasure h₀ Q₀ lam₀ () Q₁ :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsNestedGibbsProbMeasure`. -/
@[simp, grind =]
theorem isNestedGibbsProbMeasure_iff {h : X × Y → ℝ} {Q₁ : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} :
    IsNestedGibbsProbMeasure h Q₁ lam x P ↔
      IsGibbsProbMeasure h Q₁ lam x P ∧
        ∃ (h₀ : Unit × Y → ℝ) (Q₀ : Measure Y) (lam₀ : ℝ), IsGibbsProbMeasure h₀ Q₀ lam₀ () Q₁ :=
  Iff.rfl

/-- Every nested Gibbs probability measure is an $(h, Q_1, \lambda)$-Gibbs probability measure. -/
theorem IsNestedGibbsProbMeasure.isGibbsProbMeasure {h : X × Y → ℝ} {Q₁ : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsNestedGibbsProbMeasure h Q₁ lam x P) :
    IsGibbsProbMeasure h Q₁ lam x P :=
  hP.1

/-- The reference measure $Q_1$ of a nested Gibbs probability measure is a Gibbs probability
measure. -/
theorem IsNestedGibbsProbMeasure.exists_isGibbsProbMeasure_ref {h : X × Y → ℝ} {Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsNestedGibbsProbMeasure h Q₁ lam x P) :
    ∃ (h₀ : Unit × Y → ℝ) (Q₀ : Measure Y) (lam₀ : ℝ), IsGibbsProbMeasure h₀ Q₀ lam₀ () Q₁ :=
  hP.2

/-- Every nested Gibbs probability measure is a probability measure. -/
theorem IsNestedGibbsProbMeasure.isProbabilityMeasure {h : X × Y → ℝ} {Q₁ : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsNestedGibbsProbMeasure h Q₁ lam x P) :
    IsProbabilityMeasure P :=
  hP.isGibbsProbMeasure.isProbabilityMeasure

/-- The reference measure $Q_1$ of a nested Gibbs probability measure is a probability measure. -/
theorem IsNestedGibbsProbMeasure.isProbabilityMeasure_ref {h : X × Y → ℝ} {Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsNestedGibbsProbMeasure h Q₁ lam x P) :
    IsProbabilityMeasure Q₁ := by
  obtain ⟨_, _, _, hQ₁⟩ := hP.exists_isGibbsProbMeasure_ref
  exact hQ₁.isProbabilityMeasure

/-- Constructor for `IsNestedGibbsProbMeasure` from an $(h_0, Q_0, \lambda_0)$-Gibbs probability
measure $Q_1$ indexed by an arbitrary outer index type $X_0$. -/
theorem IsNestedGibbsProbMeasure.of_isGibbsProbMeasure {X₀ : Type*} {h : X × Y → ℝ}
    {Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y} {h₀ : X₀ × Y → ℝ} {Q₀ : Measure Y}
    {lam₀ : ℝ} {x₀ : X₀} (hP : IsGibbsProbMeasure h Q₁ lam x P)
    (hQ₁ : IsGibbsProbMeasure h₀ Q₀ lam₀ x₀ Q₁) :
    IsNestedGibbsProbMeasure h Q₁ lam x P := by
  refine ⟨hP, (fun p ↦ h₀ (x₀, p.2)), Q₀, lam₀, ?_⟩
  rw [isGibbsProbMeasure_iff]
  exact isGibbsProbMeasure_iff.mp hQ₁

/-- Negative check on `ℝ`: no Gibbs probability measure relative to Lebesgue `volume` is a nested
Gibbs probability measure, because `volume` is infinite rather than a probability measure. -/
theorem not_isNestedGibbsProbMeasure_volume (h : X × ℝ → ℝ) (lam : ℝ) (x : X) (P : Measure ℝ) :
    ¬ IsNestedGibbsProbMeasure h volume lam x P := by
  intro hP
  have : IsProbabilityMeasure (volume : Measure ℝ) := hP.isProbabilityMeasure_ref
  have h1 : (volume : Measure ℝ) Set.univ = 1 := measure_univ
  rw [Real.volume_univ] at h1
  exact ENNReal.top_ne_one h1

/-- Canonical **nested Gibbs measure** obtained by using the $(h_1, Q_1, \lambda_1)$-Gibbs measure
at $x_1$ as the reference measure for the $(h_2, \cdot, \lambda_2)$-Gibbs measure at $x_2$. -/
noncomputable def nestedGibbsMeasure (h₁ h₂ : X × Y → ℝ) (Q₁ : Measure Y) (lam₁ lam₂ : ℝ)
    (x₁ x₂ : X) : Measure Y :=
  gibbsMeasure (gibbsMeasure Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y))) lam₂⁻¹ (fun y ↦ h₂ (x₂, y))

/-- Defining formula for `Papers.arxiv_2609_19988.nestedGibbsMeasure`. -/
theorem nestedGibbsMeasure_def (h₁ h₂ : X × Y → ℝ) (Q₁ : Measure Y) (lam₁ lam₂ : ℝ)
    (x₁ x₂ : X) :
    nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂ =
      gibbsMeasure (gibbsMeasure Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y))) lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) :=
  rfl

/-- Every canonical nested Gibbs measure is a finite measure. -/
instance instIsFiniteMeasureNestedGibbsMeasure (h₁ h₂ : X × Y → ℝ) (Q₁ : Measure Y)
    (lam₁ lam₂ : ℝ) (x₁ x₂ : X) :
    IsFiniteMeasure (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂) := by
  rw [nestedGibbsMeasure_def]
  infer_instance

/-- Given an $(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ at $x_1$, the canonical nested
Gibbs measure coincides with tilting $P_1$ by $h_2(x_2, \cdot)$ at inverse temperature
$\lambda_2^{-1}$. -/
theorem nestedGibbsMeasure_eq_gibbsMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) :
    nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂ =
      gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) := by
  rw [nestedGibbsMeasure_def, hP₁.eq_gibbsMeasure]

end NestedGibbsDef

/-! ### Effective Gibbs representation, densities, support, and relative entropy -/

section NestedGibbsTheorem

variable {X Y : Type*} [MeasurableSpace Y]

private lemma integrable_exp_one_mul_div {Q : Measure Y} {lam : ℝ} {f : Y → ℝ}
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * f y))) Q) :
    Integrable (fun y ↦ Real.exp (-(1 * ((1 / lam) * f y)))) Q := by
  simpa only [one_mul, one_div] using hZ

/-- **Nested exponential integrability equivalence**: given an $(h_1, Q_1, \lambda_1)$-Gibbs
probability measure $P_1$ at $x_1$, $\exp(-\lambda_2^{-1} h_2(x_2, \cdot))$ is $P_1$-integrable
if and only if the combined Boltzmann factor for $\hat{h}_{1/\lambda_1, 1/\lambda_2}$ is
$Q_1$-integrable. -/
theorem integrable_exp_nested_iff_effectiveObjective {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) :
    Integrable (fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (x₂, y)))) P₁ ↔
      Integrable
        (fun y ↦ Real.exp
          (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)))) Q₁ := by
  have hZ₁ : Integrable (fun y ↦ Real.exp (-(1 * ((1 / lam₁) * h₁ (x₁, y))))) Q₁ :=
    integrable_exp_one_mul_div hP₁.integrable_exp
  have hP₁_eq : P₁ = gibbsMeasure Q₁ 1 (fun y ↦ (1 / lam₁) * h₁ (x₁, y)) := by
    rw [hP₁.eq_gibbsMeasure, ← gibbsMeasure_smul_temp]
    simp only [mul_one, one_div]
  have h_iff := integrable_exp_gibbsMeasure_iff hZ₁
    (H₂ := fun y ↦ (1 / lam₂) * h₂ (x₂, y))
  rw [← hP₁_eq] at h_iff
  have h_lhs : (fun y ↦ Real.exp (-(1 * ((1 / lam₂) * h₂ (x₂, y))))) =
      fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (x₂, y))) := by
    ext y
    rw [one_mul, one_div]
  have h_rhs :
      (fun y ↦ Real.exp (-(1 * (((fun y ↦ (1 / lam₁) * h₁ (x₁, y)) +
        (fun y ↦ (1 / lam₂) * h₂ (x₂, y))) y)))) =
      fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) := by
    ext y
    simp only [Pi.add_apply, effectiveObjective_apply, inv_one, one_mul]
  rwa [h_lhs, h_rhs] at h_iff

/-- Given an $(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ at $x_1$ and a nested
$(h_2, P_1, \lambda_2)$-Gibbs probability measure $P_2$ at $x_2$, the combined Boltzmann factor for
$\hat{h}_{1/\lambda_1, 1/\lambda_2}$ is automatically $Q_1$-integrable. -/
theorem integrable_exp_effectiveObjective_of_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)))) Q₁ :=
  (integrable_exp_nested_iff_effectiveObjective hP₁).mp hP₂.integrable_exp

/-- Whenever $\exp(-\lambda_1^{-1} h_1(x_1, \cdot))$ is $Q_1$-integrable, the canonical nested
Gibbs measure equals `gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂)
((x₁, x₂), y))` unconditionally. -/
theorem nestedGibbsMeasure_gibbsProbMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X}
    (hZ₁ : Integrable (fun y ↦ Real.exp (-(lam₁⁻¹ * h₁ (x₁, y)))) Q₁) :
    nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂ =
      gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) := by
  have hZ₁' : Integrable (fun y ↦ Real.exp (-(1 * ((1 / lam₁) * h₁ (x₁, y))))) Q₁ :=
    integrable_exp_one_mul_div hZ₁
  rw [nestedGibbsMeasure_def]
  have h1 : gibbsMeasure Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y)) =
      gibbsMeasure Q₁ 1 (fun y ↦ (1 / lam₁) * h₁ (x₁, y)) := by
    simpa only [mul_one, one_div] using
      gibbsMeasure_smul_temp Q₁ (1 / lam₁) 1 (fun y ↦ h₁ (x₁, y))
  have h2 : gibbsMeasure (gibbsMeasure Q₁ 1 (fun y ↦ (1 / lam₁) * h₁ (x₁, y))) lam₂⁻¹
        (fun y ↦ h₂ (x₂, y)) =
      gibbsMeasure (gibbsMeasure Q₁ 1 (fun y ↦ (1 / lam₁) * h₁ (x₁, y))) 1
        (fun y ↦ (1 / lam₂) * h₂ (x₂, y)) := by
    simpa only [mul_one, one_div] using
      gibbsMeasure_smul_temp (gibbsMeasure Q₁ 1 (fun y ↦ (1 / lam₁) * h₁ (x₁, y)))
        (1 / lam₂) 1 (fun y ↦ h₂ (x₂, y))
  have h_eff : (fun y ↦ (1 / lam₁) * h₁ (x₁, y)) + (fun y ↦ (1 / lam₂) * h₂ (x₂, y)) =
      fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) := by
    ext y
    simp only [Pi.add_apply, effectiveObjective_apply]
  rw [h1, h2, gibbsMeasure_gibbsMeasure hZ₁', h_eff]

/-- For any $(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ at $x_1$, tilting $P_1$ by
$h_2(x_2, \cdot)$ at inverse temperature $\lambda_2^{-1}$ yields
`gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))`. -/
theorem gibbsMeasure_nested_eq {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) :
    gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) =
      gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) := by
  rw [← nestedGibbsMeasure_eq_gibbsMeasure hP₁,
    nestedGibbsMeasure_gibbsProbMeasure hP₁.integrable_exp]

/-- Any nested $(h_2, P_1, \lambda_2)$-Gibbs probability measure $P_2$ equals both
`nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂` and the effective Gibbs measure
`gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))`. -/
theorem IsGibbsProbMeasure.eq_gibbsMeasure_effectiveObjective {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) :
    P₂ = gibbsMeasure Q₁ 1
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) :=
  hP₂.eq_gibbsMeasure.trans (gibbsMeasure_nested_eq hP₁)

/-- Any nested $(h_2, P_1, \lambda_2)$-Gibbs probability measure $P_2$ equals the canonical
`nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂`. -/
theorem IsGibbsProbMeasure.eq_nestedGibbsMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) :
    P₂ = nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂ :=
  hP₂.eq_gibbsMeasure.trans (nestedGibbsMeasure_eq_gibbsMeasure hP₁).symm

/-- **Gibbs representation of nested Gibbs measures**: given an
$(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ at $x_1$ and an
$(h_2, P_1, \lambda_2)$-Gibbs probability measure $P_2$ at $x_2$, $P_2$ is both an
$(\hat{h}_{1/\lambda_1, 1/\lambda_2}, Q_1, 1)$-Gibbs probability measure at $(x_1, x_2)$ and a
nested Gibbs probability measure (`IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂`). -/
theorem isGibbsProbMeasure_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂)) Q₁ 1 (x₁, x₂) P₂ ∧
      IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂ := by
  have : NeZero Q₁ := hP₁.neZero
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  refine ⟨?_, IsNestedGibbsProbMeasure.of_isGibbsProbMeasure hP₂ hP₁⟩
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁]
  simpa only [inv_one] using isGibbsProbMeasure_gibbsMeasure one_ne_zero hZ

/-- Canonical `nestedGibbsMeasure` satisfies both Gibbs predicates when $\lambda_2 \neq 0$ and
$\exp(-\lambda_2^{-1} h_2(x_2, \cdot))$ is $P_1$-integrable. -/
theorem isGibbsProbMeasure_nestedGibbsMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hlam₂ : lam₂ ≠ 0)
    (hZ₂ : Integrable (fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (x₂, y)))) P₁) :
    IsGibbsProbMeasure (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂)) Q₁ 1 (x₁, x₂)
        (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂) ∧
      IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂) := by
  have : NeZero P₁ := ⟨hP₁.isProbabilityMeasure.neZero.out⟩
  have hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂) := by
    rw [nestedGibbsMeasure_eq_gibbsMeasure hP₁]
    exact isGibbsProbMeasure_gibbsMeasure hlam₂ hZ₂
  exact isGibbsProbMeasure_nested hP₁ hP₂

/-- **Radon–Nikodym derivative of a nested Gibbs measure**: for $P_1$ an
$(h_1, Q_1, \lambda_1)$-Gibbs probability measure at $x_1$ and $P_2$ an
$(h_2, P_1, \lambda_2)$-Gibbs probability measure at $x_2$, $\frac{\mathrm{d}P_2}{\mathrm{d}Q_1}$
equals the normalized effective Boltzmann weight $Q_1$-almost everywhere. -/
theorem rnDeriv_nested_eq {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X}
    {P₁ P₂ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    P₂.rnDeriv Q₁ =ᵐ[Q₁]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) /
          gibbsPartition Q₁ 1
            (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) := by
  simpa only [inv_one] using (isGibbsProbMeasure_nested hP₁ hP₂).1.rnDeriv_ae_eq

/-- Explicit exponential-integral quotient form for the Radon–Nikodym derivative of a nested
Gibbs measure. -/
theorem rnDeriv_nested_eq_exp {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X}
    {P₁ P₂ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    P₂.rnDeriv Q₁ =ᵐ[Q₁]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-(1 / lam₁) * h₁ (x₁, y) - (1 / lam₂) * h₂ (x₂, y)) /
          ∫ y', Real.exp (-(1 / lam₁) * h₁ (x₁, y') - (1 / lam₂) * h₂ (x₂, y')) ∂Q₁) := by
  filter_upwards [rnDeriv_nested_eq hP₁ hP₂] with y hy
  rw [hy, gibbsPartition_def]
  have h_eq : (fun y' ↦ Real.exp
      (-(1 * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y')))) =
      fun y' ↦ Real.exp (-(1 / lam₁) * h₁ (x₁, y') - (1 / lam₂) * h₂ (x₂, y')) := by
    ext y'
    simp only [effectiveObjective_apply, one_mul]
    congr 1
    ring
  rw [h_eq]
  congr 2
  have hy_eq := congrFun h_eq y
  simpa only [inv_one] using hy_eq

/-- On a hereditarily Lindelöf space, the Radon–Nikodym formula for a nested Gibbs probability
measure holds $Q_1$-almost everywhere on `Q₁.support`. -/
theorem ae_support_rnDeriv_nested_eq [TopologicalSpace Y] [HereditarilyLindelofSpace Y]
    {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    ∀ᵐ y ∂Q₁, y ∈ Q₁.support →
      P₂.rnDeriv Q₁ y = ENNReal.ofReal
        (Real.exp (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) /
          gibbsPartition Q₁ 1
            (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) :=
  ae_support_iff_ae.mpr (rnDeriv_nested_eq hP₁ hP₂)

/-- The relative entropy between a nested Gibbs probability measure $P_2$ and the effective
$(\hat{h}_{1/\lambda_1, 1/\lambda_2}, Q_1, 1)$-Gibbs measure vanishes. -/
theorem klDiv_nested_gibbsMeasure_eq_zero {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    InformationTheory.klDiv P₂
      (gibbsMeasure Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) = 0 := by
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  rw [← hP₂.eq_gibbsMeasure_effectiveObjective hP₁]
  exact InformationTheory.klDiv_self P₂

/-- Topological support preservation for nested Gibbs probability measures:
`P₂.support = Q₁.support`. -/
theorem support_nested_eq [TopologicalSpace Y] {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) :
    P₂.support = Q₁.support :=
  hP₂.support_eq.trans hP₁.support_eq

end NestedGibbsTheorem

/-! ### Variational characterizations relative to $P_1$ and $Q_1$ -/

section NestedVariational

variable {X Y : Type*} [MeasurableSpace Y]

/-- Mutual absolute continuity with respect to an $(h_1, Q_1, \lambda_1)$-Gibbs probability
measure $P_1$: for any measure $P$ on $Y$, $P \ll P_1 \iff P \ll Q_1$. -/
theorem absolutelyContinuous_iff_of_isGibbsProbMeasure {h₁ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ : ℝ} {x₁ : X} {P₁ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (P : Measure Y) :
    P ≪ P₁ ↔ P ≪ Q₁ := by
  have hQ₁P₁ : Q₁ ≪ P₁ := by
    rw [hP₁.eq_gibbsMeasure]
    exact absolutelyContinuous_gibbsMeasure hP₁.integrable_exp
  exact ⟨fun h ↦ h.trans hP₁.absolutelyContinuous, fun h ↦ h.trans hQ₁P₁⟩

private lemma setOf_ac_eq_of_isGibbsProbMeasure {h₁ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ : ℝ} {x₁ : X} {P₁ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (H : Y → ℝ) :
    {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable H P} =
      {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ P₁ ∧ Integrable H P} := by
  ext P
  simp only [Set.mem_ofPred_eq, absolutelyContinuous_iff_of_isGibbsProbMeasure hP₁]

private lemma setOf_ac_klDiv_eq_of_isGibbsProbMeasure {h₁ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ : ℝ} {x₁ : X} {P₁ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (H : Y → ℝ) :
    {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable H P ∧
        InformationTheory.klDiv P P₁ ≠ ∞} =
      {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ P₁ ∧ Integrable H P ∧
        InformationTheory.klDiv P P₁ ≠ ∞} := by
  ext P
  simp only [Set.mem_ofPred_eq, absolutelyContinuous_iff_of_isGibbsProbMeasure hP₁]

private lemma integral_add_mul_klDiv_nested_inner_eq {h₂ : X × Y → ℝ} {P₁ P₂ : Measure Y}
    {lam₂ : ℝ} {x₂ : X} [IsProbabilityMeasure P₁]
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    ((∫ y, h₂ (x₂, y) ∂P₂ : ℝ) : EReal) +
        (lam₂ : EReal) * (InformationTheory.klDiv P₂ P₁ : EReal) =
      (helmholtzFreeEnergy P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) : EReal) := by
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  rw [← variationalFreeEnergy_inv_eq_integral_add_klDiv lam₂ hH, hP₂.eq_gibbsMeasure]
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  rcases lt_or_gt_of_ne hP₂.lam_ne_zero with hneg | hpos
  · exact variationalFreeEnergy_gibbsMeasure_of_neg (inv_lt_zero.mpr hneg) hP₂.integrable_exp hHg
  · exact variationalFreeEnergy_gibbsMeasure (inv_pos.mpr hpos) hP₂.integrable_exp hHg

private lemma integral_add_mul_toReal_klDiv_nested_inner_eq {h₂ : X × Y → ℝ} {P₁ P₂ : Measure Y}
    {lam₂ : ℝ} {x₂ : X} [IsProbabilityMeasure P₁]
    (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    ∫ y, h₂ (x₂, y) ∂P₂ + lam₂ * (InformationTheory.klDiv P₂ P₁).toReal =
      helmholtzFreeEnergy P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) := by
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  have hkl : InformationTheory.klDiv P₂ P₁ ≠ ∞ := by
    rw [hP₂.eq_gibbsMeasure]
    exact klDiv_gibbsMeasure_ref_ne_top hP₂.integrable_exp hHg
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hP₂.lam_ne_zero
    hP₂.integrable_exp hH hkl
  rwa [← hP₂.eq_gibbsMeasure, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_eq_zero] at hgap

/-! #### Inner variational characterization relative to $P_1$ -/

/-- When $\lambda_2 > 0$ and $h_2(x_2, \cdot)$ is $P_2$-integrable, any nested Gibbs probability
measure $P_2$ relative to $P_1$ is a Gibbs free-energy minimizer relative to $P_1$. -/
theorem isGibbsMinimizer_nested_inner {h₂ : X × Y → ℝ} {P₁ P₂ : Measure Y} {lam₂ : ℝ} {x₂ : X}
    (hP₂ : IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hlam₂ : 0 < lam₂)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGibbsMinimizer P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) P₂ :=
  hP₂.isGibbsProbMeasure.isGibbsMinimizer hlam₂ hH

/-- Uniqueness of the inner Gibbs minimizer relative to $P_1$ for $\lambda_2 > 0$. -/
theorem isGibbsMinimizer_iff_eq_nested_inner {h₂ : X × Y → ℝ} {P₁ P₂ P : Measure Y} {lam₂ : ℝ}
    {x₂ : X} (hP₂ : IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hlam₂ : 0 < lam₂)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGibbsMinimizer P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) P ↔ P = P₂ := by
  have : NeZero P₁ := hP₂.isGibbsProbMeasure.neZero
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.isGibbsProbMeasure.eq_gibbsMeasure]
  rw [isGibbsMinimizer_iff_eq_gibbsMeasure (inv_pos.mpr hlam₂)
      hP₂.isGibbsProbMeasure.integrable_exp hHg,
    ← hP₂.isGibbsProbMeasure.eq_gibbsMeasure]

/-- **Inner variational principle ($\lambda_2 > 0$, `EReal` form)**: for $\lambda_2 > 0$, $P_2$
minimizes $\int h_2(x_2, y)\,\mathrm{d}P(y) + \lambda_2 D_{\mathrm{KL}}(P \Vert P_1)$ over
$\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P)\}$. -/
theorem isLeast_integral_add_mul_klDiv_nested_inner {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hlam₂ : 0 < lam₂) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsLeast
      ((fun P : Measure Y ↦
          ((∫ y, h₂ (x₂, y) ∂P : ℝ) : EReal) +
            (lam₂ : EReal) * (InformationTheory.klDiv P P₁ : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P})
      (((∫ y, h₂ (x₂, y) ∂P₂ : ℝ) : EReal) +
        (lam₂ : EReal) * (InformationTheory.klDiv P₂ P₁ : EReal)) := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  rw [setOf_ac_eq_of_isGibbsProbMeasure hP₁, integral_add_mul_klDiv_nested_inner_eq hP₂ hH]
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  exact isLeast_integral_add_mul_klDiv_ac hlam₂ hP₂.integrable_exp hHg

/-- **Inner variational principle ($\lambda_2 > 0$, `ℝ` form)**: for $\lambda_2 > 0$, $P_2$
minimizes $\int h_2(x_2, y)\,\mathrm{d}P(y) + \lambda_2 D_{\mathrm{KL}}(P \Vert P_1)$ over
$\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P),\
D_{\mathrm{KL}}(P \Vert P_1) < \infty\}$. -/
theorem isLeast_integral_add_mul_toReal_klDiv_nested_inner {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hlam₂ : 0 < lam₂) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsLeast
      ((fun P : Measure Y ↦
          ∫ y, h₂ (x₂, y) ∂P + lam₂ * (InformationTheory.klDiv P P₁).toReal) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P ∧
          InformationTheory.klDiv P P₁ ≠ ∞})
      (∫ y, h₂ (x₂, y) ∂P₂ + lam₂ * (InformationTheory.klDiv P₂ P₁).toReal) := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  rw [setOf_ac_klDiv_eq_of_isGibbsProbMeasure hP₁,
    integral_add_mul_toReal_klDiv_nested_inner_eq hP₂ hH]
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  exact isLeast_integral_add_mul_toReal_klDiv_ac hlam₂ hP₂.integrable_exp hHg

/-- When $\lambda_2 < 0$ and $h_2(x_2, \cdot)$ is $P_2$-integrable, any nested Gibbs probability
measure $P_2$ relative to $P_1$ is a Gibbs free-energy maximizer relative to $P_1$. -/
theorem isGibbsMaximizer_nested_inner {h₂ : X × Y → ℝ} {P₁ P₂ : Measure Y} {lam₂ : ℝ} {x₂ : X}
    (hP₂ : IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hlam₂ : lam₂ < 0)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGibbsMaximizer P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) P₂ :=
  hP₂.isGibbsProbMeasure.isGibbsMaximizer hlam₂ hH

/-- Uniqueness of the inner Gibbs maximizer relative to $P_1$ for $\lambda_2 < 0$. -/
theorem isGibbsMaximizer_iff_eq_nested_inner {h₂ : X × Y → ℝ} {P₁ P₂ P : Measure Y} {lam₂ : ℝ}
    {x₂ : X} (hP₂ : IsNestedGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂) (hlam₂ : lam₂ < 0)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGibbsMaximizer P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) P ↔ P = P₂ := by
  have : NeZero P₁ := hP₂.isGibbsProbMeasure.neZero
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.isGibbsProbMeasure.eq_gibbsMeasure]
  rw [isGibbsMaximizer_iff_eq_gibbsMeasure (inv_lt_zero.mpr hlam₂)
      hP₂.isGibbsProbMeasure.integrable_exp hHg,
    ← hP₂.isGibbsProbMeasure.eq_gibbsMeasure]

/-- **Inner variational principle ($\lambda_2 < 0$, `EReal` form)**: for $\lambda_2 < 0$, $P_2$
maximizes $\int h_2(x_2, y)\,\mathrm{d}P(y) + \lambda_2 D_{\mathrm{KL}}(P \Vert P_1)$ over
$\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P)\}$. -/
theorem isGreatest_integral_add_mul_klDiv_nested_inner {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hlam₂ : lam₂ < 0) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGreatest
      ((fun P : Measure Y ↦
          ((∫ y, h₂ (x₂, y) ∂P : ℝ) : EReal) +
            (lam₂ : EReal) * (InformationTheory.klDiv P P₁ : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P})
      (((∫ y, h₂ (x₂, y) ∂P₂ : ℝ) : EReal) +
        (lam₂ : EReal) * (InformationTheory.klDiv P₂ P₁ : EReal)) := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  rw [setOf_ac_eq_of_isGibbsProbMeasure hP₁, integral_add_mul_klDiv_nested_inner_eq hP₂ hH]
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  exact isGreatest_integral_add_mul_klDiv_ac hlam₂ hP₂.integrable_exp hHg

/-- **Inner variational principle ($\lambda_2 < 0$, `ℝ` form)**: for $\lambda_2 < 0$, $P_2$
maximizes $\int h_2(x_2, y)\,\mathrm{d}P(y) + \lambda_2 D_{\mathrm{KL}}(P \Vert P_1)$ over
$\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P),\
D_{\mathrm{KL}}(P \Vert P_1) < \infty\}$. -/
theorem isGreatest_integral_add_mul_toReal_klDiv_nested_inner {h₁ h₂ : X × Y → ℝ}
    {Q₁ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hlam₂ : lam₂ < 0) (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    IsGreatest
      ((fun P : Measure Y ↦
          ∫ y, h₂ (x₂, y) ∂P + lam₂ * (InformationTheory.klDiv P P₁).toReal) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P ∧
          InformationTheory.klDiv P P₁ ≠ ∞})
      (∫ y, h₂ (x₂, y) ∂P₂ + lam₂ * (InformationTheory.klDiv P₂ P₁).toReal) := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  rw [setOf_ac_klDiv_eq_of_isGibbsProbMeasure hP₁,
    integral_add_mul_toReal_klDiv_nested_inner_eq hP₂ hH]
  have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
    rwa [← hP₂.eq_gibbsMeasure]
  exact isGreatest_integral_add_mul_toReal_klDiv_ac hlam₂ hP₂.integrable_exp hHg

/-- Unique attainment over $\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P)\}$ in the
`EReal`-valued inner variational problem for any $\lambda_2 \neq 0$. -/
theorem integral_add_mul_klDiv_eq_iff_eq_nested_inner {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ P : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    (IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P ∧
      ((∫ y, h₂ (x₂, y) ∂P : ℝ) : EReal) +
          (lam₂ : EReal) * (InformationTheory.klDiv P P₁ : EReal) =
        ((∫ y, h₂ (x₂, y) ∂P₂ : ℝ) : EReal) +
          (lam₂ : EReal) * (InformationTheory.klDiv P₂ P₁ : EReal)) ↔ P = P₂ := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  refine ⟨fun ⟨hPprob, _, hHP, heq⟩ ↦ ?_, fun hPeq ↦ ?_⟩
  · have : IsProbabilityMeasure P := hPprob
    rw [integral_add_mul_klDiv_nested_inner_eq hP₂ hH] at heq
    rw [hP₂.eq_gibbsMeasure]
    exact (integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff hP₂.lam_ne_zero
      hP₂.integrable_exp hHP).mp heq
  · rw [hPeq]
    exact ⟨hP₂.isProbabilityMeasure,
      (absolutelyContinuous_iff_of_isGibbsProbMeasure hP₁ P₂).mp hP₂.absolutelyContinuous,
      hH, rfl⟩

/-- Unique attainment over $\{P \in \triangle_{Q_1}(Y) \mid h_2(x_2, \cdot) \in L^1(P),\
D_{\mathrm{KL}}(P \Vert P_1) < \infty\}$ in the `ℝ`-valued inner variational problem for any
$\lambda_2 \neq 0$. -/
theorem integral_add_mul_toReal_klDiv_eq_iff_eq_nested_inner {h₁ h₂ : X × Y → ℝ}
    {Q₁ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ P : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hH : Integrable (fun y ↦ h₂ (x₂, y)) P₂) :
    (IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Integrable (fun y ↦ h₂ (x₂, y)) P ∧
      InformationTheory.klDiv P P₁ ≠ ∞ ∧
      ∫ y, h₂ (x₂, y) ∂P + lam₂ * (InformationTheory.klDiv P P₁).toReal =
        ∫ y, h₂ (x₂, y) ∂P₂ + lam₂ * (InformationTheory.klDiv P₂ P₁).toReal) ↔ P = P₂ := by
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  refine ⟨fun ⟨hPprob, _, hHP, hkl, heq⟩ ↦ ?_, fun hPeq ↦ ?_⟩
  · have : IsProbabilityMeasure P := hPprob
    rw [integral_add_mul_toReal_klDiv_nested_inner_eq hP₂ hH] at heq
    rw [hP₂.eq_gibbsMeasure]
    exact (integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff hP₂.lam_ne_zero
      hP₂.integrable_exp hHP hkl).mp heq
  · rw [hPeq]
    have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
    have hHg : Integrable (fun y ↦ h₂ (x₂, y)) (gibbsMeasure P₁ lam₂⁻¹ (fun y ↦ h₂ (x₂, y))) := by
      rwa [← hP₂.eq_gibbsMeasure]
    have hkl₂ : InformationTheory.klDiv P₂ P₁ ≠ ∞ := by
      rw [hP₂.eq_gibbsMeasure]
      exact klDiv_gibbsMeasure_ref_ne_top hP₂.integrable_exp hHg
    exact ⟨this,
      (absolutelyContinuous_iff_of_isGibbsProbMeasure hP₁ P₂).mp hP₂.absolutelyContinuous,
      hH, hkl₂, rfl⟩

/-! #### Outer effective variational characterization relative to $Q_1$ -/

/-- Value of the variational free energy for
$(\hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot), Q_1, 1)$ at a nested Gibbs probability
measure $P_2$. -/
theorem variationalFreeEnergy_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    variationalFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂ =
      (helmholtzFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) : EReal) := by
  have : NeZero Q₁ := hP₁.neZero
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁] at hHg ⊢
  exact variationalFreeEnergy_gibbsMeasure one_pos (by simpa only [inv_one] using hZ) hHg

/-- When the combined effective objective is $P_2$-integrable, the nested Gibbs probability measure
$P_2$ is a Gibbs free-energy minimizer for
$(Q_1, 1, \hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot))$. -/
theorem isGibbsMinimizer_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    IsGibbsMinimizer Q₁ 1
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂ := by
  simpa only [inv_one] using (isGibbsProbMeasure_nested hP₁ hP₂).1.isGibbsMinimizer one_pos hHg

/-- Equivalence characterizing Gibbs free-energy minimizers for the effective objective relative to
$Q_1$ as equality with $P_2$. -/
theorem isGibbsMinimizer_iff_eq_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ P : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    IsGibbsMinimizer Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P ↔ P = P₂ := by
  have : NeZero Q₁ := hP₁.neZero
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁] at hHg ⊢
  exact isGibbsMinimizer_iff_eq_gibbsMeasure one_pos (by simpa only [inv_one] using hZ) hHg

/-- **Outer variational principle on $\triangle_{Q_1}(Y)$** (general $\sigma$-finite $Q_1$):
when the effective objective is $P_2$-integrable, the minimum of `variationalFreeEnergy` over
$\{P \in \triangle_{Q_1}(Y) \mid \hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot) \in
L^1(P)\}$ is attained at $P_2$. -/
theorem isLeast_variationalFreeEnergy_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    IsLeast
      ((variationalFreeEnergy Q₁ 1
          (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P})
      (variationalFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) := by
  have : NeZero Q₁ := hP₁.neZero
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [variationalFreeEnergy_nested hP₁ hP₂ hHg]
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁] at hHg
  simpa only [inv_one] using
    isLeast_variationalFreeEnergy_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Outer probability-reference variational principle (`EReal` form)**: when $Q_1$ is a
probability measure and the effective objective is $P_2$-integrable, $P_2$ minimizes
$\int \hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot)\,\mathrm{d}P +
D_{\mathrm{KL}}(P \Vert Q_1)$ over $\{P \in \triangle_{Q_1}(Y) \mid
\hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot) \in L^1(P)\}$. -/
theorem isLeast_integral_add_klDiv_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    IsLeast
      ((fun P : Measure Y ↦
          ((∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P : ℝ) : EReal) +
            (InformationTheory.klDiv P Q₁ : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P})
      (((∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P₂ : ℝ) : EReal) +
        (InformationTheory.klDiv P₂ Q₁ : EReal)) := by
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  have hval :
      ((∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P₂ : ℝ) : EReal) +
        (InformationTheory.klDiv P₂ Q₁ : EReal) =
      (helmholtzFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) : EReal) := by
    have hv := variationalFreeEnergy_inv_eq_integral_add_klDiv (Q := Q₁) 1 hHg
    rw [inv_one, EReal.coe_one, one_mul] at hv
    exact hv.symm.trans (variationalFreeEnergy_nested hP₁ hP₂ hHg)
  rw [hval]
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁] at hHg
  simpa only [inv_one, EReal.coe_one, one_mul] using
    isLeast_integral_add_mul_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Outer probability-reference variational principle (`ℝ` form)**: when $Q_1$ is a probability
measure and the effective objective is $P_2$-integrable, $P_2$ minimizes
$\int \hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot)\,\mathrm{d}P +
D_{\mathrm{KL}}(P \Vert Q_1)$ over $\{P \in \triangle_{Q_1}(Y) \mid
\hat{h}_{1/\lambda_1, 1/\lambda_2}((x_1, x_2), \cdot) \in L^1(P),\,
D_{\mathrm{KL}}(P \Vert Q_1) < \infty\}$. -/
theorem isLeast_integral_add_toReal_klDiv_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P₂) :
    IsLeast
      ((fun P : Measure Y ↦
          ∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P +
            (InformationTheory.klDiv P Q₁).toReal) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q₁ ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P ∧
          InformationTheory.klDiv P Q₁ ≠ ∞})
      (∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P₂ +
        (InformationTheory.klDiv P₂ Q₁).toReal) := by
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁] at hHg ⊢
  have : IsProbabilityMeasure
      (gibbsMeasure Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) :=
    isProbabilityMeasure_gibbsMeasure (by simpa only [inv_one] using hZ)
  have hne : InformationTheory.klDiv
      (gibbsMeasure Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y))) Q₁ ≠ ∞ :=
    klDiv_gibbsMeasure_ref_ne_top (by simpa only [inv_one] using hZ) hHg
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy (Q := Q₁) one_ne_zero hZ
    (by simpa only [inv_one] using hHg) hne
  simp only [inv_one, one_mul, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_eq_zero] at hgap
  rw [hgap]
  simpa only [inv_one, one_mul] using
    isLeast_integral_add_mul_toReal_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- Unique attainment in the `EReal`-valued outer variational problem relative to $Q_1$ at $P_2$. -/
theorem integral_add_klDiv_eq_iff_eq_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {P : Measure Y} [IsProbabilityMeasure P] {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHP : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P) :
    ((∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P : ℝ) : EReal) +
        (InformationTheory.klDiv P Q₁ : EReal) =
      (helmholtzFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) : EReal) ↔
      P = P₂ := by
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁]
  simpa only [inv_one, EReal.coe_one, one_mul] using
    integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff one_ne_zero hZ hHP

/-- Unique attainment in the `ℝ`-valued outer variational problem relative to $Q_1$ at $P_2$. -/
theorem integral_add_toReal_klDiv_eq_iff_eq_nested {h₁ h₂ : X × Y → ℝ} {Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {P : Measure Y} [IsProbabilityMeasure P] {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁) (hP₂ : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ P₂)
    (hHP : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) P)
    (hkl : InformationTheory.klDiv P Q₁ ≠ ∞) :
    ∫ y, effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y) ∂P +
        (InformationTheory.klDiv P Q₁).toReal =
      helmholtzFreeEnergy Q₁ 1
        (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) ((x₁, x₂), y)) ↔ P = P₂ := by
  have hZ := integrable_exp_effectiveObjective_of_nested hP₁ hP₂
  rw [hP₂.eq_gibbsMeasure_effectiveObjective hP₁]
  simpa only [inv_one, one_mul] using
    integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff one_ne_zero hZ hHP hkl

end NestedVariational

/-! ### Sharp global conditional extension on `X × X` -/

section GlobalConditional

/-- **Sharp global conditional Gibbs representation of nested Gibbs measures**: given measurable
objectives $h_1, h_2$, a global $(h_1, Q_1, \lambda_1)$-Gibbs conditional probability kernel
$P_1$, a nonzero $\lambda_2 \neq 0$, and global nested exponential integrability
$\exp(-\lambda_2^{-1} h_2(x_2, \cdot)) \in L^1(P_1(x_1))$ for every $(x_1, x_2) \in X \times X$,
the canonical Gibbs conditional probability kernel for
$(\hat{h}_{1/\lambda_1, 1/\lambda_2}, Q_1, 1)$ is an
$(\hat{h}_{1/\lambda_1, 1/\lambda_2}, Q_1, 1)$-Gibbs conditional probability measure on $X \times X$
whose fiber at every $p = (x_1, x_2)$ equals `nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ p.1 p.2` and
satisfies `IsNestedGibbsProbMeasure h₂ (P₁ p.1) lam₂ p.2`. -/
theorem isGibbsCondProbMeasure_nested {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {h₁ h₂ : X × Y → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) {Q₁ : Measure Y}
    {lam₁ lam₂ : ℝ} {P₁ : ProbabilityTheory.Kernel X Y}
    (hP₁ : IsGibbsCondProbMeasure h₁ Q₁ lam₁ P₁) (hlam₂ : lam₂ ≠ 0)
    (hZ₂ : ∀ p : X × X, Integrable (fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (p.2, y)))) (P₁ p.1)) :
    IsGibbsCondProbMeasure (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂)) Q₁ 1
        (gibbsCondProbKernel (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂))
          (measurable_effectiveObjective hh₁ hh₂ (1 / lam₁) (1 / lam₂)) Q₁ 1) ∧
      ∀ p : X × X,
        gibbsCondProbKernel (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂))
            (measurable_effectiveObjective hh₁ hh₂ (1 / lam₁) (1 / lam₂)) Q₁ 1 p =
          nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ p.1 p.2 ∧
          IsNestedGibbsProbMeasure h₂ (P₁ p.1) lam₂ p.2
            (gibbsCondProbKernel (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂))
              (measurable_effectiveObjective hh₁ hh₂ (1 / lam₁) (1 / lam₂)) Q₁ 1 p) := by
  have hZ_eff : ∀ p : X × X, Integrable
      (fun y ↦ Real.exp (-(1⁻¹ * effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) (p, y)))) Q₁ :=
    fun p ↦ (integrable_exp_nested_iff_effectiveObjective (hP₁.apply p.1)).mp (hZ₂ p)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨⟨⟨fun x ↦ False.elim (hX.false x.1)⟩, fun x ↦ False.elim (hX.false x.1)⟩,
      fun x ↦ False.elim (hX.false x.1)⟩
  · have : NeZero Q₁ := (hP₁.apply x₀).neZero
    refine ⟨isGibbsCondProbMeasure_gibbsCondProbKernel
      (measurable_effectiveObjective hh₁ hh₂ (1 / lam₁) (1 / lam₂)) one_ne_zero hZ_eff,
      fun p ↦ ?_⟩
    rw [gibbsCondProbKernel_apply, inv_one,
      ← nestedGibbsMeasure_gibbsProbMeasure (hP₁.apply p.1).integrable_exp]
    exact ⟨rfl, (isGibbsProbMeasure_nestedGibbsMeasure (hP₁.apply p.1) hlam₂ (hZ₂ p)).2⟩

end GlobalConditional

/-! ### Equivalence with $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations -/

section NestedLogLinearEquivalence

variable {X Y : Type*} [MeasurableSpace Y]

/-- **Partition positivity equivalence for $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations**:
given an $(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ at $x_1$ and an
$(h_2, Q_2, \lambda_2)$-Gibbs probability measure $P_2$ at $x_2$ with $Q_1 \ll Q_2$, the
$(1, 1, Q_1, Q_2, Q_1)$-log-linear partition integral is strictly positive if and only if
$\exp(-\lambda_2^{-1} h_2(x_2, \cdot))$ is $P_1$-integrable. -/
theorem logLinearPartition_one_one_pos_iff_integrable_nested {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    0 < logLinearPartition 1 1 Q₁ Q₂ Q₁ P₁ P₂ ↔
      Integrable (fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (x₂, y)))) P₁ := by
  have : NeZero Q₁ := hP₁.neZero
  rw [logLinearPartition_pos_iff 1 1 hP₁ hP₂ Measure.AbsolutelyContinuous.rfl hQ₁Q₂,
    ← integrable_exp_nested_iff_effectiveObjective hP₁]

/-- **Equivalence between $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations and nested Gibbs
measures**: under $Q_1 \ll Q_2$, the $(1, 1, Q_1, Q_2, Q_1)$-normalized log-linear combination
of an $(h_1, Q_1, \lambda_1)$-Gibbs probability measure $P_1$ and an
$(h_2, Q_2, \lambda_2)$-Gibbs probability measure $P_2$ equals the canonical nested Gibbs
measure `nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂` unconditionally. -/
theorem logLinearCombination_one_one_eq_nested {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    logLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂ =
      nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂ := by
  rw [logLinearCombination_gibbsProbMeasure 1 1 hP₁ hP₂ Measure.AbsolutelyContinuous.rfl hQ₁Q₂,
    nestedGibbsMeasure_gibbsProbMeasure hP₁.integrable_exp]

/-- **Radon–Nikodym equivalence between $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations and
nested Gibbs measures**: under $Q_1 \ll Q_2$, the Radon–Nikodym derivative of the
$(1, 1, Q_1, Q_2, Q_1)$-normalized log-linear combination with respect to $Q_1$ agrees
$Q_1$-almost everywhere with that of `nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂`. -/
theorem rnDeriv_logLinearCombination_one_one_eq_nested {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    (logLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂).rnDeriv Q₁ =ᵐ[Q₁]
      (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂).rnDeriv Q₁ := by
  rw [logLinearCombination_one_one_eq_nested hP₁ hP₂ hQ₁Q₂]

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity between the
$(1, 1, Q_1, Q_2, Q_1)$-log-linear combination and `nestedGibbsMeasure` holds $Q_1$-almost
everywhere on `Q₁.support`. -/
theorem ae_support_rnDeriv_logLinearCombination_one_one_eq_nested [TopologicalSpace Y]
    [HereditarilyLindelofSpace Y] {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ : Measure Y} {lam₁ lam₂ : ℝ}
    {x₁ x₂ : X} {P₁ P₂ : Measure Y} (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    ∀ᵐ y ∂Q₁, y ∈ Q₁.support →
      (logLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂).rnDeriv Q₁ y =
        (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂).rnDeriv Q₁ y :=
  ae_support_iff_ae.mpr (rnDeriv_logLinearCombination_one_one_eq_nested hP₁ hP₂ hQ₁Q₂)

/-- **Zero relative entropy between $(1, 1, Q_1, Q_2, Q_1)$-log-linear combinations and nested
Gibbs measures**: the relative entropy from the $(1, 1, Q_1, Q_2, Q_1)$-normalized log-linear
combination to `nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂` vanishes. -/
theorem klDiv_logLinearCombination_one_one_nested_eq_zero {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    InformationTheory.klDiv (logLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂)
      (nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ x₁ x₂) = 0 := by
  rw [logLinearCombination_one_one_eq_nested hP₁ hP₂ hQ₁Q₂]
  exact InformationTheory.klDiv_self _

/-- **Identity and zero relative entropy for relational log-linear combinations and nested Gibbs
measures**: any $(1, 1, Q_1, Q_2, Q_1)$-normalized log-linear combination $S_2$ of $P_1, P_2$
and any nested $(h_2, P_1, \lambda_2)$-Gibbs probability measure $R$ are identical and satisfy
$D_{\mathrm{KL}}(S_2 \Vert R) = 0$. -/
theorem eq_and_klDiv_eq_zero_of_isLogLinearCombination_nested {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ S₂ R : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hS₂ : IsLogLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂ S₂)
    (hR : IsGibbsProbMeasure h₂ P₁ lam₂ x₂ R) :
    S₂ = R ∧ InformationTheory.klDiv S₂ R = 0 := by
  have : IsProbabilityMeasure R := hR.isProbabilityMeasure
  have heq : S₂ = R := by
    rw [hS₂.eq_logLinearCombination,
      logLinearCombination_one_one_eq_nested hP₁ hP₂ hS₂.ref_absolutelyContinuous₂,
      hR.eq_nestedGibbsMeasure hP₁]
  exact ⟨heq, heq ▸ InformationTheory.klDiv_self R⟩

/-- Equivalence between being a $(1, 1, Q_1, Q_2, Q_1)$-normalized log-linear combination of
$P_1, P_2$ and being a nested $(h_2, P_1, \lambda_2)$-Gibbs probability measure at $x_2$, assuming
$\sigma$-finite $Q_2$ and $Q_1 \ll Q_2$. -/
theorem isLogLinearCombination_one_one_iff_isGibbsProbMeasure_nested {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ : Measure Y} {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ S₂ : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) (hQ₁Q₂ : Q₁ ≪ Q₂) :
    IsLogLinearCombination 1 1 Q₁ Q₂ Q₁ P₁ P₂ S₂ ↔ IsGibbsProbMeasure h₂ P₁ lam₂ x₂ S₂ := by
  have : SigmaFinite Q₁ := hP₁.sigmaFinite
  have : SigmaFinite Q₂ := hP₂.sigmaFinite
  have : NeZero Q₁ := hP₁.neZero
  have : NeZero P₁ := ⟨hP₁.isProbabilityMeasure.neZero.out⟩
  constructor
  · intro hS₂
    have hZ₂ : Integrable (fun y ↦ Real.exp (-(lam₂⁻¹ * h₂ (x₂, y)))) P₁ :=
      (logLinearPartition_one_one_pos_iff_integrable_nested hP₁ hP₂ hQ₁Q₂).mp
        hS₂.logLinearPartition_pos
    rw [hS₂.eq_logLinearCombination, logLinearCombination_one_one_eq_nested hP₁ hP₂ hQ₁Q₂,
      nestedGibbsMeasure_eq_gibbsMeasure hP₁]
    exact isGibbsProbMeasure_gibbsMeasure hP₂.lam_ne_zero hZ₂
  · intro hR
    have hZ_eff := integrable_exp_effectiveObjective_of_nested hP₁ hR
    rw [hR.eq_gibbsMeasure_effectiveObjective hP₁]
    exact isLogLinearCombination_gibbsMeasure one_ne_zero one_ne_zero hP₁ hP₂
      Measure.AbsolutelyContinuous.rfl hQ₁Q₂ hZ_eff

end NestedLogLinearEquivalence

/-! ### Gaussian global-conditional counterexample and real-line witness -/

section CounterexampleAndWitness

private lemma integrable_gaussianReal_std_iff {g : ℝ → ℝ} :
    Integrable g (ProbabilityTheory.gaussianReal 0 1) ↔
      Integrable (fun y ↦ g y * Real.exp (-(2⁻¹ * y ^ 2))) volume := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
  simp_rw [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
  have hc : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  have h_eq : (fun y : ℝ ↦ g y * ((√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) =
      fun y ↦ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (g y * Real.exp (-(2⁻¹ * y ^ 2))) := by
    ext y
    rw [mul_left_comm]
    congr 3
    simp only [NNReal.coe_one]
    ring
  rw [h_eq, integrable_const_mul_iff hc.isUnit]

/-- **Counterexample to unguarded global conditional extension for nested Gibbs measures**: on
$X = Y = \mathbb{R}$ with $Q_1 = \mathcal{N}(0, 1)$,
$h(x, y) = -\frac{x^2}{1 + x^2}\frac{y^2}{3}$, and $\lambda_1 = \lambda_2 = 1$, there exist a
global $(h, Q_1, 1)$-Gibbs conditional probability measure $P_1$ on $\mathbb{R}$ and a global
$(h, P_1(0), 1)$-Gibbs conditional probability measure $P_{2,0}$ for the $x_1 = 0$ slice
(with every $P_{2,0}(x_2)$ a nested Gibbs probability measure), yet no global
$(\hat{h}_{1, 1}, Q_1, 1)$-Gibbs conditional probability measure exists on
$\mathbb{R} \times \mathbb{R}$ (combined exponential integrability fails at $(2, 2)$). -/
theorem counterexample_theorem3_global_conditional_fails :
    ∃ (h : ℝ × ℝ → ℝ) (P₁ P₂₀ : ProbabilityTheory.Kernel ℝ ℝ),
      h = (fun p : ℝ × ℝ ↦ -(p.1 ^ 2 / (1 + p.1 ^ 2)) * (p.2 ^ 2 / 3)) ∧
      IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) ∧
      IsGibbsCondProbMeasure h (ProbabilityTheory.gaussianReal 0 1) 1 P₁ ∧
      IsGibbsCondProbMeasure h (P₁ 0) 1 P₂₀ ∧
      (∀ x₂ : ℝ, IsNestedGibbsProbMeasure h (P₁ 0) 1 x₂ (P₂₀ x₂) ∧
        IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1))
          (ProbabilityTheory.gaussianReal 0 1) 1 (0, x₂) (P₂₀ x₂)) ∧
      ¬ ∃ R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ,
        IsGibbsCondProbMeasure (effectiveObjective h h (1 / 1) (1 / 1))
          (ProbabilityTheory.gaussianReal 0 1) 1 R := by
  let Q₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let h : ℝ × ℝ → ℝ := fun p ↦ -(p.1 ^ 2 / (1 + p.1 ^ 2)) * (p.2 ^ 2 / 3)
  have hh : Measurable h := by fun_prop
  have hQ₁_prob : IsProbabilityMeasure Q₁ := inferInstance
  have hZ₁ : ∀ x : ℝ, Integrable (fun y ↦ Real.exp (-(1⁻¹ * h (x, y)))) Q₁ := by
    intro x
    rw [integrable_gaussianReal_std_iff]
    let b : ℝ := 2⁻¹ - x ^ 2 / (1 + x ^ 2) / 3
    have hx_lt : x ^ 2 / (1 + x ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hb_pos : 0 < b := by
      dsimp only [b]
      linarith
    have h_eq : (fun y : ℝ ↦ Real.exp (-(1⁻¹ * h (x, y))) * Real.exp (-(2⁻¹ * y ^ 2))) =
        fun y : ℝ ↦ Real.exp (-b * y ^ 2) := by
      ext y
      rw [← Real.exp_add]
      congr 1
      dsimp only [h, b]
      ring
    rw [h_eq]
    exact integrable_exp_neg_mul_sq hb_pos
  let P₁ := gibbsCondProbKernel h hh Q₁ 1
  have hP₁ : IsGibbsCondProbMeasure h Q₁ 1 P₁ :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh one_ne_zero hZ₁
  have hP₁0_ne : NeZero (P₁ 0) := ⟨(hP₁.apply 0).isProbabilityMeasure.neZero.out⟩
  have hZ₂₀ : ∀ x₂ : ℝ, Integrable (fun y ↦ Real.exp (-(1⁻¹ * h (x₂, y)))) (P₁ 0) := by
    intro x₂
    rw [integrable_exp_nested_iff_effectiveObjective (hP₁.apply 0)]
    have h_eq : (fun y : ℝ ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((0, x₂), y)))) =
        fun y : ℝ ↦ Real.exp (-(1⁻¹ * h (x₂, y))) := by
      ext y
      simp [effectiveObjective_apply, h]
    rw [h_eq]
    exact hZ₁ x₂
  let P₂₀ := gibbsCondProbKernel h hh (P₁ 0) 1
  have hP₂₀ : IsGibbsCondProbMeasure h (P₁ 0) 1 P₂₀ :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh one_ne_zero hZ₂₀
  have h_slice : ∀ x₂ : ℝ, IsNestedGibbsProbMeasure h (P₁ 0) 1 x₂ (P₂₀ x₂) ∧
      IsGibbsProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q₁ 1 (0, x₂) (P₂₀ x₂) := by
    intro x₂
    obtain ⟨h_eff, h_nest⟩ := isGibbsProbMeasure_nested (hP₁.apply 0) (hP₂₀.apply x₂)
    exact ⟨h_nest, h_eff⟩
  have h_no_global : ¬ ∃ R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ,
      IsGibbsCondProbMeasure (effectiveObjective h h (1 / 1) (1 / 1)) Q₁ 1 R := by
    rintro ⟨R, hR⟩
    have h_int_22 := (hR.apply (2, 2)).integrable_exp
    rw [integrable_gaussianReal_std_iff] at h_int_22
    have h_eq_22 :
        (fun y : ℝ ↦ Real.exp (-(1⁻¹ * effectiveObjective h h (1 / 1) (1 / 1) ((2, 2), y))) *
          Real.exp (-(2⁻¹ * y ^ 2))) =
        fun y : ℝ ↦ Real.exp (-((-1 / 30 : ℝ)) * y ^ 2) := by
      ext y
      rw [← Real.exp_add]
      congr 1
      simp only [effectiveObjective_apply, h]
      ring
    rw [h_eq_22, integrable_exp_neg_mul_sq_iff] at h_int_22
    norm_num at h_int_22
  exact ⟨h, P₁, P₂₀, rfl, hQ₁_prob, hP₁, hP₂₀, h_slice, h_no_global⟩

private lemma neZero_volume_Ici_zero : NeZero ((volume : Measure ℝ).restrict (Set.Ici 0)) := by
  refine ⟨fun h ↦ ?_⟩
  have h01 : ((volume : Measure ℝ).restrict (Set.Ici 0)) (Set.Ioo 0 1) = 0 := by simp [h]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub] at h01
  simp at h01

private lemma neZero_volume_real : NeZero (volume : Measure ℝ) :=
  ⟨fun h ↦ by
    have h01 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h]
    simp at h01⟩

private lemma integrable_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-(c * (y - x) ^ 2))) volume := by
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-(c * u ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq hc
  exact hg.comp_sub_right x

private lemma integrable_nested_real_quad_mul_exp (x₁ x₂ : ℝ) :
    Integrable (fun y : ℝ ↦
      Real.exp (-((2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (3 : ℝ)⁻¹ * (y - x₂) ^ 2)) *
        ((2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (3 : ℝ)⁻¹ * (y - x₂) ^ 2)) volume := by
  have hdom : Integrable (fun y : ℝ ↦ 2 * Real.exp (-((4 : ℝ)⁻¹ * (y - x₁) ^ 2))) volume :=
    (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) x₁).const_mul 2
  refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
  set t : ℝ := (2 : ℝ)⁻¹ * (y - x₁) ^ 2 + (3 : ℝ)⁻¹ * (y - x₂) ^ 2
  have ht0 : 0 ≤ t := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ht0)]
  have h_lin : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h_mul : Real.exp (-t) * t ≤ 2 * Real.exp (-(t / 2)) := by
    have h1 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(t / 2)) * (t / 2) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
      exact h_lin
    nlinarith [Real.exp_pos (-(t / 2))]
  refine h_mul.trans ?_
  have hexp_le : Real.exp (-(t / 2)) ≤ Real.exp (-((4 : ℝ)⁻¹ * (y - x₁) ^ 2)) := by
    rw [Real.exp_le_exp]
    have hnonneg : 0 ≤ (3 : ℝ)⁻¹ * (y - x₂) ^ 2 := by positivity
    dsimp only [t]
    linarith
  linarith

private lemma integrable_exp_effectiveObjective_real_Ici (p : ℝ × ℝ) :
    Integrable
      (fun y : ℝ ↦ Real.exp
        (-(1⁻¹ * effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
          (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y))))
      ((volume : Measure ℝ).restrict (Set.Ici 0)) := by
  have h_dom : Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - p.1) ^ 2)))
      ((volume : Measure ℝ).restrict (Set.Ici 0)) :=
    (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) p.1).integrableOn
  have h_meas : Measurable (fun y : ℝ ↦ Real.exp
      (-(1⁻¹ * effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
        (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y)))) := by
    simp only [effectiveObjective_apply]
    fun_prop
  refine h_dom.mono' h_meas.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  simp only [effectiveObjective_apply, inv_one, one_mul]
  have hnonneg : 0 ≤ (1 / 3 : ℝ) * (y - p.2) ^ 2 := by positivity
  linarith

private lemma integrable_effectiveObjective_real_Ici (p : ℝ × ℝ) :
    Integrable
      (fun y : ℝ ↦ effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
        (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y))
      (gibbsMeasure ((volume : Measure ℝ).restrict (Set.Ici 0)) 1
        (fun y ↦ effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
          (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y))) := by
  rw [integrable_gibbsMeasure_iff (by simpa only [inv_one] using
    integrable_exp_effectiveObjective_real_Ici p)]
  have h_prod_eq :
      (fun y : ℝ ↦ Real.exp
          (-(1 * effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
            (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y))) •
          effectiveObjective (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2)
            (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ 2) (1 / 2) (1 / 3) (p, y)) =
        fun y : ℝ ↦
          Real.exp (-((2 : ℝ)⁻¹ * (y - p.1) ^ 2 + (3 : ℝ)⁻¹ * (y - p.2) ^ 2)) *
            ((2 : ℝ)⁻¹ * (y - p.1) ^ 2 + (3 : ℝ)⁻¹ * (y - p.2) ^ 2) := by
    ext y
    simp only [effectiveObjective_apply, one_mul, smul_eq_mul, one_div]
  rw [h_prod_eq]
  exact (integrable_nested_real_quad_mul_exp p.1 p.2).integrableOn

/-- **Intended-domain witness on `ℝ`**: with `Q₁ = volume.restrict (Set.Ici 0)`, `Q₂ = volume`
(`Q₁ ≪ Q₂` and `Q₁ ≠ Q₂`), quadratic objectives $h_1(x, y) = h_2(x, y) = (y - x)^2$, and
$(\lambda_1, \lambda_2) = (2, 3)$, both constituent Gibbs conditional probability measures exist
globally, the global nested conditional kernel $R$ exists on $\mathbb{R} \times \mathbb{R}$, and
for every $(x_1, x_2) \in \mathbb{R} \times \mathbb{R}$ the fiber $R(x_1, x_2)$ equals both
`nestedGibbsMeasure` and `logLinearCombination 1 1 Q₁ Q₂ Q₁`, minimizes both the inner
variational functional relative to $P_1(x_1)$ and the outer effective variational functional
relative to $Q_1$, has vanishing relative entropy gap, and concentrates support on $[0, \infty)$. -/
theorem exists_nestedGibbs_real_witness :
    ∃ (Q₁ Q₂ : Measure ℝ) (h₁ h₂ : ℝ × ℝ → ℝ) (lam₁ lam₂ : ℝ)
      (P₁ P₂ : ProbabilityTheory.Kernel ℝ ℝ) (R : ProbabilityTheory.Kernel (ℝ × ℝ) ℝ),
      Q₁ = volume.restrict (Set.Ici 0) ∧ Q₂ = volume ∧ Q₁ ≪ Q₂ ∧ Q₁ ≠ Q₂ ∧
      lam₁ = 2 ∧ lam₂ = 3 ∧
      IsGibbsCondProbMeasure h₁ Q₁ lam₁ P₁ ∧
      IsGibbsCondProbMeasure h₂ Q₂ lam₂ P₂ ∧
      IsGibbsCondProbMeasure (effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂)) Q₁ 1 R ∧
      ∀ p : ℝ × ℝ,
        R p = nestedGibbsMeasure h₁ h₂ Q₁ lam₁ lam₂ p.1 p.2 ∧
        R p = logLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2) ∧
        IsNestedGibbsProbMeasure h₂ (P₁ p.1) lam₂ p.2 (R p) ∧
        IsLogLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2) (R p) ∧
        InformationTheory.klDiv (logLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2)) (R p) = 0 ∧
        IsGibbsMinimizer (P₁ p.1) lam₂⁻¹ (fun y ↦ h₂ (p.2, y)) (R p) ∧
        IsGibbsMinimizer Q₁ 1
          (fun y ↦ effectiveObjective h₁ h₂ (1 / lam₁) (1 / lam₂) (p, y)) (R p) ∧
        (R p).support = Set.Ici 0 := by
  let Q₁ : Measure ℝ := volume.restrict (Set.Ici 0)
  let Q₂ : Measure ℝ := volume
  let h : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
  have hh : Measurable h := by fun_prop
  have hne_Q₁ : NeZero Q₁ := neZero_volume_Ici_zero
  have hne_Q₂ : NeZero Q₂ := neZero_volume_real
  let P₁ := gibbsCondProbKernel h hh Q₁ 2
  let P₂ := gibbsCondProbKernel h hh Q₂ 3
  have hP₁ : IsGibbsCondProbMeasure h Q₁ 2 P₁ :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh (by norm_num) fun x ↦
      (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) x).integrableOn
  have hP₂ : IsGibbsCondProbMeasure h Q₂ 3 P₂ :=
    isGibbsCondProbMeasure_gibbsCondProbKernel hh (by norm_num) fun x ↦
      integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹) x
  have hQ₁Q₂ : Q₁ ≪ Q₂ := Measure.restrict_le_self.absolutelyContinuous
  have hQ₁_ne : Q₁ ≠ Q₂ := by
    intro heq
    have hlt := congrArg (· (Set.Iio (0 : ℝ))) heq
    have h0 : Q₁ (Set.Iio 0) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ici, Set.Ico_self, measure_empty]
    have hinf : Q₂ (Set.Iio 0) = ∞ := by simp [Q₂]
    simp [h0, hinf] at hlt
  have hZ₂ : ∀ p : ℝ × ℝ, Integrable (fun y ↦ Real.exp (-((3 : ℝ)⁻¹ * h (p.2, y)))) (P₁ p.1) :=
    fun p ↦ (integrable_exp_nested_iff_effectiveObjective (hP₁.apply p.1)).mpr
      (integrable_exp_effectiveObjective_real_Ici p)
  obtain ⟨hR_cond, hR_fib⟩ :=
    isGibbsCondProbMeasure_nested hh hh hP₁ (by norm_num : (3 : ℝ) ≠ 0) hZ₂
  have hsuppQ₁ : Q₁.support = Set.Ici (0 : ℝ) := by
    refine Set.Subset.antisymm
      (Measure.support_restrict_subset.trans
        (Set.inter_subset_left.trans isClosed_Ici.closure_eq.subset)) ?_
    rw [← closure_Ioi (a := (0 : ℝ))]
    refine closure_minimal ?_ Measure.isClosed_support
    simpa [interior_Ici, Measure.support_eq_univ] using
      Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Set.Ici (0 : ℝ))
  refine ⟨Q₁, Q₂, h, h, 2, 3, P₁, P₂, _, rfl, rfl, hQ₁Q₂, hQ₁_ne, rfl, rfl,
    hP₁, hP₂, hR_cond, fun p ↦ ?_⟩
  obtain ⟨hp_nested, hp_isNested⟩ := hR_fib p
  have hp_ll_eq :
      gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
          (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p =
        logLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2) :=
    hp_nested.trans (logLinearCombination_one_one_eq_nested
      (hP₁.apply p.1) (hP₂.apply p.2) hQ₁Q₂).symm
  have hp_gibbs_inner : IsGibbsProbMeasure h (P₁ p.1) 3 p.2
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p) :=
    hp_isNested.isGibbsProbMeasure
  have hp_ll : IsLogLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2)
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p) :=
    (isLogLinearCombination_one_one_iff_isGibbsProbMeasure_nested
      (hP₁.apply p.1) (hP₂.apply p.2) hQ₁Q₂).mpr hp_gibbs_inner
  have hp_kl : InformationTheory.klDiv (logLinearCombination 1 1 Q₁ Q₂ Q₁ (P₁ p.1) (P₂ p.2))
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p) = 0 := by
    rw [hp_nested]
    exact klDiv_logLinearCombination_one_one_nested_eq_zero (hP₁.apply p.1) (hP₂.apply p.2) hQ₁Q₂
  have hp_eq_eff :
      gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
          (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p =
        gibbsMeasure Q₁ 1 (fun y ↦ effectiveObjective h h (1 / 2) (1 / 3) (p, y)) :=
    hp_gibbs_inner.eq_gibbsMeasure_effectiveObjective (hP₁.apply p.1)
  have hInt_eff : Integrable
      (fun y ↦ effectiveObjective h h (1 / 2) (1 / 3) (p, y))
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p) := by
    rw [hp_eq_eff]
    exact integrable_effectiveObjective_real_Ici p
  have hInt_h₂ : Integrable (fun y ↦ h (p.2, y))
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p) := by
    refine (hInt_eff.const_mul 3).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [effectiveObjective_apply, h]
    have h2 : 0 ≤ (y - p.1) ^ 2 := sq_nonneg _
    linarith
  have hp_min_inner := isGibbsMinimizer_nested_inner hp_isNested
    (by norm_num : (0 : ℝ) < 3) hInt_h₂
  have hp_min_outer := isGibbsMinimizer_nested (hP₁.apply p.1) hp_gibbs_inner hInt_eff
  have hp_supp :
      (gibbsCondProbKernel (effectiveObjective h h (1 / 2) (1 / 3))
        (measurable_effectiveObjective hh hh (1 / 2) (1 / 3)) Q₁ 1 p).support = Set.Ici 0 := by
    rw [support_nested_eq (hP₁.apply p.1) hp_gibbs_inner, hsuppQ₁]
  exact ⟨hp_nested, hp_ll_eq, hp_isNested, hp_ll, hp_kl, hp_min_inner, hp_min_outer, hp_supp⟩

end CounterexampleAndWitness

end Papers.arxiv_2609_19988
