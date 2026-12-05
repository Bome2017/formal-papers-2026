module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_19988.Defs

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Normalized Log-Linear Combinations of Gibbs Measures (`arXiv:2609.19988v1`)

Formalization of Section 3.2 (`\label{SecLogLinearMain}`: normalized log-linear combinations of
two probability measures, the effective objective function $\hat{h}_{\beta_1,\beta_2}$, the
representation of normalized log-linear combinations of Gibbs probability measures as Gibbs
measures, zero relative entropy, variational characterization, and global conditional extension on
$X \times X$) of Bermudez, Perlaza, and Esnaola (`arXiv:2609.19988v1`).

## Main declarations

- **Normalized log-linear combinations**:
  - `Papers.arxiv_2609_19988.logLinearPartition`,
    `Papers.arxiv_2609_19988.logLinearPartition_def`,
    `Papers.arxiv_2609_19988.logLinearPartition_of_not_ae_pos₁`,
    `Papers.arxiv_2609_19988.logLinearPartition_of_not_ae_pos₂`,
    `Papers.arxiv_2609_19988.logLinearPartition_nonneg`,
    `Papers.arxiv_2609_19988.logLinearPartition_of_not_integrable`,
    `Papers.arxiv_2609_19988.ae_pos_rnDeriv₁_of_logLinearPartition_pos`,
    `Papers.arxiv_2609_19988.ae_pos_rnDeriv₂_of_logLinearPartition_pos`: normalizing constant
    $Z = \int (\mathrm{d}P_1/\mathrm{d}Q_1)^{\alpha_1}
    (\mathrm{d}P_2/\mathrm{d}Q_2)^{\alpha_2}\,\mathrm{d}Q$.
  - `Papers.arxiv_2609_19988.logLinearCombination`,
    `Papers.arxiv_2609_19988.logLinearCombination_def`,
    `Papers.arxiv_2609_19988.logLinearCombination_of_not_ae_pos₁`,
    `Papers.arxiv_2609_19988.logLinearCombination_of_not_ae_pos₂`,
    `Papers.arxiv_2609_19988.logLinearCombination_absolutelyContinuous`,
    `Papers.arxiv_2609_19988.isProbabilityMeasure_logLinearCombination`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombination_self`,
    `Papers.arxiv_2609_19988.support_logLinearCombination_eq`: normalized log-linear combination
    measure and its absolute continuity, probability, Radon–Nikodym, and support properties.
  - `Papers.arxiv_2609_19988.IsLogLinearCombination`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_def`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_iff`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.ae_pos_rnDeriv₁_of_neg`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.ae_pos_rnDeriv₂_of_neg`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.ref_absolutelyContinuous_base₁_of_neg`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.ref_absolutelyContinuous_base₂_of_neg`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_iff_eq_logLinearCombination`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.unique`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination.ae_support_rnDeriv_eq`: relational predicate,
    projections, and uniqueness.
- **Effective objective and Gibbs representation**:
  - `Papers.arxiv_2609_19988.effectiveObjective`,
    `Papers.arxiv_2609_19988.effectiveObjective_def`,
    `Papers.arxiv_2609_19988.effectiveObjective_apply`,
    `Papers.arxiv_2609_19988.measurable_effectiveObjective`: combined objective
    $\hat{h}_{\beta_1,\beta_2}((x_1, x_2), y) = \beta_1 h_1(x_1, y) + \beta_2 h_2(x_2, y)$.
  - `Papers.arxiv_2609_19988.integrable_rnDeriv_mul_rpow_iff_integrable_exp`,
    `Papers.arxiv_2609_19988.logLinearPartition_pos_iff`,
    `Papers.arxiv_2609_19988.logLinearCombination_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.rnDeriv_logLinearCombination_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_logLinearCombination_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombination`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_of_isLogLinearCombination`,
    `Papers.arxiv_2609_19988.isLogLinearCombination_gibbsMeasure`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombination_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.klDiv_eq_zero_of_isLogLinearCombination_of_isGibbsProbMeasure`:
    pointwise Gibbs identification, Radon–Nikodym identity, and zero relative entropy.
- **Variational characterization and global conditional extension**:
  - `Papers.arxiv_2609_19988.variationalFreeEnergy_logLinearCombination`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_logLinearCombination`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_eq_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_toReal_klDiv_logLinearCombination`,
    `Papers.arxiv_2609_19988.integral_add_klDiv_eq_iff_eq_logLinearCombination`,
    `Papers.arxiv_2609_19988.integral_add_toReal_klDiv_eq_iff_eq_logLinearCombination`:
    variational free-energy and `InformationTheory.klDiv` minimization characterizations.
  - `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_logLinearCombination`: sharp global
    conditional Gibbs extension on $X \times X$ via
    `Papers.arxiv_2609_19988.gibbsCondProbKernel`.
  (Concrete real-line witnesses, negative checks, and statement counterexamples live in
  `Papers/arxiv_2609_19988/LogLinearWitnesses.lean`.)

## Source correspondence

- Section 3.2 in
  `ArXiv_BERMUDEZ_ITW2026.tex`:
  - Definition 3 (`\label{DefApril14at23h55in2026Antibes}`,
    lines 280–297): `Papers.arxiv_2609_19988.logLinearPartition`,
    `Papers.arxiv_2609_19988.logLinearCombination`,
    `Papers.arxiv_2609_19988.IsLogLinearCombination`.
  - Effective objective (`\label{EqEffectivehApril14}`, lines 330–340):
    `Papers.arxiv_2609_19988.effectiveObjective`.
  - Theorem 2 (`\label{TheoremApril16at15h19in2026Antibes}`, lines 342–374):
    `Papers.arxiv_2609_19988.integrable_rnDeriv_mul_rpow_iff_integrable_exp`,
    `Papers.arxiv_2609_19988.logLinearPartition_pos_iff`,
    `Papers.arxiv_2609_19988.logLinearCombination_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_logLinearCombination`,
    `Papers.arxiv_2609_19988.klDiv_logLinearCombination_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_logLinearCombination`.
  - Variational minimization (`\label{EqApril22at22h51in2026Nice}`, lines 380–384):
    `Papers.arxiv_2609_19988.isGibbsMinimizer_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_klDiv_logLinearCombination`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_toReal_klDiv_logLinearCombination`.

## Formalization Notes

Two statement discrepancies appear in the prose following `\label{EqApril15at22h01in2026Antibes}`
on line 364 of `ArXiv_BERMUDEZ_ITW2026.tex`:

1. **Reference measure notation (`Q₁` vs. `Q`)**: `\label{EqApril15at22h01in2026Antibes}` (lines
   348–361) writes the Radon–Nikodym derivative of $S_1$ with respect to $Q$ as that of the
   $(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$-Gibbs measure, and the KL equality
   and variational problem (lines 372–384) likewise use
   reference measure $Q$. Line 364, however, describes it as an
   $(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q_1, 1)$-Gibbs conditional probability
   measure. When $Q \neq Q_1$, the log-linear combination $S_1$ is Gibbs relative to $Q$, not
   necessarily relative to $Q_1$;
   `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q` exhibits a concrete
   witness on $\mathbb{R}$ (with `Q₁ = Q₂ = volume` and `Q = volume.restrict (Set.Ici 0)`) and
   `Papers.arxiv_2609_19988.counterexample_theorem2_refMeasure_Q1_vs_Q_bool` on `Bool`, where
   $Q \ll Q_1$ and $Q \ll Q_2$ hold yet $S_1$ is not $(\hat{h}, Q_1, 1)$-Gibbs.
2. **Pointwise vs. global conditional extension**: Line 364 asserts that the resulting measure is a
   Gibbs conditional probability measure in $\triangle(\mathcal{Y} \mid \mathcal{X} \times
   \mathcal{X})$, which requires $\exp(-\hat{h}((x_1, x_2), \cdot))$ to be $Q$-integrable for
   every $(x_1, x_2) \in \mathcal{X} \times \mathcal{X}$. Even when the two constituent conditional
   Gibbs measures exist globally for all $x_1, x_2 \in \mathcal{X}$ and the log-linear combination
   exists at some $(x_1, x_2)$, combined exponential integrability can fail elsewhere on
   $\mathcal{X} \times \mathcal{X}$;
   `Papers.arxiv_2609_19988.counterexample_theorem2_global_conditional_fails` constructs an
   explicit Gaussian witness on $\mathbb{R}$ where both constituent Markov kernels are global Gibbs
   conditional probability measures and $S_1$ exists at $(0, 0)$, yet no global Gibbs conditional
   probability measure exists for $\hat{h}$ on $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

/-! ### Normalized log-linear combinations of probability measures -/

section LogLinearDefs

variable {Y : Type*} [MeasurableSpace Y]

/-- Normalizing integral
$\int (\frac{\mathrm{d}P_1}{\mathrm{d}Q_1}(y))^{\alpha_1}
(\frac{\mathrm{d}P_2}{\mathrm{d}Q_2}(y))^{\alpha_2}\,\mathrm{d}Q(y)$
for the $(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear combination of $P_1$ and $P_2$.
Evaluates to $0$ when $\alpha_1 < 0$ fails $0 < \frac{\mathrm{d}P_1}{\mathrm{d}Q_1}$ $Q$-almost
everywhere or $\alpha_2 < 0$ fails $0 < \frac{\mathrm{d}P_2}{\mathrm{d}Q_2}$ $Q$-almost everywhere
(where $0^\alpha = +\infty$ prevents real-power evaluation). -/
noncomputable def logLinearPartition (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y) : ℝ :=
  by
    classical
    exact if (α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) ∧
        (α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) then
      ∫ y, (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂ ∂Q
    else 0

/-- Defining formula for `Papers.arxiv_2609_19988.logLinearPartition` when negative powers have
$Q$-a.e. positive Radon–Nikodym derivatives. -/
theorem logLinearPartition_def {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hpos₁ : α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y)
    (hpos₂ : α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) :
    logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ =
      ∫ y, (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂ ∂Q := by
  classical
  unfold logLinearPartition
  split_ifs with h
  · rfl
  · exact absurd ⟨hpos₁, hpos₂⟩ h

/-- When $\alpha_1 < 0$ and $0 < \frac{\mathrm{d}P_1}{\mathrm{d}Q_1}$ fails on a $Q$-nonnull set,
`logLinearPartition` evaluates to the guarded default value $0$. -/
theorem logLinearPartition_of_not_ae_pos₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hα₁ : α₁ < 0) (hnot : ¬ ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) :
    logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 := by
  classical
  simp [logLinearPartition, hα₁, hnot]

/-- When $\alpha_2 < 0$ and $0 < \frac{\mathrm{d}P_2}{\mathrm{d}Q_2}$ fails on a $Q$-nonnull set,
`logLinearPartition` evaluates to the guarded default value $0$. -/
theorem logLinearPartition_of_not_ae_pos₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hα₂ : α₂ < 0) (hnot : ¬ ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) :
    logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 := by
  classical
  simp [logLinearPartition, hα₂, hnot]

/-- The log-linear partition integral is always nonnegative. -/
theorem logLinearPartition_nonneg (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y) :
    0 ≤ logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ := by
  classical
  unfold logLinearPartition
  split_ifs
  · exact integral_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · exact le_rfl

/-- When the unnormalized log-linear product is not $Q$-integrable, `logLinearPartition` takes the
default value $0$. -/
theorem logLinearPartition_of_not_integrable {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hZ : ¬ Integrable
      (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q) :
    logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 := by
  classical
  unfold logLinearPartition
  split_ifs
  · exact integral_undef hZ
  · rfl

/-- Positivity of `logLinearPartition` implies that if $\alpha_1 < 0$, then
$0 < \frac{\mathrm{d}P_1}{\mathrm{d}Q_1}$ $Q$-almost everywhere. -/
theorem ae_pos_rnDeriv₁_of_logLinearPartition_pos {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :
    α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y := by
  intro hα₁
  by_contra hnot
  rw [logLinearPartition_of_not_ae_pos₁ hα₁ hnot] at hZ_pos
  exact lt_irrefl 0 hZ_pos

/-- Positivity of `logLinearPartition` implies that if $\alpha_2 < 0$, then
$0 < \frac{\mathrm{d}P_2}{\mathrm{d}Q_2}$ $Q$-almost everywhere. -/
theorem ae_pos_rnDeriv₂_of_logLinearPartition_pos {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :
    α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y := by
  intro hα₂
  by_contra hnot
  rw [logLinearPartition_of_not_ae_pos₂ hα₂ hnot] at hZ_pos
  exact lt_irrefl 0 hZ_pos

private lemma measurable_rpow_rnDeriv_mul (α₁ α₂ : ℝ) (Q₁ Q₂ P₁ P₂ : Measure Y) :
    Measurable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) :=
  ((Measure.measurable_rnDeriv P₁ Q₁).ennreal_toReal.pow_const α₁).mul
    ((Measure.measurable_rnDeriv P₂ Q₂).ennreal_toReal.pow_const α₂)

/-- Canonical $(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear combination of two measures
$P_1$ and $P_2$, defined as $Q$ weighted by the normalized product of powers of Radon–Nikodym
derivatives. Evaluates to the zero measure if the normalizing constant vanishes, fails to be
$Q$-integrable, or has a divergent negative power on a $Q$-nonnull set. -/
noncomputable def logLinearCombination (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y) : Measure Y :=
  Q.withDensity fun y ↦
    ENNReal.ofReal
      (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
        logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)

/-- Defining formula for `Papers.arxiv_2609_19988.logLinearCombination`. -/
theorem logLinearCombination_def (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y) :
    logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ =
      Q.withDensity fun y ↦
        ENNReal.ofReal
          (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
            logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  rfl

/-- When $\alpha_1 < 0$ fails $0 < \frac{\mathrm{d}P_1}{\mathrm{d}Q_1}$ $Q$-almost everywhere,
`logLinearCombination` evaluates to the zero measure. -/
theorem logLinearCombination_of_not_ae_pos₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hα₁ : α₁ < 0) (hnot : ¬ ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) :
    logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 := by
  rw [logLinearCombination_def, logLinearPartition_of_not_ae_pos₁ hα₁ hnot]
  simp

/-- When $\alpha_2 < 0$ fails $0 < \frac{\mathrm{d}P_2}{\mathrm{d}Q_2}$ $Q$-almost everywhere,
`logLinearCombination` evaluates to the zero measure. -/
theorem logLinearCombination_of_not_ae_pos₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hα₂ : α₂ < 0) (hnot : ¬ ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) :
    logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 := by
  rw [logLinearCombination_def, logLinearPartition_of_not_ae_pos₂ hα₂ hnot]
  simp

/-- Every normalized log-linear combination is absolutely continuous with respect to its reference
measure $Q$. -/
theorem logLinearCombination_absolutelyContinuous (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y) :
    logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ ≪ Q :=
  withDensity_absolutelyContinuous _ _

/-- When the unnormalized log-linear product is $Q$-integrable with strictly positive integral and
negative exponents have $Q$-a.e. positive Radon–Nikodym derivatives,
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` is a probability measure. -/
theorem isProbabilityMeasure_logLinearCombination {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hpos₁ : α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y)
    (hpos₂ : α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y)
    (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)
    (hZ_int : Integrable
      (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q) :
    IsProbabilityMeasure (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) := by
  refine ⟨?_⟩
  rw [logLinearCombination_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_nonneg : ∀ y,
      0 ≤ ((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
        logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ := fun _ ↦
    div_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int.div_const _) (ae_of_all _ h_nonneg),
    integral_div, ← logLinearPartition_def hpos₁ hpos₂, div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- When $Q$ is $\sigma$-finite, the Radon–Nikodym derivative of
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` with respect to $Q$ equals the normalized product of
powers of Radon–Nikodym derivatives $Q$-almost everywhere. -/
theorem rnDeriv_logLinearCombination_self (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ : Measure Y)
    [SigmaFinite Q] :
    (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂).rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
          logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) := by
  rw [logLinearCombination_def]
  exact Measure.rnDeriv_withDensity Q
    (((measurable_rpow_rnDeriv_mul α₁ α₂ Q₁ Q₂ P₁ P₂).div_const _).ennreal_ofReal)

/-- When the normalizing constant is strictly positive and the product weight is strictly positive
$Q$-almost everywhere, `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` has the same topological support
as $Q$. -/
theorem support_logLinearCombination_eq [TopologicalSpace Y] {α₁ α₂ : ℝ}
    {Q₁ Q₂ Q P₁ P₂ : Measure Y} (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)
    (hpos : ∀ᵐ y ∂Q,
      0 < (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) :
    (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂).support = Q.support := by
  rw [logLinearCombination_def]
  refine Measure.support_withDensity_eq
    (((measurable_rpow_rnDeriv_mul α₁ α₂ Q₁ Q₂ P₁ P₂).div_const _).ennreal_ofReal.aemeasurable)
    (hpos.mono fun y hy ↦ ?_)
  exact (ENNReal.ofReal_pos.mpr (div_pos hy hZ_pos)).ne'

/-- A probability measure $S$ is an **$(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear
combination** of $P_1$ and $P_2$ if $\alpha_1, \alpha_2 \neq 0$, $Q_1, Q_2, Q$ are $\sigma$-finite,
$P_1, P_2$ are probability measures with $P_1 \ll Q_1$, $Q \ll Q_1$, $P_2 \ll Q_2$, $Q \ll Q_2$,
for $\alpha_1 < 0$ we have $0 < \frac{\mathrm{d}P_1}{\mathrm{d}Q_1}$ $Q$-almost everywhere and
for $\alpha_2 < 0$ we have $0 < \frac{\mathrm{d}P_2}{\mathrm{d}Q_2}$ $Q$-almost everywhere (so
negative powers are genuinely well-defined $Q$-a.e. rather than hitting `Real.zero_rpow`), the
normalizing integral is finite and strictly positive, $S \ll Q$, and
$\frac{\mathrm{d}S}{\mathrm{d}Q}(y) =
(\frac{\mathrm{d}P_1}{\mathrm{d}Q_1}(y))^{\alpha_1}
(\frac{\mathrm{d}P_2}{\mathrm{d}Q_2}(y))^{\alpha_2} / Z$ $Q$-almost everywhere. -/
def IsLogLinearCombination (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ S : Measure Y) : Prop :=
  α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ SigmaFinite Q ∧
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
    P₁ ≪ Q₁ ∧ Q ≪ Q₁ ∧ P₂ ≪ Q₂ ∧ Q ≪ Q₂ ∧
    (α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) ∧
    (α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) ∧
    0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ ∧
    Integrable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q ∧
    IsProbabilityMeasure S ∧ S ≪ Q ∧
    S.rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
          logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)

/-- Defining characterization of `Papers.arxiv_2609_19988.IsLogLinearCombination`. -/
theorem isLogLinearCombination_def (α₁ α₂ : ℝ) (Q₁ Q₂ Q P₁ P₂ S : Measure Y) :
    IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S ↔
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ SigmaFinite Q ∧
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        P₁ ≪ Q₁ ∧ Q ≪ Q₁ ∧ P₂ ≪ Q₂ ∧ Q ≪ Q₂ ∧
        (α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) ∧
        (α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) ∧
        0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ ∧
        Integrable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q ∧
        IsProbabilityMeasure S ∧ S ≪ Q ∧
        S.rnDeriv Q =ᵐ[Q]
          fun y ↦ ENNReal.ofReal
            (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
              logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsLogLinearCombination`. -/
@[simp, grind =]
theorem isLogLinearCombination_iff {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y} :
    IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S ↔
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ SigmaFinite Q ∧
        IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        P₁ ≪ Q₁ ∧ Q ≪ Q₁ ∧ P₂ ≪ Q₂ ∧ Q ≪ Q₂ ∧
        (α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y) ∧
        (α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y) ∧
        0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ ∧
        Integrable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q ∧
        IsProbabilityMeasure S ∧ S ≪ Q ∧
        S.rnDeriv Q =ᵐ[Q]
          fun y ↦ ENNReal.ofReal
            (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
              logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  Iff.rfl

theorem IsLogLinearCombination.alpha₁_ne_zero {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : α₁ ≠ 0 :=
  hS.1

theorem IsLogLinearCombination.alpha₂_ne_zero {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : α₂ ≠ 0 :=
  hS.2.1

theorem IsLogLinearCombination.sigmaFinite₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : SigmaFinite Q₁ :=
  hS.2.2.1

theorem IsLogLinearCombination.sigmaFinite₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : SigmaFinite Q₂ :=
  hS.2.2.2.1

theorem IsLogLinearCombination.sigmaFinite {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : SigmaFinite Q :=
  hS.2.2.2.2.1

theorem IsLogLinearCombination.isProbabilityMeasure₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : IsProbabilityMeasure P₁ :=
  hS.2.2.2.2.2.1

theorem IsLogLinearCombination.isProbabilityMeasure₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : IsProbabilityMeasure P₂ :=
  hS.2.2.2.2.2.2.1

theorem IsLogLinearCombination.absolutelyContinuous₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : P₁ ≪ Q₁ :=
  hS.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.ref_absolutelyContinuous₁ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : Q ≪ Q₁ :=
  hS.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.absolutelyContinuous₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : P₂ ≪ Q₂ :=
  hS.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.ref_absolutelyContinuous₂ {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : Q ≪ Q₂ :=
  hS.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.ae_pos_rnDeriv₁_of_neg {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) (hα₁ : α₁ < 0) :
    ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y :=
  hS.2.2.2.2.2.2.2.2.2.2.2.1 hα₁

theorem IsLogLinearCombination.ae_pos_rnDeriv₂_of_neg {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) (hα₂ : α₂ < 0) :
    ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.1 hα₂

theorem IsLogLinearCombination.ref_absolutelyContinuous_base₁_of_neg {α₁ α₂ : ℝ}
    {Q₁ Q₂ Q P₁ P₂ S : Measure Y} (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S)
    (hα₁ : α₁ < 0) : Q ≪ P₁ := by
  have : SigmaFinite Q₁ := hS.sigmaFinite₁
  have : IsProbabilityMeasure P₁ := hS.isProbabilityMeasure₁
  refine Measure.AbsolutelyContinuous.mk fun s hs hmP₁ ↦ ?_
  have h0 : Q₁.withDensity (P₁.rnDeriv Q₁) s = 0 := by
    rw [Measure.withDensity_rnDeriv_eq P₁ Q₁ hS.absolutelyContinuous₁, hmP₁]
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff (Measure.measurable_rnDeriv P₁ Q₁)] at h0
  have h_ae_s : ∀ᵐ y ∂Q.restrict s, P₁.rnDeriv Q₁ y = 0 :=
    (hS.ref_absolutelyContinuous₁.restrict s).ae_le h0
  have hpos_s : ∀ᵐ y ∂Q.restrict s, 0 < P₁.rnDeriv Q₁ y :=
    ae_restrict_of_ae (hS.ae_pos_rnDeriv₁_of_neg hα₁)
  have hfalse : ∀ᵐ y ∂Q.restrict s, False := by
    filter_upwards [h_ae_s, hpos_s] with y hy0 hypos
    exact hypos.ne' hy0
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply hs] using hfalse

theorem IsLogLinearCombination.ref_absolutelyContinuous_base₂_of_neg {α₁ α₂ : ℝ}
    {Q₁ Q₂ Q P₁ P₂ S : Measure Y} (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S)
    (hα₂ : α₂ < 0) : Q ≪ P₂ := by
  have : SigmaFinite Q₂ := hS.sigmaFinite₂
  have : IsProbabilityMeasure P₂ := hS.isProbabilityMeasure₂
  refine Measure.AbsolutelyContinuous.mk fun s hs hmP₂ ↦ ?_
  have h0 : Q₂.withDensity (P₂.rnDeriv Q₂) s = 0 := by
    rw [Measure.withDensity_rnDeriv_eq P₂ Q₂ hS.absolutelyContinuous₂, hmP₂]
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff (Measure.measurable_rnDeriv P₂ Q₂)] at h0
  have h_ae_s : ∀ᵐ y ∂Q.restrict s, P₂.rnDeriv Q₂ y = 0 :=
    (hS.ref_absolutelyContinuous₂.restrict s).ae_le h0
  have hpos_s : ∀ᵐ y ∂Q.restrict s, 0 < P₂.rnDeriv Q₂ y :=
    ae_restrict_of_ae (hS.ae_pos_rnDeriv₂_of_neg hα₂)
  have hfalse : ∀ᵐ y ∂Q.restrict s, False := by
    filter_upwards [h_ae_s, hpos_s] with y hy0 hypos
    exact hypos.ne' hy0
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply hs] using hfalse

theorem IsLogLinearCombination.logLinearPartition_pos {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.integrable {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    Integrable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.isProbabilityMeasure {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : IsProbabilityMeasure S :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.absolutelyContinuous {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : S ≪ Q :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLogLinearCombination.rnDeriv_ae_eq {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    S.rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
          logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The reference measure $Q$ of a normalized log-linear combination is nonzero. -/
theorem IsLogLinearCombination.neZero {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) : NeZero Q := by
  refine ⟨fun hQ ↦ ?_⟩
  have hS0 : S = 0 := Measure.absolutelyContinuous_zero_iff.mp (hQ ▸ hS.absolutelyContinuous)
  have : IsProbabilityMeasure S := hS.isProbabilityMeasure
  have h1 : (1 : ℝ≥0∞) = 0 := by simpa [hS0] using (measure_univ (μ := S)).symm
  exact one_ne_zero h1

/-- Any normalized log-linear combination $S$ coincides with `logLinearCombination`. -/
theorem IsLogLinearCombination.eq_logLinearCombination {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    S = logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ := by
  have : SigmaFinite Q := hS.sigmaFinite
  have : IsProbabilityMeasure S := hS.isProbabilityMeasure
  rw [← Measure.withDensity_rnDeriv_eq S Q hS.absolutelyContinuous, logLinearCombination_def]
  exact withDensity_congr_ae hS.rnDeriv_ae_eq

/-- Uniqueness of $(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear combinations. -/
theorem IsLogLinearCombination.unique {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S₁ S₂ : Measure Y}
    (hS₁ : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S₁)
    (hS₂ : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S₂) : S₁ = S₂ :=
  hS₁.eq_logLinearCombination.trans hS₂.eq_logLinearCombination.symm

/-- Under the standing hypotheses (including $Q$-a.e. positivity when exponents are negative),
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` satisfies `IsLogLinearCombination`. -/
theorem isLogLinearCombination_logLinearCombination {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ : Measure Y}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) [SigmaFinite Q₁] [SigmaFinite Q₂] [SigmaFinite Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hP₁ : P₁ ≪ Q₁) (hQQ₁ : Q ≪ Q₁)
    (hP₂ : P₂ ≪ Q₂) (hQQ₂ : Q ≪ Q₂)
    (hpos₁ : α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y)
    (hpos₂ : α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y)
    (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)
    (hZ_int : Integrable
      (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q) :
    IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  ⟨hα₁, hα₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hP₁, hQQ₁,
    hP₂, hQQ₂, hpos₁, hpos₂, hZ_pos, hZ_int,
    isProbabilityMeasure_logLinearCombination hpos₁ hpos₂ hZ_pos hZ_int,
    logLinearCombination_absolutelyContinuous α₁ α₂ Q₁ Q₂ Q P₁ P₂,
    rnDeriv_logLinearCombination_self α₁ α₂ Q₁ Q₂ Q P₁ P₂⟩

/-- Equivalence characterizing `IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S` as equality with
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem isLogLinearCombination_iff_eq_logLinearCombination {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) [SigmaFinite Q₁] [SigmaFinite Q₂] [SigmaFinite Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hP₁ : P₁ ≪ Q₁) (hQQ₁ : Q ≪ Q₁)
    (hP₂ : P₂ ≪ Q₂) (hQQ₂ : Q ≪ Q₂)
    (hpos₁ : α₁ < 0 → ∀ᵐ y ∂Q, 0 < P₁.rnDeriv Q₁ y)
    (hpos₂ : α₂ < 0 → ∀ᵐ y ∂Q, 0 < P₂.rnDeriv Q₂ y)
    (hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂)
    (hZ_int : Integrable
      (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q) :
    IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S ↔
      S = logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ :=
  ⟨fun hS ↦ hS.eq_logLinearCombination,
    fun hS ↦ hS ▸ isLogLinearCombination_logLinearCombination
      hα₁ hα₂ hP₁ hQQ₁ hP₂ hQQ₂ hpos₁ hpos₂ hZ_pos hZ_int⟩

/-- On a hereditarily Lindelöf space, the Radon–Nikodym formula of a normalized log-linear
combination holds $Q$-almost everywhere on `Q.support`. -/
theorem IsLogLinearCombination.ae_support_rnDeriv_eq [TopologicalSpace Y]
    [HereditarilyLindelofSpace Y] {α₁ α₂ : ℝ} {Q₁ Q₂ Q P₁ P₂ S : Measure Y}
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    ∀ᵐ y ∂Q, y ∈ Q.support →
      S.rnDeriv Q y = ENNReal.ofReal
        (((P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) /
          logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
  ae_support_iff_ae.mpr hS.rnDeriv_ae_eq

end LogLinearDefs

/-! ### Effective objective function -/

section EffectiveObjective

/-- The **effective objective function**
$\hat{h}_{\beta_1, \beta_2}((x_1, x_2), y) = \beta_1 h_1(x_1, y) + \beta_2 h_2(x_2, y)$ on
$(X \times X) \times Y$. -/
def effectiveObjective {X Y : Type*} (h₁ h₂ : X × Y → ℝ) (β₁ β₂ : ℝ) (p : (X × X) × Y) : ℝ :=
  β₁ * h₁ (p.1.1, p.2) + β₂ * h₂ (p.1.2, p.2)

/-- Defining formula for `Papers.arxiv_2609_19988.effectiveObjective`. -/
theorem effectiveObjective_def {X Y : Type*} (h₁ h₂ : X × Y → ℝ) (β₁ β₂ : ℝ) :
    effectiveObjective h₁ h₂ β₁ β₂ =
      fun p : (X × X) × Y ↦ β₁ * h₁ (p.1.1, p.2) + β₂ * h₂ (p.1.2, p.2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_19988.effectiveObjective`. -/
@[simp, grind =]
theorem effectiveObjective_apply {X Y : Type*} (h₁ h₂ : X × Y → ℝ) (β₁ β₂ : ℝ)
    (p : (X × X) × Y) :
    effectiveObjective h₁ h₂ β₁ β₂ p = β₁ * h₁ (p.1.1, p.2) + β₂ * h₂ (p.1.2, p.2) :=
  rfl

/-- Joint measurability of `effectiveObjective` when both $h_1$ and $h_2$ are measurable. -/
@[fun_prop]
theorem measurable_effectiveObjective {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {h₁ h₂ : X × Y → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (β₁ β₂ : ℝ) :
    Measurable (effectiveObjective h₁ h₂ β₁ β₂) := by
  rw [effectiveObjective_def]
  fun_prop

end EffectiveObjective

/-! ### Gibbs representation, relative entropy, and variational characterization -/

section LogLinearGibbs

variable {X Y : Type*} [MeasurableSpace Y]

private lemma inv_mul_rpow_gibbsPartition_pos {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂) :
    0 < (gibbsPartition Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y)) ^ α₁ *
      gibbsPartition Q₂ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) ^ α₂)⁻¹ :=
  inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hP₁.gibbsPartition_pos α₁)
    (Real.rpow_pos_of_pos hP₂.gibbsPartition_pos α₂))

private lemma ae_rnDeriv_mul_rpow_eq {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) =ᵐ[Q]
      fun y ↦ (gibbsPartition Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y)) ^ α₁ *
        gibbsPartition Q₂ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) ^ α₂)⁻¹ *
        Real.exp
          (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) := by
  have h₁_ae := hQQ₁.ae_le hP₁.rnDeriv_ae_eq
  have h₂_ae := hQQ₂.ae_le hP₂.rnDeriv_ae_eq
  filter_upwards [h₁_ae, h₂_ae] with y hy₁ hy₂
  rw [hy₁, hy₂,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hP₁.gibbsPartition_pos.le),
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hP₂.gibbsPartition_pos.le),
    Real.div_rpow (Real.exp_pos _).le hP₁.gibbsPartition_pos.le,
    Real.div_rpow (Real.exp_pos _).le hP₂.gibbsPartition_pos.le,
    ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, div_eq_inv_mul,
    ← Real.exp_add, effectiveObjective_apply, inv_one, one_mul]
  congr 2
  ring

private lemma ae_pos_rnDeriv_of_isGibbsProbMeasure_ll {h : X × Y → ℝ} {Q₀ Q : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q₀ lam x P) (hQQ₀ : Q ≪ Q₀) :
    ∀ᵐ y ∂Q, 0 < P.rnDeriv Q₀ y := by
  have hZ_pos : 0 < gibbsPartition Q₀ lam⁻¹ (fun y ↦ h (x, y)) := hP.gibbsPartition_pos
  filter_upwards [hQQ₀.ae_le hP.rnDeriv_ae_eq] with y hy
  rw [hy, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) hZ_pos

private lemma logLinearPartition_eq_mul_gibbsPartition {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ =
      (gibbsPartition Q₁ lam₁⁻¹ (fun y ↦ h₁ (x₁, y)) ^ α₁ *
        gibbsPartition Q₂ lam₂⁻¹ (fun y ↦ h₂ (x₂, y)) ^ α₂)⁻¹ *
        gibbsPartition Q 1
          (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) := by
  rw [logLinearPartition_def
      (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₁ hQQ₁)
      (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₂ hQQ₂),
    integral_congr_ae (ae_rnDeriv_mul_rpow_eq α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂),
    integral_const_mul]
  simp only [inv_one, ← gibbsPartition_def]

/-- For two Gibbs probability measures $P_1, P_2$ with reference measures $Q_1, Q_2$ dominating
$Q$, $Q$-integrability of the unnormalized log-linear product weight is equivalent to
$Q$-integrability of the combined Boltzmann factor for $\hat{h}_{\alpha_1/\lambda_1,
\alpha_2/\lambda_2}$. -/
theorem integrable_rnDeriv_mul_rpow_iff_integrable_exp {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    Integrable (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q ↔
      Integrable
        (fun y ↦ Real.exp
          (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q := by
  rw [integrable_congr (ae_rnDeriv_mul_rpow_eq α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂),
    integrable_const_mul_iff (inv_mul_rpow_gibbsPartition_pos α₁ α₂ hP₁ hP₂).ne'.isUnit]

/-- Against a nonzero reference measure $Q$ with $Q \ll Q_1$ and $Q \ll Q_2$, the log-linear
partition integral of two Gibbs probability measures is strictly positive if and only if the
combined Boltzmann factor is $Q$-integrable. -/
theorem logLinearPartition_pos_iff {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y} [NeZero Q]
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ ↔
      Integrable
        (fun y ↦ Real.exp
          (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q := by
  rw [logLinearPartition_eq_mul_gibbsPartition α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂,
    mul_pos_iff_of_pos_left (inv_mul_rpow_gibbsPartition_pos α₁ α₂ hP₁ hP₂), gibbsPartition_pos_iff]
  simp only [inv_one]

/-- The canonical $(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear combination of an
$(h_1, Q_1, \lambda_1)$-Gibbs probability measure at $x_1$ and an $(h_2, Q_2, \lambda_2)$-Gibbs
probability measure at $x_2$ coincides with the $(\hat{h}_{\alpha_1/\lambda_1,
\alpha_2/\lambda_2}, Q, 1)$-Gibbs measure unconditionally (both sides vanish when $Q = 0$ or the
combined Boltzmann factor is not $Q$-integrable). -/
theorem logLinearCombination_gibbsProbMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ =
      gibbsMeasure Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) := by
  set H : Y → ℝ := fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)
  by_cases hZ : Integrable (fun y ↦ Real.exp (-(1⁻¹ * H y))) Q
  · rcases eq_zero_or_neZero Q with rfl | hQ
    · simp [logLinearCombination_def]
    · have : SigmaFinite Q := sigmaFinite_of_integrable_exp hZ
      have hZ_int : Integrable
          (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q :=
        (integrable_rnDeriv_mul_rpow_iff_integrable_exp α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂).mpr hZ
      have hZ_pos : 0 < logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ :=
        (logLinearPartition_pos_iff α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂).mpr hZ
      have : IsProbabilityMeasure (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
        isProbabilityMeasure_logLinearCombination
          (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₁ hQQ₁)
          (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₂ hQQ₂)
          hZ_pos hZ_int
      have : IsProbabilityMeasure (gibbsMeasure Q 1 H) :=
        isProbabilityMeasure_gibbsMeasure (by simpa using hZ)
      have hc := inv_mul_rpow_gibbsPartition_pos α₁ α₂ hP₁ hP₂
      have hrn : (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂).rnDeriv Q =ᵐ[Q]
          (gibbsMeasure Q 1 H).rnDeriv Q := by
        filter_upwards [rnDeriv_logLinearCombination_self α₁ α₂ Q₁ Q₂ Q P₁ P₂,
          rnDeriv_gibbsMeasure_self Q 1 H,
          ae_rnDeriv_mul_rpow_eq α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] with y hy_l hy_g hy_w
        rw [hy_l, hy_g, logLinearPartition_eq_mul_gibbsPartition α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
        rw [hy_w, inv_one, one_mul, mul_div_mul_left _ _ hc.ne']
      rw [← Measure.withDensity_rnDeriv_eq (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) Q
          (logLinearCombination_absolutelyContinuous α₁ α₂ Q₁ Q₂ Q P₁ P₂),
        ← Measure.withDensity_rnDeriv_eq (gibbsMeasure Q 1 H) Q
          (gibbsMeasure_absolutelyContinuous Q 1 H)]
      exact withDensity_congr_ae hrn
  · have hZ_not : ¬ Integrable
        (fun y ↦ (P₁.rnDeriv Q₁ y).toReal ^ α₁ * (P₂.rnDeriv Q₂ y).toReal ^ α₂) Q := by
      rwa [integrable_rnDeriv_mul_rpow_iff_integrable_exp α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
    have hZ0 : logLinearPartition α₁ α₂ Q₁ Q₂ Q P₁ P₂ = 0 :=
      logLinearPartition_of_not_integrable hZ_not
    have hZ_gibbs : ¬ Integrable (fun y ↦ Real.exp (-(1 * H y))) Q := by simpa using hZ
    rw [logLinearCombination_def, hZ0, gibbsMeasure_of_not_integrable hZ_gibbs]
    simp

/-- Radon–Nikodym identity for the normalized log-linear combination of two Gibbs probability
measures with respect to $Q$. -/
theorem rnDeriv_logLinearCombination_gibbsProbMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂).rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) /
          gibbsPartition Q 1
            (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  simpa using rnDeriv_gibbsMeasure_self Q 1
    (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))

/-- On a hereditarily Lindelöf space, the Radon–Nikodym formula for the normalized log-linear
combination of two Gibbs probability measures holds $Q$-almost everywhere on `Q.support`. -/
theorem ae_support_rnDeriv_logLinearCombination_gibbsProbMeasure [TopologicalSpace Y]
    [HereditarilyLindelofSpace Y] {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    ∀ᵐ y ∂Q, y ∈ Q.support →
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂).rnDeriv Q y = ENNReal.ofReal
        (Real.exp (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) /
          gibbsPartition Q 1
            (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) :=
  ae_support_iff_ae.mpr (rnDeriv_logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂)

/-- When $Q \neq 0$, $Q \ll Q_1$, $Q \ll Q_2$, and the combined Boltzmann factor is $Q$-integrable,
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` is an
$(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$-Gibbs probability measure at
$(x_1, x_2)$. -/
theorem isGibbsProbMeasure_logLinearCombination {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    [NeZero Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q) :
    IsGibbsProbMeasure (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 (x₁, x₂)
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  simpa only [inv_one] using isGibbsProbMeasure_gibbsMeasure one_ne_zero hZ

/-- Any $(\alpha_1, \alpha_2, Q_1, Q_2, Q)$-normalized log-linear combination $S$ of an
$(h_1, Q_1, \lambda_1)$-Gibbs probability measure at $x_1$ and an $(h_2, Q_2, \lambda_2)$-Gibbs
probability measure at $x_2$ is an $(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q,
1)$-Gibbs probability measure at $(x_1, x_2)$. -/
theorem isGibbsProbMeasure_of_isLogLinearCombination {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ α₁ α₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ S : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S) :
    IsGibbsProbMeasure (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 (x₁, x₂) S := by
  have : NeZero Q := hS.neZero
  have hZ := (integrable_rnDeriv_mul_rpow_iff_integrable_exp α₁ α₂ hP₁ hP₂
    hS.ref_absolutelyContinuous₁ hS.ref_absolutelyContinuous₂).mp hS.integrable
  rw [hS.eq_logLinearCombination]
  exact isGibbsProbMeasure_logLinearCombination α₁ α₂ hP₁ hP₂
    hS.ref_absolutelyContinuous₁ hS.ref_absolutelyContinuous₂ hZ

/-- Under $\alpha_1, \alpha_2 \neq 0$, $\sigma$-finite $Q$, $Q \neq 0$, $Q \ll Q_1$,
$Q \ll Q_2$, and $Q$-integrability of the combined Boltzmann factor, the $(\hat{h}_{\alpha_1 /
\lambda_1, \alpha_2 / \lambda_2}, Q, 1)$-Gibbs measure is the $(\alpha_1, \alpha_2, Q_1, Q_2,
Q)$-normalized log-linear combination of $P_1$ and $P_2$. -/
theorem isLogLinearCombination_gibbsMeasure {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    [SigmaFinite Q] [NeZero Q] {lam₁ lam₂ α₁ α₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q) :
    IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂
      (gibbsMeasure Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) := by
  have : SigmaFinite Q₁ := hP₁.sigmaFinite
  have : SigmaFinite Q₂ := hP₂.sigmaFinite
  have : IsProbabilityMeasure P₁ := hP₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hP₂.isProbabilityMeasure
  have hZ_int := (integrable_rnDeriv_mul_rpow_iff_integrable_exp α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂).mpr hZ
  have hZ_pos := (logLinearPartition_pos_iff α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂).mpr hZ
  rw [← logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  exact isLogLinearCombination_logLinearCombination hα₁ hα₂
    hP₁.absolutelyContinuous hQQ₁ hP₂.absolutelyContinuous hQQ₂
    (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₁ hQQ₁)
    (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure_ll hP₂ hQQ₂)
    hZ_pos hZ_int

/-- The relative entropy between `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂` and the
$(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$-Gibbs measure vanishes. -/
theorem klDiv_logLinearCombination_gibbsMeasure_eq_zero {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) :
    InformationTheory.klDiv (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)
      (gibbsMeasure Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) = 0 := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  exact InformationTheory.klDiv_self _

/-- For any normalized log-linear combination $S$ of $P_1, P_2$ and any
$(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$-Gibbs probability measure $R$ at
$(x_1, x_2)$, the relative entropy $D_{\mathrm{KL}}(S \Vert R)$ vanishes. -/
theorem klDiv_eq_zero_of_isLogLinearCombination_of_isGibbsProbMeasure {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} {lam₁ lam₂ α₁ α₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ S R : Measure Y}
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hS : IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ S)
    (hR : IsGibbsProbMeasure (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 (x₁, x₂) R) :
    InformationTheory.klDiv S R = 0 := by
  have : IsProbabilityMeasure R := hR.isProbabilityMeasure
  rw [(isGibbsProbMeasure_of_isLogLinearCombination hP₁ hP₂ hS).unique hR]
  exact InformationTheory.klDiv_self R

/-! ### Variational characterization -/

/-- Value of the variational free energy at `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem variationalFreeEnergy_logLinearCombination {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    [NeZero Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    variationalFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
        (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) =
      (helmholtzFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) : EReal) := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] at hHg ⊢
  exact variationalFreeEnergy_gibbsMeasure one_pos (by simpa using hZ) hHg

/-- When the combined effective objective is integrable against
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`, the log-linear combination is a Gibbs free-energy
minimizer for $(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}((x_1, x_2), \cdot), Q, 1)$. -/
theorem isGibbsMinimizer_logLinearCombination {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    [NeZero Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    IsGibbsMinimizer Q 1
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) := by
  simpa only [inv_one] using
    (isGibbsProbMeasure_logLinearCombination α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂ hZ).isGibbsMinimizer
      one_pos hHg

/-- Equivalence characterizing Gibbs free-energy minimizers for the effective objective as
equality with `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem isGibbsMinimizer_iff_eq_logLinearCombination {h₁ h₂ : X × Y → ℝ} {Q₁ Q₂ Q : Measure Y}
    [NeZero Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ P : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    IsGibbsMinimizer Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P ↔
      P = logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] at hHg ⊢
  exact isGibbsMinimizer_iff_eq_gibbsMeasure one_pos (by simpa using hZ) hHg

/-- **Variational principle on $\triangle_Q(Y)$**: when $Q \neq 0$, the combined Boltzmann factor
is $Q$-integrable, and the effective objective is integrable against
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`, the minimum of `variationalFreeEnergy` over
$\{P \in \triangle_Q(Y) \mid \hat{h}((x_1, x_2), \cdot) \in L^1(P)\}$ is attained at
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem isLeast_variationalFreeEnergy_logLinearCombination {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} [NeZero Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y}
    (α₁ α₂ : ℝ) (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    IsLeast
      ((variationalFreeEnergy Q 1
          (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P})
      (variationalFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
        (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) := by
  rw [variationalFreeEnergy_logLinearCombination α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂ hZ hHg]
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] at hHg
  simpa only [inv_one] using
    isLeast_variationalFreeEnergy_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Probability-reference variational principle (`EReal` form)**: when $Q$ is a probability
measure, the combined Boltzmann factor is $Q$-integrable, and the effective objective is integrable
against `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`, the minimum of
$\int \hat{h}((x_1, x_2), \cdot)\,\mathrm{d}P + D_{\mathrm{KL}}(P \Vert Q)$ over
$\{P \in \triangle_Q(Y) \mid \hat{h}((x_1, x_2), \cdot) \in L^1(P)\}$ is attained at
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem isLeast_integral_add_klDiv_logLinearCombination {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} [IsProbabilityMeasure Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X}
    {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    IsLeast
      ((fun P : Measure Y ↦
          ((∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y) ∂P : ℝ) :
            EReal) + (InformationTheory.klDiv P Q : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P})
      (((∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)
          ∂(logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) : ℝ) : EReal) +
        (InformationTheory.klDiv (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) Q : EReal)) := by
  have : IsProbabilityMeasure (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) :=
    (isGibbsProbMeasure_logLinearCombination α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂ hZ).isProbabilityMeasure
  have hval :
      ((∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)
          ∂(logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) : ℝ) : EReal) +
        (InformationTheory.klDiv (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) Q : EReal) =
      (helmholtzFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) : EReal) := by
    have hv := variationalFreeEnergy_inv_eq_integral_add_klDiv (Q := Q) 1 hHg
    rw [inv_one, EReal.coe_one, one_mul] at hv
    exact hv.symm.trans (variationalFreeEnergy_logLinearCombination α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂ hZ hHg)
  rw [hval]
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] at hHg
  simpa only [inv_one, EReal.coe_one, one_mul] using
    isLeast_integral_add_mul_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- **Probability-reference variational principle (`ℝ` form)**: when $Q$ is a probability
measure, the combined Boltzmann factor is $Q$-integrable, and the effective objective is integrable
against `logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`, the minimum of
$\int \hat{h}((x_1, x_2), \cdot)\,\mathrm{d}P + D_{\mathrm{KL}}(P \Vert Q)$ over
$\{P \in \triangle_Q(Y) \mid \hat{h}((x_1, x_2), \cdot) \in L^1(P),\,
D_{\mathrm{KL}}(P \Vert Q) < \infty\}$ is attained at
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem isLeast_integral_add_toReal_klDiv_logLinearCombination {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} [IsProbabilityMeasure Q] {lam₁ lam₂ : ℝ} {x₁ x₂ : X}
    {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHg : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))
      (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂)) :
    IsLeast
      ((fun P : Measure Y ↦
          ∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y) ∂P +
            (InformationTheory.klDiv P Q).toReal) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧
          Integrable
            (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P ∧
          InformationTheory.klDiv P Q ≠ ∞})
      (∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)
          ∂(logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) +
        (InformationTheory.klDiv (logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂) Q).toReal) := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂] at hHg ⊢
  have : IsProbabilityMeasure
      (gibbsMeasure Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) :=
    isProbabilityMeasure_gibbsMeasure (by simpa using hZ)
  have hne : InformationTheory.klDiv
      (gibbsMeasure Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y))) Q ≠ ∞ :=
    klDiv_gibbsMeasure_ref_ne_top (by simpa using hZ) hHg
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy (Q := Q) one_ne_zero hZ
    (by simpa only [inv_one] using hHg) hne
  simp only [inv_one, one_mul, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_eq_zero] at hgap
  rw [hgap]
  simpa only [inv_one, one_mul] using
    isLeast_integral_add_mul_toReal_klDiv_ac one_pos hZ (by simpa only [inv_one] using hHg)

/-- Unique attainment in the `EReal`-valued probability-reference variational problem at
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem integral_add_klDiv_eq_iff_eq_logLinearCombination {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} [IsProbabilityMeasure Q] {P : Measure Y} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHP : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P) :
    ((∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y) ∂P : ℝ) : EReal) +
        (InformationTheory.klDiv P Q : EReal) =
      (helmholtzFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) : EReal) ↔
      P = logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  simpa only [inv_one, EReal.coe_one, one_mul] using
    integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff one_ne_zero hZ hHP

/-- Unique attainment in the `ℝ`-valued probability-reference variational problem at
`logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂`. -/
theorem integral_add_toReal_klDiv_eq_iff_eq_logLinearCombination {h₁ h₂ : X × Y → ℝ}
    {Q₁ Q₂ Q : Measure Y} [IsProbabilityMeasure Q] {P : Measure Y} [IsProbabilityMeasure P]
    {lam₁ lam₂ : ℝ} {x₁ x₂ : X} {P₁ P₂ : Measure Y} (α₁ α₂ : ℝ)
    (hP₁ : IsGibbsProbMeasure h₁ Q₁ lam₁ x₁ P₁)
    (hP₂ : IsGibbsProbMeasure h₂ Q₂ lam₂ x₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂)
    (hZ : Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)))) Q)
    (hHP : Integrable
      (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) P)
    (hkl : InformationTheory.klDiv P Q ≠ ∞) :
    ∫ y, effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y) ∂P +
        (InformationTheory.klDiv P Q).toReal =
      helmholtzFreeEnergy Q 1
        (fun y ↦ effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) ((x₁, x₂), y)) ↔
      P = logLinearCombination α₁ α₂ Q₁ Q₂ Q P₁ P₂ := by
  rw [logLinearCombination_gibbsProbMeasure α₁ α₂ hP₁ hP₂ hQQ₁ hQQ₂]
  simpa only [inv_one, one_mul] using
    integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff one_ne_zero hZ hHP hkl

end LogLinearGibbs

/-! ### Sharp global conditional extension on `X × X` -/

section GlobalConditional

/-- **Sharp global conditional Gibbs representation of log-linear combinations**: given
measurable objectives $h_1, h_2$, two global Gibbs conditional probability kernels $P_1, P_2$,
reference measures satisfying $Q \ll Q_1$, $Q \ll Q_2$, and $Q \neq 0$, nonzero exponents
$\alpha_1, \alpha_2 \neq 0$, and global combined exponential integrability across all
$p \in X \times X$, the canonical Gibbs conditional probability kernel for
$(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$ is an
$(\hat{h}_{\alpha_1/\lambda_1, \alpha_2/\lambda_2}, Q, 1)$-Gibbs conditional probability measure
on $X \times X$ whose fiber at every $p = (x_1, x_2)$ equals the normalized log-linear
combination of $P_1(x_1)$ and $P_2(x_2)$. -/
theorem isGibbsCondProbMeasure_logLinearCombination {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {h₁ h₂ : X × Y → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {Q₁ Q₂ Q : Measure Y} [NeZero Q] {lam₁ lam₂ α₁ α₂ : ℝ}
    {P₁ P₂ : ProbabilityTheory.Kernel X Y}
    (hP₁ : IsGibbsCondProbMeasure h₁ Q₁ lam₁ P₁)
    (hP₂ : IsGibbsCondProbMeasure h₂ Q₂ lam₂ P₂)
    (hQQ₁ : Q ≪ Q₁) (hQQ₂ : Q ≪ Q₂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hZ : ∀ p : X × X, Integrable
      (fun y ↦ Real.exp
        (-(1⁻¹ * effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂) (p, y)))) Q) :
    IsGibbsCondProbMeasure (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1
        (gibbsCondProbKernel (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂))
          (measurable_effectiveObjective hh₁ hh₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1) ∧
      ∀ p : X × X,
        gibbsCondProbKernel (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂))
            (measurable_effectiveObjective hh₁ hh₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 p =
          logLinearCombination α₁ α₂ Q₁ Q₂ Q (P₁ p.1) (P₂ p.2) ∧
          IsLogLinearCombination α₁ α₂ Q₁ Q₂ Q (P₁ p.1) (P₂ p.2)
            (gibbsCondProbKernel (effectiveObjective h₁ h₂ (α₁ / lam₁) (α₂ / lam₂))
              (measurable_effectiveObjective hh₁ hh₂ (α₁ / lam₁) (α₂ / lam₂)) Q 1 p) := by
  refine ⟨isGibbsCondProbMeasure_gibbsCondProbKernel
    (measurable_effectiveObjective hh₁ hh₂ (α₁ / lam₁) (α₂ / lam₂)) one_ne_zero hZ, fun p ↦ ?_⟩
  have : SigmaFinite Q := sigmaFinite_of_integrable_exp (hZ p)
  rw [gibbsCondProbKernel_apply, inv_one]
  refine ⟨(logLinearCombination_gibbsProbMeasure α₁ α₂
      (hP₁.apply p.1) (hP₂.apply p.2) hQQ₁ hQQ₂).symm, ?_⟩
  exact isLogLinearCombination_gibbsMeasure hα₁ hα₂
    (hP₁.apply p.1) (hP₂.apply p.2) hQQ₁ hQQ₂ (hZ p)

end GlobalConditional

end Papers.arxiv_2609_19988
