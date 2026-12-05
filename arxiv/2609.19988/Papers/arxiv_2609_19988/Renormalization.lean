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

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Renormalization of Gibbs Probability Measures (`arXiv:2609.19988v1`)

Formalization of Section 3.1 of Bermudez, Perlaza, and Esnaola
(`arXiv:2609.19988v1`): the $(\alpha, Q_1, Q_2)$-renormalization of a probability measure, the
closure theorem showing that the $(\alpha, Q, Q_1)$-renormalization of an $(h, Q, \lambda)$-Gibbs
probability measure is an $(h, Q_1, \lambda/\alpha)$-Gibbs probability measure with zero relative
entropy gap, support concentration under $Q_1 \ll Q$, independent specializations for $Q_1 = Q$ and
$\alpha = 1$, variational characterizations for both $\lambda/\alpha > 0$ and $\lambda/\alpha < 0$,
and concrete real-line witnesses.

## Main declarations

- **Renormalization partition, measure, and predicate**:
  - `Papers.arxiv_2609_19988.renormalizationPartition`,
    `Papers.arxiv_2609_19988.renormalizationPartition_def`,
    `Papers.arxiv_2609_19988.renormalizationPartition_of_not_ae_pos`,
    `Papers.arxiv_2609_19988.renormalizationPartition_nonneg`,
    `Papers.arxiv_2609_19988.ae_pos_rnDeriv_of_renormalizationPartition_pos`,
    `Papers.arxiv_2609_19988.integrable_of_renormalizationPartition_pos`,
    `Papers.arxiv_2609_19988.neZero_of_renormalizationPartition_pos`: normalizing integral
    $\int (\mathrm{d}P/\mathrm{d}Q_1)^\alpha\,\mathrm{d}Q_2$.
  - `Papers.arxiv_2609_19988.renormalization`,
    `Papers.arxiv_2609_19988.renormalization_def`,
    `Papers.arxiv_2609_19988.renormalization_of_not_ae_pos`,
    `Papers.arxiv_2609_19988.renormalization_absolutelyContinuous`,
    `Papers.arxiv_2609_19988.isProbabilityMeasure_renormalization`,
    `Papers.arxiv_2609_19988.rnDeriv_renormalization_self`,
    `Papers.arxiv_2609_19988.support_renormalization_eq`,
    `Papers.arxiv_2609_19988.support_renormalization_eq_of_ac`: canonical
    $(\alpha, Q_1, Q_2)$-renormalized measure and its density and support API.
  - `Papers.arxiv_2609_19988.IsRenormalization`,
    `Papers.arxiv_2609_19988.isRenormalization_def`,
    `Papers.arxiv_2609_19988.isRenormalization_iff`,
    `Papers.arxiv_2609_19988.IsRenormalization.ae_pos_rnDeriv_of_neg`,
    `Papers.arxiv_2609_19988.IsRenormalization.ref_absolutelyContinuous_base_of_neg`,
    `Papers.arxiv_2609_19988.IsRenormalization.eq_renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization.unique`,
    `Papers.arxiv_2609_19988.isRenormalization_renormalization`,
    `Papers.arxiv_2609_19988.isRenormalization_iff_eq_renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization.ae_support_rnDeriv_eq`,
    `Papers.arxiv_2609_19988.IsRenormalization.support_eq`: renormalization predicate,
    uniqueness, and support characterizations.
- **Closure of Gibbs probability measures under renormalization**:
  - `Papers.arxiv_2609_19988.integrable_rnDeriv_rpow_iff_integrable_exp`,
    `Papers.arxiv_2609_19988.renormalizationPartition_eq_gibbsPartition`,
    `Papers.arxiv_2609_19988.renormalizationPartition_pos_iff`,
    `Papers.arxiv_2609_19988.renormalizationPartition_pos_iff'`: integrability and partition
    equivalence.
  - `Papers.arxiv_2609_19988.renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_renormalization`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_renormalization_of_integrable`,
    `Papers.arxiv_2609_19988.isRenormalization_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.IsRenormalization.eq_gibbsMeasure`,
    `Papers.arxiv_2609_19988.IsRenormalization.isGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.rnDeriv_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.IsRenormalization.rnDeriv_gibbsProbMeasure_ae_eq`,
    `Papers.arxiv_2609_19988.ae_support_rnDeriv_renormalization_gibbsProbMeasure_eq`,
    `Papers.arxiv_2609_19988.klDiv_renormalization_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.IsRenormalization.klDiv_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.support_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.ssubset_support_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.IsRenormalization.support_eq_of_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.IsRenormalization.ssubset_support_of_gibbsProbMeasure`: closure,
    Radon–Nikodym formula, zero relative entropy gap, and support concentration.
  - `Papers.arxiv_2609_19988.renormalization_gibbsProbMeasure_self`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_renormalization_self`,
    `Papers.arxiv_2609_19988.support_renormalization_gibbsProbMeasure_self`,
    `Papers.arxiv_2609_19988.renormalization_one_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_renormalization_one`,
    `Papers.arxiv_2609_19988.renormalization_one_gibbsProbMeasure_self`: $Q_1 = Q$ and
    $\alpha = 1$ specializations.
- **Variational characterizations for $\lambda/\alpha > 0$ and $\lambda/\alpha < 0$**:
  - `Papers.arxiv_2609_19988.variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_renormalization`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_eq_renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization.isGibbsMinimizer`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_renormalization`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_klDiv_renormalization`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_toReal_klDiv_renormalization`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_renormalization`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff_eq_renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization.isGibbsMaximizer`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy_renormalization`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_klDiv_renormalization`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_toReal_klDiv_renormalization`,
    `Papers.arxiv_2609_19988.integral_add_mul_klDiv_eq_renormalization_iff`,
    `Papers.arxiv_2609_19988.integral_add_mul_toReal_klDiv_eq_renormalization_iff`,
    `Papers.arxiv_2609_19988.IsGibbsMinimizer.renormalization_isGibbsMinimizer`,
    `Papers.arxiv_2609_19988.IsGibbsMinimizer.renormalization_isGibbsMaximizer`,
    `Papers.arxiv_2609_19988.IsGibbsMaximizer.renormalization_isGibbsMinimizer`,
    `Papers.arxiv_2609_19988.IsGibbsMaximizer.renormalization_isGibbsMaximizer`: variational
    characterization and transfer from original Gibbs optimizers.
- **Concrete real-line intended-domain witnesses and negative checks**:
  - `Papers.arxiv_2609_19988.renormalization_real_halfLine_witness`,
    `Papers.arxiv_2609_19988.not_isRenormalization_zero_alpha`,
    `Papers.arxiv_2609_19988.not_isRenormalization_dirac_volume`,
    `Papers.arxiv_2609_19988.not_isRenormalization_neg_alpha_real`,
    `Papers.arxiv_2609_19988.not_isRenormalization_neg_alpha_bool`.

## Source correspondence

- Section 3.1 in
  `ArXiv_BERMUDEZ_ITW2026.tex`:
  - Definition 2:
    `Papers.arxiv_2609_19988.renormalizationPartition`,
    `Papers.arxiv_2609_19988.renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization`,
    `Papers.arxiv_2609_19988.isRenormalization_iff_eq_renormalization`,
    `Papers.arxiv_2609_19988.IsRenormalization.unique`.
  - Theorem 1:
    `Papers.arxiv_2609_19988.integrable_rnDeriv_rpow_iff_integrable_exp`,
    `Papers.arxiv_2609_19988.renormalizationPartition_pos_iff`,
    `Papers.arxiv_2609_19988.renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_renormalization`,
    `Papers.arxiv_2609_19988.rnDeriv_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.klDiv_renormalization_gibbsMeasure_eq_zero`,
    `Papers.arxiv_2609_19988.support_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.ssubset_support_renormalization_gibbsProbMeasure`,
    `Papers.arxiv_2609_19988.renormalization_gibbsProbMeasure_self`,
    `Papers.arxiv_2609_19988.renormalization_one_gibbsProbMeasure`.
  - Variational characterizations:
    `Papers.arxiv_2609_19988.isGibbsMinimizer_renormalization`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_renormalization`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_renormalization`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy_renormalization`, and
    `InformationTheory.klDiv` forms.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

/-! ### Renormalization partition, measure, and predicate -/

section RenormalizationDef

variable {Y : Type*} [MeasurableSpace Y]

/-- Normalizing integral $\int \left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}(y)\right)^\alpha\,
\mathrm{d}Q_2(y)$ for the $(\alpha, Q_1, Q_2)$-renormalization of $P$. Evaluates to $0$ when
$\alpha < 0$ fails $0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$ $Q_2$-almost everywhere (where
$0^\alpha = +\infty$ makes the integral diverge). -/
noncomputable def renormalizationPartition (α : ℝ) (Q₁ Q₂ P : Measure Y) : ℝ :=
  by
    classical
    exact if (α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) then
      ∫ y, (P.rnDeriv Q₁ y).toReal ^ α ∂Q₂
    else 0

/-- Defining formula for `Papers.arxiv_2609_19988.renormalizationPartition` when negative powers
have $Q_2$-a.e. positive Radon–Nikodym derivative. -/
theorem renormalizationPartition_def {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hpos : α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) :
    renormalizationPartition α Q₁ Q₂ P = ∫ y, (P.rnDeriv Q₁ y).toReal ^ α ∂Q₂ := by
  classical
  unfold renormalizationPartition
  split_ifs
  rfl

/-- When $\alpha < 0$ and $0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$ fails on a $Q_2$-nonnull set,
`renormalizationPartition α Q₁ Q₂ P` takes the guarded default value zero. -/
theorem renormalizationPartition_of_not_ae_pos {α : ℝ} {Q₁ Q₂ P : Measure Y} (hα : α < 0)
    (hnot : ¬ ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) :
    renormalizationPartition α Q₁ Q₂ P = 0 := by
  classical
  simp [renormalizationPartition, hα, hnot]

/-- The renormalization partition integral is always nonnegative. -/
theorem renormalizationPartition_nonneg {α : ℝ} {Q₁ Q₂ P : Measure Y} :
    0 ≤ renormalizationPartition α Q₁ Q₂ P := by
  classical
  unfold renormalizationPartition
  split_ifs
  · exact integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α
  · exact le_rfl

/-- For the zero target reference measure $Q_2 = 0$, the renormalization partition integral is
zero. -/
@[simp, grind =]
theorem renormalizationPartition_zero_measure (α : ℝ) (Q₁ P : Measure Y) :
    renormalizationPartition α Q₁ 0 P = 0 := by
  rw [renormalizationPartition_def (fun _ ↦ by simp)]
  simp

/-- When $\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)^\alpha$ is not $Q_2$-integrable,
`renormalizationPartition α Q₁ Q₂ P` takes the default value zero. -/
theorem renormalizationPartition_of_not_integrable {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : ¬ Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂) :
    renormalizationPartition α Q₁ Q₂ P = 0 := by
  classical
  unfold renormalizationPartition
  split_ifs
  · exact integral_undef hZ
  · rfl

/-- Positivity of `renormalizationPartition α Q₁ Q₂ P` implies that negative exponents satisfy
$0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$ $Q_2$-almost everywhere. -/
theorem ae_pos_rnDeriv_of_renormalizationPartition_pos {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) :
    α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y := by
  intro hα
  by_contra hnot
  rw [renormalizationPartition_of_not_ae_pos hα hnot] at hZ
  exact lt_irrefl 0 hZ

/-- Positivity of `renormalizationPartition α Q₁ Q₂ P` implies $Q_2$-integrability of
$\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)^\alpha$. -/
theorem integrable_of_renormalizationPartition_pos {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) :
    Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ := by
  by_contra hnot
  rw [renormalizationPartition_of_not_integrable hnot] at hZ
  exact lt_irrefl 0 hZ

/-- Positivity of `renormalizationPartition α Q₁ Q₂ P` implies `NeZero Q₂`. -/
theorem neZero_of_renormalizationPartition_pos {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) : NeZero Q₂ :=
  ⟨fun h0 ↦ by simp [h0] at hZ⟩

/-- The canonical $(\alpha, Q_1, Q_2)$-renormalization of a measure $P$, defined as $Q_2$ weighted
by the normalized density $\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)^\alpha /
Z_{\alpha, Q_1, Q_2}(P)$ (evaluating to $0$ if the normalizing constant vanishes, fails to be
integrable, or has a divergent negative power on a $Q_2$-nonnull set). -/
noncomputable def renormalization (α : ℝ) (Q₁ Q₂ P : Measure Y) : Measure Y :=
  Q₂.withDensity fun y ↦
    ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P)

/-- Defining formula for `Papers.arxiv_2609_19988.renormalization`. -/
theorem renormalization_def (α : ℝ) (Q₁ Q₂ P : Measure Y) :
    renormalization α Q₁ Q₂ P =
      Q₂.withDensity fun y ↦
        ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) :=
  rfl

/-- For the zero target reference measure $Q_2 = 0$, `renormalization` is the zero measure. -/
@[simp, grind =]
theorem renormalization_zero_measure (α : ℝ) (Q₁ P : Measure Y) :
    renormalization α Q₁ 0 P = 0 := by
  simp [renormalization_def]

/-- When $\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)^\alpha$ is not $Q_2$-integrable,
`renormalization α Q₁ Q₂ P` is the zero measure. -/
theorem renormalization_of_not_integrable {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : ¬ Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂) :
    renormalization α Q₁ Q₂ P = 0 := by
  rw [renormalization_def, renormalizationPartition_of_not_integrable hZ]
  simp

/-- When $\alpha < 0$ and $0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$ fails on a $Q_2$-nonnull set,
`renormalization α Q₁ Q₂ P` is the zero measure. -/
theorem renormalization_of_not_ae_pos {α : ℝ} {Q₁ Q₂ P : Measure Y} (hα : α < 0)
    (hnot : ¬ ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) :
    renormalization α Q₁ Q₂ P = 0 := by
  rw [renormalization_def, renormalizationPartition_of_not_ae_pos hα hnot]
  simp

/-- The $(\alpha, Q_1, Q_2)$-renormalization of $P$ is always absolutely continuous with respect to
$Q_2$. -/
theorem renormalization_absolutelyContinuous (α : ℝ) (Q₁ Q₂ P : Measure Y) :
    renormalization α Q₁ Q₂ P ≪ Q₂ := by
  rw [renormalization_def]
  exact withDensity_absolutelyContinuous _ _

/-- When the renormalization partition integral is strictly positive and, if $\alpha < 0$,
$\frac{\mathrm{d}P}{\mathrm{d}Q_1} > 0$ $Q_2$-almost everywhere,
`renormalization α Q₁ Q₂ P` is a probability measure. -/
theorem isProbabilityMeasure_renormalization {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P)
    (hpos_neg : α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) :
    IsProbabilityMeasure (renormalization α Q₁ Q₂ P) := by
  have hInt : Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ :=
    integrable_of_renormalizationPartition_pos hZ
  have hInt_div :
      Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) Q₂ :=
    hInt.div_const _
  have hnn : 0 ≤ᵐ[Q₂]
      fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P :=
    ae_of_all _ fun _ ↦ div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α) hZ.le
  refine ⟨?_⟩
  rw [renormalization_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt_div hnn, integral_div,
    ← renormalizationPartition_def hpos_neg, div_self hZ.ne', ENNReal.ofReal_one]

/-- For any $\sigma$-finite measure $Q_2$, the Radon–Nikodym derivative of
`renormalization α Q₁ Q₂ P` with respect to $Q_2$ equals the normalized power density
$Q_2$-almost everywhere. -/
theorem rnDeriv_renormalization_self (α : ℝ) (Q₁ Q₂ P : Measure Y) [SigmaFinite Q₂] :
    (renormalization α Q₁ Q₂ P).rnDeriv Q₂ =ᵐ[Q₂]
      fun y ↦ ENNReal.ofReal
        ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) := by
  rw [renormalization_def]
  exact Measure.rnDeriv_withDensity Q₂
    ((((Measure.measurable_rnDeriv P Q₁).ennreal_toReal.pow_const α).div_const _).ennreal_ofReal)

/-- When the renormalization partition integral is strictly positive and
$\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)$ is finite and positive $Q_2$-almost everywhere,
`renormalization α Q₁ Q₂ P` has the same topological support as $Q_2$. -/
theorem support_renormalization_eq [TopologicalSpace Y] {α : ℝ} {Q₁ Q₂ P : Measure Y}
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P)
    (hpos : ∀ᵐ y ∂Q₂, 0 < (P.rnDeriv Q₁ y).toReal) :
    (renormalization α Q₁ Q₂ P).support = Q₂.support := by
  rw [renormalization_def]
  refine Measure.support_withDensity_eq ?_ ?_
  · exact ((((Measure.measurable_rnDeriv P Q₁).ennreal_toReal.pow_const
      α).div_const _).ennreal_ofReal).aemeasurable
  · filter_upwards [hpos] with y hy
    exact (ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos hy α) hZ)).ne'

/-- When $P$ and $Q_1$ are $\sigma$-finite, $P \ll Q_1$, $Q_2 \ll Q_1$, $Q_2 \ll P$, and the
renormalization partition integral is strictly positive, `renormalization α Q₁ Q₂ P` has the same
topological support as $Q_2$. -/
theorem support_renormalization_eq_of_ac [TopologicalSpace Y] {α : ℝ} {Q₁ Q₂ P : Measure Y}
    [SigmaFinite P] [SigmaFinite Q₁] (hPQ₁ : P ≪ Q₁) (hQ₂Q₁ : Q₂ ≪ Q₁) (hQ₂P : Q₂ ≪ P)
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) :
    (renormalization α Q₁ Q₂ P).support = Q₂.support := by
  have hlt : ∀ᵐ y ∂Q₂, P.rnDeriv Q₁ y < ∞ := hQ₂Q₁.ae_le (Measure.rnDeriv_lt_top P Q₁)
  have hpos : ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y := hQ₂P.ae_le (Measure.rnDeriv_pos hPQ₁)
  refine support_renormalization_eq hZ ?_
  filter_upwards [hlt, hpos] with y hlt_y hpos_y
  exact ENNReal.toReal_pos hpos_y.ne' hlt_y.ne

/-- A probability measure $R$ is the **$(\alpha, Q_1, Q_2)$-renormalization** of a probability
measure $P$ if $\alpha \neq 0$, $Q_1$ and $Q_2$ are $\sigma$-finite, $P \ll Q_1$, $Q_2 \ll Q_1$,
for $\alpha < 0$ we have $0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$ $Q_2$-almost everywhere (so
negative powers are genuinely well-defined $Q_2$-a.e. rather than hitting the real-power default
$0^\alpha = 0$), $0 < \int (\mathrm{d}P/\mathrm{d}Q_1)^\alpha\,\mathrm{d}Q_2 < \infty$,
$R \ll Q_2$, and $\frac{\mathrm{d}R}{\mathrm{d}Q_2}(y) =
(\frac{\mathrm{d}P}{\mathrm{d}Q_1}(y))^\alpha / \int (\frac{\mathrm{d}P}{\mathrm{d}Q_1})^\alpha
\,\mathrm{d}Q_2$ $Q_2$-almost everywhere. -/
def IsRenormalization (α : ℝ) (Q₁ Q₂ P R : Measure Y) : Prop :=
  α ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Q₂ ≪ Q₁ ∧
    (α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) ∧
    0 < renormalizationPartition α Q₁ Q₂ P ∧
    Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ ∧
    IsProbabilityMeasure R ∧ R ≪ Q₂ ∧
    R.rnDeriv Q₂ =ᵐ[Q₂]
      fun y ↦ ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P)

/-- Defining characterization of `Papers.arxiv_2609_19988.IsRenormalization`. -/
theorem isRenormalization_def (α : ℝ) (Q₁ Q₂ P R : Measure Y) :
    IsRenormalization α Q₁ Q₂ P R ↔
      α ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Q₂ ≪ Q₁ ∧
        (α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) ∧
        0 < renormalizationPartition α Q₁ Q₂ P ∧
        Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ ∧
        IsProbabilityMeasure R ∧ R ≪ Q₂ ∧
        R.rnDeriv Q₂ =ᵐ[Q₂]
          fun y ↦
            ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsRenormalization`. -/
@[simp, grind =]
theorem isRenormalization_iff {α : ℝ} {Q₁ Q₂ P R : Measure Y} :
    IsRenormalization α Q₁ Q₂ P R ↔
      α ≠ 0 ∧ SigmaFinite Q₁ ∧ SigmaFinite Q₂ ∧ IsProbabilityMeasure P ∧ P ≪ Q₁ ∧ Q₂ ≪ Q₁ ∧
        (α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y) ∧
        0 < renormalizationPartition α Q₁ Q₂ P ∧
        Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ ∧
        IsProbabilityMeasure R ∧ R ≪ Q₂ ∧
        R.rnDeriv Q₂ =ᵐ[Q₂]
          fun y ↦
            ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) :=
  Iff.rfl

/-- The power parameter $\alpha$ of a renormalization is nonzero. -/
theorem IsRenormalization.alpha_ne_zero {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : α ≠ 0 :=
  hR.1

/-- The first reference measure $Q_1$ of a renormalization is $\sigma$-finite. -/
theorem IsRenormalization.sigmaFinite_fst {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : SigmaFinite Q₁ :=
  hR.2.1

/-- The second reference measure $Q_2$ of a renormalization is $\sigma$-finite. -/
theorem IsRenormalization.sigmaFinite_snd {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : SigmaFinite Q₂ :=
  hR.2.2.1

/-- The base measure $P$ of a renormalization is a probability measure. -/
theorem IsRenormalization.isProbabilityMeasure_base {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : IsProbabilityMeasure P :=
  hR.2.2.2.1

/-- The base probability measure $P$ is absolutely continuous with respect to $Q_1$. -/
theorem IsRenormalization.base_absolutelyContinuous {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : P ≪ Q₁ :=
  hR.2.2.2.2.1

/-- The target reference measure $Q_2$ is absolutely continuous with respect to $Q_1$. -/
theorem IsRenormalization.absolutelyContinuous_ref {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : Q₂ ≪ Q₁ :=
  hR.2.2.2.2.2.1

/-- When $\alpha < 0$, the base density $\frac{\mathrm{d}P}{\mathrm{d}Q_1}$ is strictly positive
$Q_2$-almost everywhere (equivalently, $Q_2 \ll P$). -/
theorem IsRenormalization.ae_pos_rnDeriv_of_neg {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) (hα : α < 0) :
    ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y :=
  hR.2.2.2.2.2.2.1 hα

/-- When $\alpha < 0$, the target reference measure $Q_2$ is absolutely continuous with respect to
$P$. -/
theorem IsRenormalization.ref_absolutelyContinuous_base_of_neg {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) (hα : α < 0) : Q₂ ≪ P := by
  have : SigmaFinite Q₁ := hR.sigmaFinite_fst
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure_base
  refine Measure.AbsolutelyContinuous.mk fun s hs hmP ↦ ?_
  have h0 : Q₁.withDensity (P.rnDeriv Q₁) s = 0 := by
    rw [Measure.withDensity_rnDeriv_eq P Q₁ hR.base_absolutelyContinuous, hmP]
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff (Measure.measurable_rnDeriv P Q₁)] at h0
  have h_ae_s : ∀ᵐ y ∂Q₂.restrict s, P.rnDeriv Q₁ y = 0 :=
    (hR.absolutelyContinuous_ref.restrict s).ae_le h0
  have hpos_s : ∀ᵐ y ∂Q₂.restrict s, 0 < P.rnDeriv Q₁ y :=
    ae_restrict_of_ae (hR.ae_pos_rnDeriv_of_neg hα)
  have hfalse : ∀ᵐ y ∂Q₂.restrict s, False := by
    filter_upwards [h_ae_s, hpos_s] with y hy0 hypos
    exact hypos.ne' hy0
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply hs] using hfalse

/-- The renormalization partition integral is strictly positive. -/
theorem IsRenormalization.renormalizationPartition_pos {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : 0 < renormalizationPartition α Q₁ Q₂ P :=
  hR.2.2.2.2.2.2.2.1

/-- The power density $\left(\frac{\mathrm{d}P}{\mathrm{d}Q_1}\right)^\alpha$ is
$Q_2$-integrable. -/
theorem IsRenormalization.integrable_rnDeriv_rpow {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) :
    Integrable (fun y ↦ (P.rnDeriv Q₁ y).toReal ^ α) Q₂ :=
  hR.2.2.2.2.2.2.2.2.1

/-- Every $(\alpha, Q_1, Q_2)$-renormalization $R$ is a probability measure. -/
theorem IsRenormalization.isProbabilityMeasure {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : IsProbabilityMeasure R :=
  hR.2.2.2.2.2.2.2.2.2.1

/-- Every $(\alpha, Q_1, Q_2)$-renormalization $R$ is absolutely continuous with respect to $Q_2$.
-/
theorem IsRenormalization.absolutelyContinuous {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) : R ≪ Q₂ :=
  hR.2.2.2.2.2.2.2.2.2.2.1

/-- The Radon–Nikodym derivative $\frac{\mathrm{d}R}{\mathrm{d}Q_2}$ equals the normalized
power density $Q_2$-almost everywhere. -/
theorem IsRenormalization.rnDeriv_ae_eq {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) :
    R.rnDeriv Q₂ =ᵐ[Q₂]
      fun y ↦ ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) :=
  hR.2.2.2.2.2.2.2.2.2.2.2

/-- Any $(\alpha, Q_1, Q_2)$-renormalization of $P$ coincides with `renormalization α Q₁ Q₂ P`. -/
theorem IsRenormalization.eq_renormalization {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) :
    R = renormalization α Q₁ Q₂ P := by
  have : SigmaFinite Q₂ := hR.sigmaFinite_snd
  have : IsProbabilityMeasure R := hR.isProbabilityMeasure
  rw [← Measure.withDensity_rnDeriv_eq R Q₂ hR.absolutelyContinuous, renormalization_def]
  exact withDensity_congr_ae hR.rnDeriv_ae_eq

/-- Uniqueness of the $(\alpha, Q_1, Q_2)$-renormalization of a probability measure $P$. -/
theorem IsRenormalization.unique {α : ℝ} {Q₁ Q₂ P R₁ R₂ : Measure Y}
    (hR₁ : IsRenormalization α Q₁ Q₂ P R₁) (hR₂ : IsRenormalization α Q₁ Q₂ P R₂) :
    R₁ = R₂ :=
  hR₁.eq_renormalization.trans hR₂.eq_renormalization.symm

/-- Under the hypotheses of renormalization (including $0 < \frac{\mathrm{d}P}{\mathrm{d}Q_1}$
$Q_2$-a.e. when $\alpha < 0$), `renormalization α Q₁ Q₂ P` satisfies
`IsRenormalization α Q₁ Q₂ P`. -/
theorem isRenormalization_renormalization {α : ℝ} {Q₁ Q₂ P : Measure Y}
    [SigmaFinite Q₁] [SigmaFinite Q₂] [IsProbabilityMeasure P] (hα : α ≠ 0)
    (hPQ₁ : P ≪ Q₁) (hQ₂Q₁ : Q₂ ≪ Q₁)
    (hpos_neg : α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y)
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) :
    IsRenormalization α Q₁ Q₂ P (renormalization α Q₁ Q₂ P) :=
  ⟨hα, inferInstance, inferInstance, inferInstance, hPQ₁, hQ₂Q₁, hpos_neg, hZ,
    integrable_of_renormalizationPartition_pos hZ,
    isProbabilityMeasure_renormalization hZ hpos_neg,
    renormalization_absolutelyContinuous α Q₁ Q₂ P,
    rnDeriv_renormalization_self α Q₁ Q₂ P⟩

/-- Equivalence characterizing `IsRenormalization α Q₁ Q₂ P R` as equality with
`renormalization α Q₁ Q₂ P`. -/
theorem isRenormalization_iff_eq_renormalization {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    [SigmaFinite Q₁] [SigmaFinite Q₂] [IsProbabilityMeasure P] (hα : α ≠ 0)
    (hPQ₁ : P ≪ Q₁) (hQ₂Q₁ : Q₂ ≪ Q₁)
    (hpos_neg : α < 0 → ∀ᵐ y ∂Q₂, 0 < P.rnDeriv Q₁ y)
    (hZ : 0 < renormalizationPartition α Q₁ Q₂ P) :
    IsRenormalization α Q₁ Q₂ P R ↔ R = renormalization α Q₁ Q₂ P :=
  ⟨fun hR ↦ hR.eq_renormalization,
    fun hR ↦ hR ▸ isRenormalization_renormalization hα hPQ₁ hQ₂Q₁ hpos_neg hZ⟩

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity of an
$(\alpha, Q_1, Q_2)$-renormalization holds $Q_2$-almost everywhere on `Q₂.support`. -/
theorem IsRenormalization.ae_support_rnDeriv_eq [TopologicalSpace Y] [HereditarilyLindelofSpace Y]
    {α : ℝ} {Q₁ Q₂ P R : Measure Y} (hR : IsRenormalization α Q₁ Q₂ P R) :
    ∀ᵐ y ∂Q₂, y ∈ Q₂.support →
      R.rnDeriv Q₂ y =
        ENNReal.ofReal ((P.rnDeriv Q₁ y).toReal ^ α / renormalizationPartition α Q₁ Q₂ P) :=
  ae_support_iff_ae.mpr hR.rnDeriv_ae_eq

/-- Under positivity of $\frac{\mathrm{d}P}{\mathrm{d}Q_1}$ $Q_2$-almost everywhere, an
$(\alpha, Q_1, Q_2)$-renormalization $R$ has the same topological support as $Q_2$. -/
theorem IsRenormalization.support_eq [TopologicalSpace Y] {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) (hpos : ∀ᵐ y ∂Q₂, 0 < (P.rnDeriv Q₁ y).toReal) :
    R.support = Q₂.support := by
  rw [hR.eq_renormalization]
  exact support_renormalization_eq hR.renormalizationPartition_pos hpos

/-- When $Q_2 \ll P$, an $(\alpha, Q_1, Q_2)$-renormalization $R$ has the same topological
support as $Q_2$. -/
theorem IsRenormalization.support_eq_of_ac [TopologicalSpace Y] {α : ℝ} {Q₁ Q₂ P R : Measure Y}
    (hR : IsRenormalization α Q₁ Q₂ P R) (hQ₂P : Q₂ ≪ P) :
    R.support = Q₂.support := by
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure_base
  have : SigmaFinite Q₁ := hR.sigmaFinite_fst
  rw [hR.eq_renormalization]
  exact support_renormalization_eq_of_ac hR.base_absolutelyContinuous
    hR.absolutelyContinuous_ref hQ₂P hR.renormalizationPartition_pos

end RenormalizationDef

/-! ### Closure of Gibbs probability measures under renormalization -/

section RenormalizationGibbs

variable {X Y : Type*} [MeasurableSpace Y]

private lemma ae_toReal_rnDeriv_rpow_eq_of_isGibbsProbMeasure {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q) :
    (fun y ↦ (P.rnDeriv Q y).toReal ^ α) =ᵐ[Q₁]
      fun y ↦ (gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) ^ α)⁻¹ *
        Real.exp (-((lam / α)⁻¹ * h (x, y))) := by
  have hZ_pos : 0 < gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) := hP.gibbsPartition_pos
  filter_upwards [hQ₁Q.ae_le hP.rnDeriv_ae_eq] with y hy
  have hnn : 0 ≤ Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) :=
    div_nonneg (Real.exp_pos _).le hZ_pos.le
  rw [hy, ENNReal.toReal_ofReal hnn, Real.div_rpow (Real.exp_pos _).le hZ_pos.le,
    ← Real.exp_mul, div_eq_inv_mul]
  congr 2
  rw [inv_div, div_eq_mul_inv]
  ring

/-- For an $(h, Q, \lambda)$-Gibbs probability measure $P$ and a reference measure $Q_1 \ll Q$,
$\left(\frac{\mathrm{d}P}{\mathrm{d}Q}\right)^\alpha$ is $Q_1$-integrable if and only if
$\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$ is $Q_1$-integrable. -/
theorem integrable_rnDeriv_rpow_iff_integrable_exp {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    Integrable (fun y ↦ (P.rnDeriv Q y).toReal ^ α) Q₁ ↔
      Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁ := by
  have hc : (gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) ^ α)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.rpow_pos_of_pos hP.gibbsPartition_pos α).ne'
  rw [integrable_congr (ae_toReal_rnDeriv_rpow_eq_of_isGibbsProbMeasure hP α hQ₁Q),
    integrable_const_mul_iff hc.isUnit]

/-- For an $(h, Q, \lambda)$-Gibbs probability measure $P$ and any $Q_1 \ll Q$, the Radon–Nikodym
derivative $\frac{\mathrm{d}P}{\mathrm{d}Q}$ is strictly positive $Q_1$-almost everywhere. -/
theorem ae_pos_rnDeriv_of_isGibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q) :
    ∀ᵐ y ∂Q₁, 0 < P.rnDeriv Q y := by
  have hZ_pos : 0 < gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) := hP.gibbsPartition_pos
  filter_upwards [hQ₁Q.ae_le hP.rnDeriv_ae_eq] with y hy
  rw [hy, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) hZ_pos

/-- Factorization of the renormalization partition integral of an $(h, Q, \lambda)$-Gibbs
probability measure in terms of the target Gibbs partition function
$Z_{Q_1}((\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem renormalizationPartition_eq_gibbsPartition {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    renormalizationPartition α Q Q₁ P =
      (gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) ^ α)⁻¹ *
        gibbsPartition Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) := by
  rw [renormalizationPartition_def (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure hP hQ₁Q),
    integral_congr_ae (ae_toReal_rnDeriv_rpow_eq_of_isGibbsProbMeasure hP α hQ₁Q),
    integral_const_mul]
  exact congrArg _ (gibbsPartition_def _ _ _).symm

/-- Against a nonzero reference measure $Q_1 \ll Q$, the renormalization partition integral of an
$(h, Q, \lambda)$-Gibbs probability measure is strictly positive if and only if
$\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$ is $Q_1$-integrable. -/
theorem renormalizationPartition_pos_iff {h : X × Y → ℝ} {Q Q₁ : Measure Y} [NeZero Q₁]
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    0 < renormalizationPartition α Q Q₁ P ↔
      Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁ := by
  have hc : 0 < (gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) ^ α)⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos hP.gibbsPartition_pos α)
  rw [renormalizationPartition_eq_gibbsPartition hP α hQ₁Q, mul_pos_iff_of_pos_left hc,
    gibbsPartition_pos_iff]

/-- Equivalence characterizing positivity of the renormalization partition integral of an
$(h, Q, \lambda)$-Gibbs probability measure without assuming `NeZero Q₁` upfront. -/
theorem renormalizationPartition_pos_iff' {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    0 < renormalizationPartition α Q Q₁ P ↔
      NeZero Q₁ ∧ Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁ := by
  constructor
  · intro hZ
    have : NeZero Q₁ := neZero_of_renormalizationPartition_pos hZ
    exact ⟨this, (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ⟩
  · rintro ⟨hQ₁, hInt⟩
    have : NeZero Q₁ := hQ₁
    exact (renormalizationPartition_pos_iff hP α hQ₁Q).mpr hInt

/-- **Closure of Gibbs measures under renormalization**: for an $(h, Q, \lambda)$-Gibbs
probability measure $P$ and any $Q_1 \ll Q$, the $(\alpha, Q, Q_1)$-renormalization of $P$ equals
the exponentially tilted Gibbs measure `gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))`. -/
theorem renormalization_gibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    renormalization α Q Q₁ P = gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) := by
  have hc : (gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) ^ α)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.rpow_pos_of_pos hP.gibbsPartition_pos α).ne'
  ext s hs
  rw [renormalization_def, withDensity_apply _ hs,
    gibbsMeasure_apply' Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_toReal_rnDeriv_rpow_eq_of_isGibbsProbMeasure hP α hQ₁Q] with y hy
  rw [hy, renormalizationPartition_eq_gibbsPartition hP α hQ₁Q, mul_div_mul_left _ _ hc]

/-- When $P$ is an $(h, Q, \lambda)$-Gibbs probability measure, $\alpha \neq 0$, $Q_1 \ll Q$, and
the renormalization partition integral is strictly positive, `renormalization α Q Q₁ P` is an
$(h, Q_1, \lambda/\alpha)$-Gibbs probability measure. -/
theorem isGibbsProbMeasure_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ}
    {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hα : α ≠ 0) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) :
    IsGibbsProbMeasure h Q₁ (lam / α) x (renormalization α Q Q₁ P) := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q]
  exact isGibbsProbMeasure_gibbsMeasure (div_ne_zero hP.lam_ne_zero hα) hInt

/-- Equivalent form of `isGibbsProbMeasure_renormalization` assuming `NeZero Q₁` and
$Q_1$-integrability of $\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$. -/
theorem isGibbsProbMeasure_renormalization_of_integrable {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q₁] {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hα : α ≠ 0) (hQ₁Q : Q₁ ≪ Q)
    (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁) :
    IsGibbsProbMeasure h Q₁ (lam / α) x (renormalization α Q Q₁ P) :=
  isGibbsProbMeasure_renormalization hP hα hQ₁Q
    ((renormalizationPartition_pos_iff hP α hQ₁Q).mpr hZ₁)

/-- When $P$ is an $(h, Q, \lambda)$-Gibbs probability measure, $\alpha \neq 0$, $Q_1 \ll Q$, and
the renormalization partition integral is strictly positive, `renormalization α Q Q₁ P` satisfies
`IsRenormalization α Q Q₁ P` (with $\sigma$-finiteness of $Q_1$ deduced automatically). -/
theorem isRenormalization_renormalization_gibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hα : α ≠ 0)
    (hQ₁Q : Q₁ ≪ Q) (hZ : 0 < renormalizationPartition α Q Q₁ P) :
    IsRenormalization α Q Q₁ P (renormalization α Q Q₁ P) := by
  have hInt := ((renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ).2
  have : SigmaFinite Q := hP.sigmaFinite
  have : SigmaFinite Q₁ := sigmaFinite_of_integrable_exp hInt
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact isRenormalization_renormalization hα hP.absolutelyContinuous hQ₁Q
    (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure hP hQ₁Q) hZ

/-- Equivalent form of `isRenormalization_renormalization_gibbsProbMeasure` assuming `NeZero Q₁`
and $Q_1$-integrability of $\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$. -/
theorem isRenormalization_renormalization_gibbsProbMeasure_of_integrable {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} [NeZero Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hα : α ≠ 0) (hQ₁Q : Q₁ ≪ Q)
    (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁) :
    IsRenormalization α Q Q₁ P (renormalization α Q Q₁ P) :=
  isRenormalization_renormalization_gibbsProbMeasure hP hα hQ₁Q
    ((renormalizationPartition_pos_iff hP α hQ₁Q).mpr hZ₁)

/-- Any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure
$P$ coincides with `gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))`. -/
theorem IsRenormalization.eq_gibbsMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ}
    {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    R₁ = gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) :=
  hR₁.eq_renormalization.trans (renormalization_gibbsProbMeasure hP α hR₁.absolutelyContinuous_ref)

/-- Any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure
$P$ is an $(h, Q_1, \lambda/\alpha)$-Gibbs probability measure. -/
theorem IsRenormalization.isGibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ}
    {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    IsGibbsProbMeasure h Q₁ (lam / α) x R₁ := by
  rw [hR₁.eq_renormalization]
  exact isGibbsProbMeasure_renormalization hP hR₁.alpha_ne_zero
    hR₁.absolutelyContinuous_ref hR₁.renormalizationPartition_pos

/-- Radon–Nikodym identity for the $(\alpha, Q, Q_1)$-renormalization of an $(h, Q, \lambda)$-Gibbs
probability measure $P$ with respect to $Q_1$. -/
theorem rnDeriv_renormalization_gibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    (renormalization α Q Q₁ P).rnDeriv Q₁ =ᵐ[Q₁]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-((lam / α)⁻¹ * h (x, y))) /
          gibbsPartition Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) := by
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q]
  exact rnDeriv_gibbsMeasure_self Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))

/-- Equality of Radon–Nikodym derivatives of `renormalization α Q Q₁ P` and the renormalized Gibbs
measure `gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))` with respect to $Q_1$. -/
theorem rnDeriv_renormalization_gibbsProbMeasure_eq {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    (renormalization α Q Q₁ P).rnDeriv Q₁ =ᵐ[Q₁]
      (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))).rnDeriv Q₁ := by
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q]

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity of the renormalized Gibbs measure
holds $Q_1$-almost everywhere on `Q₁.support`. -/
theorem ae_support_rnDeriv_renormalization_gibbsProbMeasure_eq [TopologicalSpace Y]
    [HereditarilyLindelofSpace Y] {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q) :
    ∀ᵐ y ∂Q₁, y ∈ Q₁.support →
      (renormalization α Q Q₁ P).rnDeriv Q₁ y =
        ENNReal.ofReal (Real.exp (-((lam / α)⁻¹ * h (x, y))) /
          gibbsPartition Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) :=
  ae_support_iff_ae.mpr (rnDeriv_renormalization_gibbsProbMeasure hP α hQ₁Q)

/-- Radon–Nikodym identity for any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an
$(h, Q, \lambda)$-Gibbs probability measure $P$ with respect to $Q_1$. -/
theorem IsRenormalization.rnDeriv_gibbsProbMeasure_ae_eq {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    R₁.rnDeriv Q₁ =ᵐ[Q₁]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-((lam / α)⁻¹ * h (x, y))) /
          gibbsPartition Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) := by
  rw [hR₁.eq_renormalization]
  exact rnDeriv_renormalization_gibbsProbMeasure hP α hR₁.absolutelyContinuous_ref

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity for any
$(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure $P$
holds $Q_1$-almost everywhere on `Q₁.support`. -/
theorem IsRenormalization.ae_support_rnDeriv_gibbsProbMeasure_eq [TopologicalSpace Y]
    [HereditarilyLindelofSpace Y] {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ} {x : X}
    {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    ∀ᵐ y ∂Q₁, y ∈ Q₁.support →
      R₁.rnDeriv Q₁ y =
        ENNReal.ofReal (Real.exp (-((lam / α)⁻¹ * h (x, y))) /
          gibbsPartition Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) :=
  ae_support_iff_ae.mpr (hR₁.rnDeriv_gibbsProbMeasure_ae_eq hP)

/-- The Kullback–Leibler divergence from `renormalization α Q Q₁ P` to the
$(h, Q_1, \lambda/\alpha)$-Gibbs probability measure vanishes. -/
theorem klDiv_renormalization_gibbsMeasure_eq_zero {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ)
    (hQ₁Q : Q₁ ≪ Q) :
    InformationTheory.klDiv (renormalization α Q Q₁ P)
      (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) = 0 := by
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q, InformationTheory.klDiv_self]

/-- The Kullback–Leibler divergence from any $(\alpha, Q, Q_1)$-renormalization $R_1$ of $P$ to
the $(h, Q_1, \lambda/\alpha)$-Gibbs probability measure vanishes. -/
theorem IsRenormalization.klDiv_gibbsMeasure_eq_zero {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    InformationTheory.klDiv R₁ (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) = 0 := by
  rw [hR₁.eq_gibbsMeasure hP, InformationTheory.klDiv_self]

/-- Under $Q_1$-integrability of $\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$, the topological
support of `renormalization α Q Q₁ P` equals `Q₁.support`. -/
theorem support_renormalization_gibbsProbMeasure_of_integrable [TopologicalSpace Y]
    {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q)
    (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁) :
    (renormalization α Q Q₁ P).support = Q₁.support := by
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q, support_gibbsMeasure_eq hZ₁]

/-- Under positivity of `renormalizationPartition α Q Q₁ P`, the topological support of
`renormalization α Q Q₁ P` equals `Q₁.support`. -/
theorem support_renormalization_gibbsProbMeasure [TopologicalSpace Y]
    {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) :
    (renormalization α Q Q₁ P).support = Q₁.support :=
  support_renormalization_gibbsProbMeasure_of_integrable hP α hQ₁Q
    ((renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ).2

/-- **Support concentration under renormalization** (integrability form): if
`Q₁.support ⊂ Q.support`, then `(renormalization α Q Q₁ P).support = Q₁.support ⊂ Q.support =
P.support`. -/
theorem ssubset_support_renormalization_gibbsProbMeasure_of_integrable [TopologicalSpace Y]
    {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q)
    (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁)
    (hss : Q₁.support ⊂ Q.support) :
    (renormalization α Q Q₁ P).support ⊂ P.support := by
  rw [support_renormalization_gibbsProbMeasure_of_integrable hP α hQ₁Q hZ₁, hP.support_eq]
  exact hss

/-- **Support concentration under renormalization**: if `Q₁.support ⊂ Q.support` and
`0 < renormalizationPartition α Q Q₁ P`, then `(renormalization α Q Q₁ P).support ⊂ P.support`. -/
theorem ssubset_support_renormalization_gibbsProbMeasure [TopologicalSpace Y]
    {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hss : Q₁.support ⊂ Q.support) :
    (renormalization α Q Q₁ P).support ⊂ P.support :=
  ssubset_support_renormalization_gibbsProbMeasure_of_integrable hP α hQ₁Q
    ((renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ).2 hss

/-- Any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure
has the same topological support as $Q_1$. -/
theorem IsRenormalization.support_eq_of_gibbsProbMeasure [TopologicalSpace Y] {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} {lam α : ℝ} {x : X} {P R₁ : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hR₁ : IsRenormalization α Q Q₁ P R₁) :
    R₁.support = Q₁.support := by
  rw [hR₁.eq_renormalization]
  exact support_renormalization_gibbsProbMeasure hP α hR₁.absolutelyContinuous_ref
    hR₁.renormalizationPartition_pos

/-- **Support concentration under renormalization** (for any `IsRenormalization` $R_1$): if
`Q₁.support ⊂ Q.support`, then `R₁.support = Q₁.support ⊂ Q.support = P.support`. -/
theorem IsRenormalization.ssubset_support_of_gibbsProbMeasure [TopologicalSpace Y] {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} {lam α : ℝ} {x : X} {P R₁ : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hR₁ : IsRenormalization α Q Q₁ P R₁)
    (hss : Q₁.support ⊂ Q.support) :
    R₁.support ⊂ P.support := by
  rw [hR₁.support_eq_of_gibbsProbMeasure hP, hP.support_eq]
  exact hss

/-- Specialization $Q_1 = Q$: renormalization with unchanged reference measure changes only the
regularization factor from $\lambda$ to $\lambda/\alpha$. -/
theorem renormalization_gibbsProbMeasure_self {h : X × Y → ℝ} {Q : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (α : ℝ) :
    renormalization α Q Q P = gibbsMeasure Q (lam / α)⁻¹ (fun y ↦ h (x, y)) :=
  renormalization_gibbsProbMeasure hP α Measure.AbsolutelyContinuous.rfl

/-- Specialization $Q_1 = Q$ (Gibbs predicate form): when $\alpha \neq 0$ and the renormalization
partition integral is positive, `renormalization α Q Q P` is an $(h, Q, \lambda/\alpha)$-Gibbs
probability measure. -/
theorem isGibbsProbMeasure_renormalization_self {h : X × Y → ℝ} {Q : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hα : α ≠ 0)
    (hZ : 0 < renormalizationPartition α Q Q P) :
    IsGibbsProbMeasure h Q (lam / α) x (renormalization α Q Q P) :=
  isGibbsProbMeasure_renormalization hP hα Measure.AbsolutelyContinuous.rfl hZ

/-- Specialization $Q_1 = Q$ (support preservation): under `0 < renormalizationPartition α Q Q P`,
`renormalization α Q Q P` preserves the topological support of $P$. -/
theorem support_renormalization_gibbsProbMeasure_self [TopologicalSpace Y] {h : X × Y → ℝ}
    {Q : Measure Y} {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (α : ℝ) (hZ : 0 < renormalizationPartition α Q Q P) :
    (renormalization α Q Q P).support = P.support := by
  rw [support_renormalization_gibbsProbMeasure hP α Measure.AbsolutelyContinuous.rfl hZ,
    hP.support_eq]

/-- Specialization $\alpha = 1$: renormalization with exponent $1$ changes only the reference
measure from $Q$ to $Q_1$, keeping the regularization factor $\lambda$. -/
theorem renormalization_one_gibbsProbMeasure {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q) :
    renormalization 1 Q Q₁ P = gibbsMeasure Q₁ lam⁻¹ (fun y ↦ h (x, y)) := by
  simpa using renormalization_gibbsProbMeasure hP 1 hQ₁Q

/-- Specialization $\alpha = 1$ (Gibbs predicate form): when
`0 < renormalizationPartition 1 Q Q₁ P`, `renormalization 1 Q Q₁ P` is an
$(h, Q_1, \lambda)$-Gibbs probability measure. -/
theorem isGibbsProbMeasure_renormalization_one {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition 1 Q Q₁ P) :
    IsGibbsProbMeasure h Q₁ lam x (renormalization 1 Q Q₁ P) := by
  simpa using isGibbsProbMeasure_renormalization hP one_ne_zero hQ₁Q hZ

/-- Joint specialization $\alpha = 1$ and $Q_1 = Q$: renormalization leaves $P$ unchanged. -/
theorem renormalization_one_gibbsProbMeasure_self {h : X × Y → ℝ} {Q : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    renormalization 1 Q Q P = P := by
  rw [renormalization_one_gibbsProbMeasure hP Measure.AbsolutelyContinuous.rfl,
    ← hP.eq_gibbsMeasure]

end RenormalizationGibbs

/-! ### Variational characterizations of renormalized Gibbs measures -/

section RenormalizationVariational

variable {X Y : Type*} [MeasurableSpace Y]

/-- At effective regularization $\lambda/\alpha \neq 0$, whenever $h(x, \cdot)$ is integrable
against `renormalization α Q Q₁ P` and `0 < renormalizationPartition α Q Q₁ P`, its variational
free energy equals the Helmholtz free energy $F_{Q_1}((\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hlam_div : lam / α ≠ 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) =
      (helmholtzFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) : EReal) := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH ⊢
  rcases lt_or_gt_of_ne hlam_div with hneg | hpos
  · exact variationalFreeEnergy_gibbsMeasure_of_neg (inv_lt_zero.mpr hneg) hInt hH
  · exact variationalFreeEnergy_gibbsMeasure (inv_pos.mpr hpos) hInt hH

/-- **Variational characterization ($\lambda/\alpha > 0$)**: when $\lambda/\alpha > 0$,
$Q_1 \ll Q$, $0 < Z_{\alpha, Q, Q_1}(P)$, and $h(x, \cdot)$ is integrable against
`renormalization α Q Q₁ P`, the renormalization is a Gibbs minimizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem isGibbsMinimizer_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) := by
  have hα : α ≠ 0 := by rintro rfl; simp at hpos
  exact (isGibbsProbMeasure_renormalization hP hα hQ₁Q hZ).isGibbsMinimizer hpos hH

/-- Equivalent form of `isGibbsMinimizer_renormalization` assuming `NeZero Q₁` and
$Q_1$-integrability of $\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$. -/
theorem isGibbsMinimizer_renormalization_of_integrable {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q₁] {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁)
    (hpos : 0 < lam / α) (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMinimizer_renormalization hP hQ₁Q
    ((renormalizationPartition_pos_iff hP α hQ₁Q).mpr hZ₁) hpos hH

/-- Uniqueness of the Gibbs minimizer when $\lambda/\alpha > 0$: $\mu$ is a Gibbs minimizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$ if and only if
$\mu = \mathrm{renormalization}\ \alpha\ Q\ Q_1\ P$. -/
theorem isGibbsMinimizer_iff_eq_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P μ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) μ ↔ μ = renormalization α Q Q₁ P := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH ⊢
  exact isGibbsMinimizer_iff_eq_gibbsMeasure (inv_pos.mpr hpos) hInt hH

/-- **Variational principle on $\triangle_{Q_1}(Y)$ ($\lambda/\alpha > 0$)**: the minimum of
`variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))` over $\{ \mu \in \triangle_{Q_1}(Y)
\mid h(x, \cdot) \in L^1(\mu) \}$ is attained at `renormalization α Q Q₁ P`. -/
theorem isLeast_variationalFreeEnergy_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsLeast
      ((variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) ''
        {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ})
      (variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy hP hQ₁Q hZ hpos.ne' hH]
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH
  exact isLeast_variationalFreeEnergy_ac hpos hInt hH

/-- **Probability-reference variational principle ($\lambda/\alpha > 0$, `EReal` form)**: when
$Q_1$ is a probability measure and $\lambda/\alpha > 0$, `renormalization α Q Q₁ P` minimizes
$\int h(x, y)\,\mathrm{d}\mu(y) + \frac{\lambda}{\alpha} D_{\mathrm{KL}}(\mu \Vert Q_1)$ over
$\{ \mu \in \triangle_{Q_1}(Y) \mid h(x, \cdot) \in L^1(\mu) \}$. -/
theorem isLeast_integral_add_mul_klDiv_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsLeast
      ((fun μ : Measure Y ↦
          ((∫ y, h (x, y) ∂μ : ℝ) : EReal) +
            ((lam / α : ℝ) : EReal) * (InformationTheory.klDiv μ Q₁ : EReal)) ''
        {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ})
      (((∫ y, h (x, y) ∂(renormalization α Q Q₁ P) : ℝ) : EReal) +
        ((lam / α : ℝ) : EReal) *
          (InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁ : EReal)) := by
  have : IsProbabilityMeasure (renormalization α Q Q₁ P) :=
    isProbabilityMeasure_renormalization hZ (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure hP hQ₁Q)
  rw [← variationalFreeEnergy_inv_eq_integral_add_klDiv (lam / α) hH,
    variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy hP hQ₁Q hZ hpos.ne' hH]
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH
  exact isLeast_integral_add_mul_klDiv_ac hpos hInt hH

private lemma integral_add_mul_toReal_klDiv_renormalization_eq {h : X × Y → ℝ}
    {Q Q₁ : Measure Y} [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hlam_div : lam / α ≠ 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    ∫ y, h (x, y) ∂(renormalization α Q Q₁ P) +
        (lam / α) * (InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁).toReal =
      helmholtzFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) := by
  have : IsProbabilityMeasure (renormalization α Q Q₁ P) :=
    isProbabilityMeasure_renormalization hZ (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure hP hQ₁Q)
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  have hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) := by
    rwa [← renormalization_gibbsProbMeasure hP α hQ₁Q]
  have hkl : InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁ ≠ ∞ := by
    rw [renormalization_gibbsProbMeasure hP α hQ₁Q]
    exact klDiv_gibbsMeasure_ref_ne_top hInt hHg
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hlam_div hInt hH hkl
  rw [← renormalization_gibbsProbMeasure hP α hQ₁Q, InformationTheory.klDiv_self,
    ENNReal.toReal_zero, mul_zero, sub_eq_zero] at hgap
  exact hgap

/-- **Probability-reference variational principle ($\lambda/\alpha > 0$, `ℝ` form)**: when $Q_1$
is a probability measure and $\lambda/\alpha > 0$, `renormalization α Q Q₁ P` minimizes
$\int h(x, y)\,\mathrm{d}\mu(y) + \frac{\lambda}{\alpha} D_{\mathrm{KL}}(\mu \Vert Q_1)$ over
$\{ \mu \in \triangle_{Q_1}(Y) \mid h(x, \cdot) \in L^1(\mu),\
D_{\mathrm{KL}}(\mu \Vert Q_1) < \infty \}$. -/
theorem isLeast_integral_add_mul_toReal_klDiv_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsLeast
      ((fun μ : Measure Y ↦
          ∫ y, h (x, y) ∂μ + (lam / α) * (InformationTheory.klDiv μ Q₁).toReal) ''
        {μ : Measure Y |
          IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ ∧
            InformationTheory.klDiv μ Q₁ ≠ ∞})
      (∫ y, h (x, y) ∂(renormalization α Q Q₁ P) +
        (lam / α) * (InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁).toReal) := by
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  have hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) := by
    rwa [← renormalization_gibbsProbMeasure hP α hQ₁Q]
  rw [integral_add_mul_toReal_klDiv_renormalization_eq hP hQ₁Q hZ hpos.ne' hH]
  exact isLeast_integral_add_mul_toReal_klDiv_ac hpos hInt hHg

/-- **Variational characterization ($\lambda/\alpha < 0$)**: when $\lambda/\alpha < 0$,
$Q_1 \ll Q$, $0 < Z_{\alpha, Q, Q_1}(P)$, and $h(x, \cdot)$ is integrable against
`renormalization α Q Q₁ P`, the renormalization is a Gibbs maximizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem isGibbsMaximizer_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) := by
  have hα : α ≠ 0 := by rintro rfl; simp at hneg
  exact (isGibbsProbMeasure_renormalization hP hα hQ₁Q hZ).isGibbsMaximizer hneg hH

/-- Equivalent form of `isGibbsMaximizer_renormalization` assuming `NeZero Q₁` and
$Q_1$-integrability of $\exp(-(\lambda/\alpha)^{-1} h(x, \cdot))$. -/
theorem isGibbsMaximizer_renormalization_of_integrable {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q₁] {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : Integrable (fun y ↦ Real.exp (-((lam / α)⁻¹ * h (x, y)))) Q₁)
    (hneg : lam / α < 0) (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMaximizer_renormalization hP hQ₁Q
    ((renormalizationPartition_pos_iff hP α hQ₁Q).mpr hZ₁) hneg hH

/-- Uniqueness of the Gibbs maximizer when $\lambda/\alpha < 0$: $\mu$ is a Gibbs maximizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$ if and only if
$\mu = \mathrm{renormalization}\ \alpha\ Q\ Q_1\ P$. -/
theorem isGibbsMaximizer_iff_eq_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P μ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) μ ↔ μ = renormalization α Q Q₁ P := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH ⊢
  exact isGibbsMaximizer_iff_eq_gibbsMeasure (inv_lt_zero.mpr hneg) hInt hH

/-- **Variational principle on $\triangle_{Q_1}(Y)$ ($\lambda/\alpha < 0$)**: the maximum of
`variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))` over $\{ \mu \in \triangle_{Q_1}(Y)
\mid h(x, \cdot) \in L^1(\mu) \}$ is attained at `renormalization α Q Q₁ P`. -/
theorem isGreatest_variationalFreeEnergy_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    {lam α : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGreatest
      ((variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) ''
        {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ})
      (variationalFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) := by
  obtain ⟨hQ₁, hInt⟩ := (renormalizationPartition_pos_iff' hP α hQ₁Q).mp hZ
  have : NeZero Q₁ := hQ₁
  rw [variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy hP hQ₁Q hZ hneg.ne hH]
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH
  exact isGreatest_variationalFreeEnergy_ac hneg hInt hH

/-- **Probability-reference variational principle ($\lambda/\alpha < 0$, `EReal` form)**: when
$Q_1$ is a probability measure and $\lambda/\alpha < 0$, `renormalization α Q Q₁ P` maximizes
$\int h(x, y)\,\mathrm{d}\mu(y) + \frac{\lambda}{\alpha} D_{\mathrm{KL}}(\mu \Vert Q_1)$ over
$\{ \mu \in \triangle_{Q_1}(Y) \mid h(x, \cdot) \in L^1(\mu) \}$. -/
theorem isGreatest_integral_add_mul_klDiv_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGreatest
      ((fun μ : Measure Y ↦
          ((∫ y, h (x, y) ∂μ : ℝ) : EReal) +
            ((lam / α : ℝ) : EReal) * (InformationTheory.klDiv μ Q₁ : EReal)) ''
        {μ : Measure Y | IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ})
      (((∫ y, h (x, y) ∂(renormalization α Q Q₁ P) : ℝ) : EReal) +
        ((lam / α : ℝ) : EReal) *
          (InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁ : EReal)) := by
  have : IsProbabilityMeasure (renormalization α Q Q₁ P) :=
    isProbabilityMeasure_renormalization hZ (fun _ ↦ ae_pos_rnDeriv_of_isGibbsProbMeasure hP hQ₁Q)
  rw [← variationalFreeEnergy_inv_eq_integral_add_klDiv (lam / α) hH,
    variationalFreeEnergy_renormalization_eq_helmholtzFreeEnergy hP hQ₁Q hZ hneg.ne hH]
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q] at hH
  exact isGreatest_integral_add_mul_klDiv_ac hneg hInt hH

/-- **Probability-reference variational principle ($\lambda/\alpha < 0$, `ℝ` form)**: when $Q_1$
is a probability measure and $\lambda/\alpha < 0$, `renormalization α Q Q₁ P` maximizes
$\int h(x, y)\,\mathrm{d}\mu(y) + \frac{\lambda}{\alpha} D_{\mathrm{KL}}(\mu \Vert Q_1)$ over
$\{ \mu \in \triangle_{Q_1}(Y) \mid h(x, \cdot) \in L^1(\mu),\
D_{\mathrm{KL}}(\mu \Vert Q_1) < \infty \}$. -/
theorem isGreatest_integral_add_mul_toReal_klDiv_renormalization {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGreatest
      ((fun μ : Measure Y ↦
          ∫ y, h (x, y) ∂μ + (lam / α) * (InformationTheory.klDiv μ Q₁).toReal) ''
        {μ : Measure Y |
          IsProbabilityMeasure μ ∧ μ ≪ Q₁ ∧ Integrable (fun y ↦ h (x, y)) μ ∧
            InformationTheory.klDiv μ Q₁ ≠ ∞})
      (∫ y, h (x, y) ∂(renormalization α Q Q₁ P) +
        (lam / α) * (InformationTheory.klDiv (renormalization α Q Q₁ P) Q₁).toReal) := by
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  have hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y))) := by
    rwa [← renormalization_gibbsProbMeasure hP α hQ₁Q]
  rw [integral_add_mul_toReal_klDiv_renormalization_eq hP hQ₁Q hZ hneg.ne hH]
  exact isGreatest_integral_add_mul_toReal_klDiv_ac hneg hInt hHg

/-- Any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure
$P$ with $\lambda/\alpha > 0$ and $R_1$-integrable $h(x, \cdot)$ is a Gibbs minimizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsRenormalization.isGibbsMinimizer {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ}
    {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) (hpos : 0 < lam / α)
    (hH : Integrable (fun y ↦ h (x, y)) R₁) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) R₁ :=
  (hR₁.isGibbsProbMeasure hP).isGibbsMinimizer hpos hH

/-- Any $(\alpha, Q, Q_1)$-renormalization $R_1$ of an $(h, Q, \lambda)$-Gibbs probability measure
$P$ with $\lambda/\alpha < 0$ and $R_1$-integrable $h(x, \cdot)$ is a Gibbs maximizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsRenormalization.isGibbsMaximizer {h : X × Y → ℝ} {Q Q₁ : Measure Y} {lam α : ℝ}
    {x : X} {P R₁ : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P)
    (hR₁ : IsRenormalization α Q Q₁ P R₁) (hneg : lam / α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) R₁) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) R₁ :=
  (hR₁.isGibbsProbMeasure hP).isGibbsMaximizer hneg hH

/-- Unique attainment at `renormalization α Q Q₁ P` in the `EReal`-valued probability-reference
variational problem for any nonzero effective regularization $\lambda/\alpha \neq 0$. -/
theorem integral_add_mul_klDiv_eq_renormalization_iff {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P μ : Measure Y} [IsProbabilityMeasure μ]
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hlam_div : lam / α ≠ 0)
    (hHμ : Integrable (fun y ↦ h (x, y)) μ) :
    ((∫ y, h (x, y) ∂μ : ℝ) : EReal) +
        ((lam / α : ℝ) : EReal) * (InformationTheory.klDiv μ Q₁ : EReal) =
      (helmholtzFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) : EReal) ↔
      μ = renormalization α Q Q₁ P := by
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q]
  exact integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff hlam_div hInt hHμ

/-- Unique attainment at `renormalization α Q Q₁ P` in the `ℝ`-valued probability-reference
variational problem for any nonzero effective regularization $\lambda/\alpha \neq 0$. -/
theorem integral_add_mul_toReal_klDiv_eq_renormalization_iff {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [IsProbabilityMeasure Q₁] {lam α : ℝ} {x : X} {P μ : Measure Y} [IsProbabilityMeasure μ]
    (hP : IsGibbsProbMeasure h Q lam x P) (hQ₁Q : Q₁ ≪ Q)
    (hZ : 0 < renormalizationPartition α Q Q₁ P) (hlam_div : lam / α ≠ 0)
    (hHμ : Integrable (fun y ↦ h (x, y)) μ) (hkl : InformationTheory.klDiv μ Q₁ ≠ ∞) :
    ∫ y, h (x, y) ∂μ + (lam / α) * (InformationTheory.klDiv μ Q₁).toReal =
      helmholtzFreeEnergy Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) ↔
      μ = renormalization α Q Q₁ P := by
  have hInt := (renormalizationPartition_pos_iff hP α hQ₁Q).mp hZ
  rw [renormalization_gibbsProbMeasure hP α hQ₁Q]
  exact integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff hlam_div hInt hHμ hkl

/-- Transfer of Gibbs variational optimality ($\lambda > 0$, $\alpha > 0$): renormalizing a
Gibbs minimizer for $(Q, \lambda^{-1}, h(x, \cdot))$ yields a Gibbs minimizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsGibbsMinimizer.renormalization_isGibbsMinimizer {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q] {lam α : ℝ} {x : X} {P : Measure Y}
    (hmin : IsGibbsMinimizer Q lam⁻¹ (fun y ↦ h (x, y)) P)
    (hlam : 0 < lam) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))))
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : 0 < renormalizationPartition α Q Q₁ P) (hα : 0 < α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMinimizer_renormalization
    ((isGibbsMinimizer_iff_isGibbsProbMeasure hlam hZ hHg).mp hmin)
    hQ₁Q hZ₁ (div_pos hlam hα) hH

/-- Sign-flipping transfer of Gibbs variational optimality ($\lambda > 0$, $\alpha < 0$):
renormalizing a Gibbs minimizer for $(Q, \lambda^{-1}, h(x, \cdot))$ by $\alpha < 0$ yields a
Gibbs maximizer for $(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsGibbsMinimizer.renormalization_isGibbsMaximizer {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q] {lam α : ℝ} {x : X} {P : Measure Y}
    (hmin : IsGibbsMinimizer Q lam⁻¹ (fun y ↦ h (x, y)) P)
    (hlam : 0 < lam) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))))
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : 0 < renormalizationPartition α Q Q₁ P) (hα : α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMaximizer_renormalization
    ((isGibbsMinimizer_iff_isGibbsProbMeasure hlam hZ hHg).mp hmin)
    hQ₁Q hZ₁ (div_neg_of_pos_of_neg hlam hα) hH

/-- Sign-flipping transfer of Gibbs variational optimality ($\lambda < 0$, $\alpha < 0$):
renormalizing a Gibbs maximizer for $(Q, \lambda^{-1}, h(x, \cdot))$ by $\alpha < 0$ yields a
Gibbs minimizer for $(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsGibbsMaximizer.renormalization_isGibbsMinimizer {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q] {lam α : ℝ} {x : X} {P : Measure Y}
    (hmax : IsGibbsMaximizer Q lam⁻¹ (fun y ↦ h (x, y)) P)
    (hlam : lam < 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))))
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : 0 < renormalizationPartition α Q Q₁ P) (hα : α < 0)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMinimizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMinimizer_renormalization
    ((isGibbsMaximizer_iff_isGibbsProbMeasure hlam hZ hHg).mp hmax)
    hQ₁Q hZ₁ (div_pos_of_neg_of_neg hlam hα) hH

/-- Transfer of Gibbs variational optimality ($\lambda < 0$, $\alpha > 0$): renormalizing a
Gibbs maximizer for $(Q, \lambda^{-1}, h(x, \cdot))$ yields a Gibbs maximizer for
$(Q_1, (\lambda/\alpha)^{-1}, h(x, \cdot))$. -/
theorem IsGibbsMaximizer.renormalization_isGibbsMaximizer {h : X × Y → ℝ} {Q Q₁ : Measure Y}
    [NeZero Q] {lam α : ℝ} {x : X} {P : Measure Y}
    (hmax : IsGibbsMaximizer Q lam⁻¹ (fun y ↦ h (x, y)) P)
    (hlam : lam < 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))))
    (hQ₁Q : Q₁ ≪ Q) (hZ₁ : 0 < renormalizationPartition α Q Q₁ P) (hα : 0 < α)
    (hH : Integrable (fun y ↦ h (x, y)) (renormalization α Q Q₁ P)) :
    IsGibbsMaximizer Q₁ (lam / α)⁻¹ (fun y ↦ h (x, y)) (renormalization α Q Q₁ P) :=
  isGibbsMaximizer_renormalization
    ((isGibbsMaximizer_iff_isGibbsProbMeasure hlam hZ hHg).mp hmax)
    hQ₁Q hZ₁ (div_neg_of_neg_of_pos hlam hα) hH

end RenormalizationVariational

/-! ### Concrete real-line intended-domain witnesses and negative checks -/

section RealLineWitnesses

private lemma neZero_volume_real : NeZero (volume : Measure ℝ) :=
  ⟨fun h ↦ by
    have h01 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h]
    simp at h01⟩

private lemma neZero_volume_restrict_Ici :
    NeZero ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) :=
  ⟨fun h ↦ by
    have h01 : ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) (Set.Ioo 0 1) = 0 := by
      simp [h]
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self)] at h01
    simp at h01⟩

private lemma integrable_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-(c * (y - x) ^ 2))) volume := by
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  exact hg.comp_sub_right x

private lemma integrable_sq_sub_gibbsMeasure_halfLine (x : ℝ) :
    Integrable (fun y : ℝ ↦ (y - x) ^ 2)
      (gibbsMeasure ((volume : Measure ℝ).restrict (Set.Ici 0)) (2 / 3 : ℝ)⁻¹
        (fun y ↦ (y - x) ^ 2)) := by
  have hZ₁ : Integrable (fun y : ℝ ↦ Real.exp (-((2 / 3 : ℝ)⁻¹ * (y - x) ^ 2)))
      ((volume : Measure ℝ).restrict (Set.Ici 0)) :=
    (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 / 3 : ℝ)⁻¹) x).integrableOn
  rw [integrable_gibbsMeasure_iff hZ₁]
  have hdom : Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - x) ^ 2)))
      ((volume : Measure ℝ).restrict (Set.Ici 0)) :=
    (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) x).integrableOn
  refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hnn : 0 ≤ Real.exp (-((2 / 3 : ℝ)⁻¹ * (y - x) ^ 2)) * (y - x) ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [abs_of_nonneg hnn, mul_comm]
  have hexp_le : (y - x) ^ 2 ≤ Real.exp ((y - x) ^ 2) :=
    le_trans (by linarith [sq_nonneg (y - x)]) (Real.add_one_le_exp ((y - x) ^ 2))
  calc
    (y - x) ^ 2 * Real.exp (-((2 / 3 : ℝ)⁻¹ * (y - x) ^ 2))
      ≤ Real.exp ((y - x) ^ 2) * Real.exp (-((2 / 3 : ℝ)⁻¹ * (y - x) ^ 2)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = Real.exp (-((2 : ℝ)⁻¹ * (y - x) ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Concrete real-line intended-domain witness**: taking $Q = \mathrm{volume}$,
$Q_1 = \mathrm{volume}|_{[0, \infty)}$, $h(x, y) = (y - x)^2$, $\lambda = 2$, and $\alpha = 3$,
the $(h, Q, \lambda)$-Gibbs probability measure $P$, its $(\alpha, Q, Q_1)$-renormalization $R_1$,
the closure identity, zero relative entropy gap, strict support concentration
$[0, \infty) \subset \mathbb{R}$, and Gibbs variational minimization all hold jointly for every
$x \in \mathbb{R}$. -/
theorem renormalization_real_halfLine_witness (x : ℝ) :
    let Q : Measure ℝ := volume
    let Q₁ : Measure ℝ := volume.restrict (Set.Ici 0)
    let h : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
    let P : Measure ℝ := gibbsMeasure Q (2 : ℝ)⁻¹ (fun y ↦ h (x, y))
    let R₁ : Measure ℝ := renormalization 3 Q Q₁ P
    IsGibbsProbMeasure h Q 2 x P ∧
      Q₁ ≪ Q ∧
      0 < renormalizationPartition 3 Q Q₁ P ∧
      IsRenormalization 3 Q Q₁ P R₁ ∧
      R₁ = gibbsMeasure Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y)) ∧
      IsGibbsProbMeasure h Q₁ (2 / 3) x R₁ ∧
      InformationTheory.klDiv R₁ (gibbsMeasure Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y))) = 0 ∧
      R₁.support = Set.Ici 0 ∧
      Set.Ici (0 : ℝ) ⊂ Set.univ ∧
      P.support = Set.univ ∧
      R₁.support ⊂ P.support ∧
      IsGibbsMinimizer Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y)) R₁ := by
  intro Q Q₁ h P R₁
  have : NeZero Q := neZero_volume_real
  have : NeZero Q₁ := neZero_volume_restrict_Ici
  have hZ : Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * h (x, y)))) Q :=
    integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) x
  have hP : IsGibbsProbMeasure h Q 2 x P :=
    isGibbsProbMeasure_gibbsMeasure (by norm_num) hZ
  have hQ₁Q : Q₁ ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hZ₁ : Integrable (fun y : ℝ ↦ Real.exp (-((2 / 3 : ℝ)⁻¹ * h (x, y)))) Q₁ :=
    (integrable_exp_neg_mul_sq_sub (by norm_num : (0 : ℝ) < (2 / 3 : ℝ)⁻¹) x).integrableOn
  have hpart_pos : 0 < renormalizationPartition 3 Q Q₁ P :=
    (renormalizationPartition_pos_iff hP 3 hQ₁Q).mpr hZ₁
  have hRen : IsRenormalization 3 Q Q₁ P R₁ :=
    isRenormalization_renormalization_gibbsProbMeasure hP (by norm_num) hQ₁Q hpart_pos
  have hEq : R₁ = gibbsMeasure Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y)) :=
    renormalization_gibbsProbMeasure hP 3 hQ₁Q
  have hGibbs : IsGibbsProbMeasure h Q₁ (2 / 3) x R₁ :=
    isGibbsProbMeasure_renormalization hP (by norm_num) hQ₁Q hpart_pos
  have hkl :
      InformationTheory.klDiv R₁ (gibbsMeasure Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y))) = 0 :=
    klDiv_renormalization_gibbsMeasure_eq_zero hP 3 hQ₁Q
  have hsuppQ₁ : Q₁.support = Set.Ici (0 : ℝ) := by
    refine Set.Subset.antisymm
      (Measure.support_restrict_subset.trans
        (Set.inter_subset_left.trans isClosed_Ici.closure_eq.subset)) ?_
    rw [← closure_Ioi (a := (0 : ℝ))]
    refine closure_minimal ?_ Measure.isClosed_support
    simpa [interior_Ici, Measure.support_eq_univ] using
      Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Set.Ici (0 : ℝ))
  have hsuppR₁ : R₁.support = Set.Ici (0 : ℝ) := by
    rw [support_renormalization_gibbsProbMeasure hP 3 hQ₁Q hpart_pos, hsuppQ₁]
  have hsuppQ : Q.support = Set.univ := Measure.support_eq_univ
  have hsuppP : P.support = Set.univ := by rw [hP.support_eq, hsuppQ]
  have hss_Ici : Set.Ici (0 : ℝ) ⊂ Set.univ := by
    refine Set.ssubset_univ_iff.mpr fun heq ↦ ?_
    have hmem : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := heq ▸ Set.mem_univ _
    norm_num at hmem
  have hss_supp : R₁.support ⊂ P.support := by
    rw [hsuppR₁, hsuppP]
    exact hss_Ici
  have hH : Integrable (fun y ↦ h (x, y)) R₁ := by
    rw [hEq]
    exact integrable_sq_sub_gibbsMeasure_halfLine x
  have hmin : IsGibbsMinimizer Q₁ (2 / 3 : ℝ)⁻¹ (fun y ↦ h (x, y)) R₁ :=
    isGibbsMinimizer_renormalization hP hQ₁Q hpart_pos (by norm_num) hH
  exact ⟨hP, hQ₁Q, hpart_pos, hRen, hEq, hGibbs, hkl, hsuppR₁, hss_Ici, hsuppP, hss_supp, hmin⟩

/-- Negative non-tautology check: no measure can be a $(0, Q_1, Q_2)$-renormalization. -/
theorem not_isRenormalization_zero_alpha {Y : Type*} [MeasurableSpace Y]
    (Q₁ Q₂ P R : Measure Y) : ¬ IsRenormalization 0 Q₁ Q₂ P R :=
  fun hR ↦ hR.alpha_ne_zero rfl

/-- Negative non-tautology check on `ℝ`: the Dirac mass $\delta_x$ is not an
$(\alpha, \mathrm{volume}, \mathrm{volume}|_{[0, \infty)})$-renormalization of the Gaussian Gibbs
probability measure. -/
theorem not_isRenormalization_dirac_volume (x : ℝ) :
    ¬ IsRenormalization 3 volume (volume.restrict (Set.Ici 0))
        (gibbsMeasure volume (2 : ℝ)⁻¹ (fun y ↦ (y - x) ^ 2)) (Measure.dirac x) := by
  intro hR
  have hsing : (Measure.dirac x : Measure ℝ) {x} = 1 := by simp
  have hnull : (Measure.dirac x : Measure ℝ) {x} = 0 :=
    hR.absolutelyContinuous (Measure.restrict_le_self.absolutelyContinuous Real.volume_singleton)
  simp [hsing] at hnull

/-- Negative check on `ℝ` for negative exponents ($\alpha = -1 < 0$): when
$Q_1 = Q_2 = \mathrm{volume}|_{[0, 2]}$ and $P = \mathrm{volume}|_{[0, 1]}$ (so $P$ vanishes on
$(1, 2]$ of positive $Q_2$-measure), `IsRenormalization` and `0 < renormalizationPartition` fail
rather than absorbing $0^{-1}$ via `Real.zero_rpow`. -/
theorem not_isRenormalization_neg_alpha_real (R : Measure ℝ) :
    let Q₁ : Measure ℝ := volume.restrict (Set.Icc 0 2)
    let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
    ¬ IsRenormalization (-1) Q₁ Q₁ P R ∧ renormalizationPartition (-1) Q₁ Q₁ P = 0 := by
  intro Q₁ P
  have hpos_set : P (Set.Ioo (1 : ℝ) 2) = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hdisj : Set.Ioo (1 : ℝ) 2 ∩ Set.Icc 0 1 = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hy1 _ hy2; linarith [hy1.1, hy2]
    simp [hdisj]
  have hQ₁_pos : Q₁ (Set.Ioo (1 : ℝ) 2) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc 0 2 := fun y hy ↦ ⟨by linarith [hy.1], hy.2.le⟩
    rw [Set.inter_eq_left.mpr hsub]
    simp
  have hnot_ac : ¬ Q₁ ≪ P := fun h ↦ hQ₁_pos (h hpos_set)
  refine ⟨fun hR ↦ hnot_ac (hR.ref_absolutelyContinuous_base_of_neg (by norm_num)), ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt.not_ge renormalizationPartition_nonneg
  · have hpos := ae_pos_rnDeriv_of_renormalizationPartition_pos hgt (by norm_num)
    have hPQ₁ : P ≪ Q₁ :=
      (Measure.restrict_mono_set (volume : Measure ℝ)
        (Set.Icc_subset_Icc_right (by norm_num : (1 : ℝ) ≤ 2))).absolutelyContinuous
    have : SigmaFinite Q₁ := inferInstance
    have : IsProbabilityMeasure P := ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simp⟩
    have hIoo_ae : ∀ᵐ y ∂Q₁.restrict (Set.Ioo 1 2), P.rnDeriv Q₁ y = 0 := by
      have h0 : Q₁.withDensity (P.rnDeriv Q₁) (Set.Ioo 1 2) = 0 := by
        rw [Measure.withDensity_rnDeriv_eq P Q₁ hPQ₁, hpos_set]
      rw [withDensity_apply _ measurableSet_Ioo,
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv P Q₁)] at h0
      exact h0
    have hfalse : ∀ᵐ y ∂Q₁.restrict (Set.Ioo 1 2), False := by
      filter_upwards [hIoo_ae, ae_restrict_of_ae hpos] with y hy0 hypos
      exact hypos.ne' hy0
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hQ₁_pos hfalse

/-- Negative check on `Bool` for negative exponents ($\alpha = -1 < 0$): taking the uniform
reference measure $Q_1 = Q_2 = \frac{1}{2}(\delta_{\mathrm{false}} + \delta_{\mathrm{true}})$ and
$P = \delta_{\mathrm{false}}$, `IsRenormalization (-1) Q₁ Q₁ P R` is false and
`renormalization (-1) Q₁ Q₁ P = 0`. -/
theorem not_isRenormalization_neg_alpha_bool (R : Measure Bool) :
    let uBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    ¬ IsRenormalization (-1) uBool uBool (Measure.dirac false) R ∧
      renormalization (-1) uBool uBool (Measure.dirac false) = 0 := by
  intro uBool
  have hu_true : uBool {true} ≠ 0 := by simp [uBool]
  have hp_true : (Measure.dirac false : Measure Bool) {true} = 0 := by simp
  have hnot_ac : ¬ uBool ≪ Measure.dirac false := fun h ↦ hu_true (h hp_true)
  have hu_prob : IsProbabilityMeasure uBool := by
    refine ⟨?_⟩
    simp only [uBool, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hnot_ae : ¬ ∀ᵐ y ∂uBool, 0 < ((Measure.dirac false : Measure Bool).rnDeriv uBool y) := by
    intro hpos
    have hPQ₁ : (Measure.dirac false : Measure Bool) ≪ uBool := by
      intro s hs
      simp only [uBool, smul_apply, add_apply, smul_eq_mul, mul_eq_zero,
        ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
      simpa using hs.1
    have h0 :
        uBool.withDensity ((Measure.dirac false : Measure Bool).rnDeriv uBool) {true} = 0 := by
      rw [Measure.withDensity_rnDeriv_eq _ _ hPQ₁, hp_true]
    rw [withDensity_apply _ (measurableSet_singleton true),
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)] at h0
    have hfalse : ∀ᵐ y ∂uBool.restrict {true}, False := by
      filter_upwards [h0, ae_restrict_of_ae hpos] with y hy0 hypos
      exact hypos.ne' hy0
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hu_true hfalse
  exact ⟨fun hR ↦ hnot_ac (hR.ref_absolutelyContinuous_base_of_neg (by norm_num)),
    renormalization_of_not_ae_pos (by norm_num) hnot_ae⟩

end RealLineWitnesses

end Papers.arxiv_2609_19988
