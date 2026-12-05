module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Yang Eng, "Geometric priors for
   single-patch neural Calabi--Yau metrics on the quintic: a conservative fixed-$ψ$ Ablation
   study", arXiv:2610.35920, https://arxiv.org/abs/2610.35920, DOI:
   https://doi.org/10.1088/2632-2153/ae7494. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: D Yang Eng
- Title: "Geometric priors for single-patch neural Calabi-Yau metrics on the quintic:
  a conservative fixed-ψ Ablation study"
- Source: arXiv:2610.35920 (v1), https://arxiv.org/abs/2610.35920
  (2026 Mach. Learn.: Sci. Technol. 7 035049, DOI: 10.1088/2632-2153/ae7494)
- Copyright (c) 2026 D Yang Eng. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: the source work is provided "as is" without warranties of
  any kind, as set out in Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from
  the mathematical formulations in the source paper.
- Non-endorsement notice: nothing in this adaptation implies endorsement by the
  original author or licensor.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Monge–Ampère Dispersion Diagnostics, Potential Training Loss, and Ablation Protocol

Formalization under standard Lean axioms of the weighted Monge–Ampère training objective,
direct-metric density ratio, root-mean-square dispersion diagnostic, weighted AM–GM comparison,
and 96-run fixed-$\psi$ ablation protocol from D Yang Eng, *Geometric priors for single-patch
neural Calabi–Yau metrics on the quintic: a conservative fixed-$\psi$ Ablation study*
(`arXiv:2610.35920v1`).

## Main declarations

- **Weighted geometric normalization $\kappa$ and potential loss $\mathcal{L}_{\mathrm{pot}}$**:
  - `Papers.arxiv_2610_35920.logKappa`, `Papers.arxiv_2610_35920.kappa`,
    `Papers.arxiv_2610_35920.kappa_pos`, `Papers.arxiv_2610_35920.log_kappa`.
  - `Papers.arxiv_2610_35920.weightedLogVar`,
    `Papers.arxiv_2610_35920.potentialLoss`,
    `Papers.arxiv_2610_35920.ablationPotentialLoss`.
  - Variational bias-variance identity and global optimality:
    `Papers.arxiv_2610_35920.weighted_sq_log_sub_eq`,
    `Papers.arxiv_2610_35920.isMinOn_weighted_sq_log_sub`.
  - Weight-rescaling and density-rescaling laws:
    `Papers.arxiv_2610_35920.logKappa_const_mul_weight`,
    `Papers.arxiv_2610_35920.kappa_const_mul_weight`,
    `Papers.arxiv_2610_35920.weightedLogVar_const_mul_weight`,
    `Papers.arxiv_2610_35920.potentialLoss_const_mul_weight`,
    `Papers.arxiv_2610_35920.ablationPotentialLoss_const_mul_weight`,
    `Papers.arxiv_2610_35920.logKappa_const_mul_density`,
    `Papers.arxiv_2610_35920.kappa_const_mul_density`,
    `Papers.arxiv_2610_35920.weightedLogVar_const_mul_density`.
  - Nonnegativity and Monge–Ampère / volume-normalization zero characterizations:
    `Papers.arxiv_2610_35920.weightedLogVar_nonneg`,
    `Papers.arxiv_2610_35920.potentialLoss_nonneg`,
    `Papers.arxiv_2610_35920.ablationPotentialLoss_nonneg`,
    `Papers.arxiv_2610_35920.weightedLogVar_eq_zero_iff_eq_kappa`,
    `Papers.arxiv_2610_35920.weightedLogVar_eq_zero_iff_const`,
    `Papers.arxiv_2610_35920.potentialLoss_eq_zero_iff`,
    `Papers.arxiv_2610_35920.ablationPotentialLoss_eq_zero_iff`.
- **Direct-metric density ratio $\rho$, weighted mean $\bar{\rho}$, and RMS dispersion $\sigma$**:
  - `Papers.arxiv_2610_35920.directMetricRatio`,
    `Papers.arxiv_2610_35920.directMetricRatio_pos`,
    `Papers.arxiv_2610_35920.directMetricRatio_inv_eq_mul`.
  - `Papers.arxiv_2610_35920.weightedMean`,
    `Papers.arxiv_2610_35920.weightedMean_pos`,
    `Papers.arxiv_2610_35920.weightedMean_const`,
    `Papers.arxiv_2610_35920.weightedMean_const_mul_density`,
    `Papers.arxiv_2610_35920.weightedMean_const_mul_weight`.
  - `Papers.arxiv_2610_35920.sigmaRMS`,
    `Papers.arxiv_2610_35920.sigmaPercent`,
    `Papers.arxiv_2610_35920.sigmaRMS_nonneg`,
    `Papers.arxiv_2610_35920.sigmaPercent_nonneg`,
    `Papers.arxiv_2610_35920.sigmaRMS_const_mul_density`,
    `Papers.arxiv_2610_35920.sigmaRMS_const_mul_weight`,
    `Papers.arxiv_2610_35920.sigmaRMS_sq_eq_centered`,
    `Papers.arxiv_2610_35920.sigmaRMS_sq_eq_second_moment`.
  - Exact Monge–Ampère constancy equivalences and weighted AM–GM inequality:
    `Papers.arxiv_2610_35920.sigmaRMS_eq_zero_iff_eq_weightedMean`,
    `Papers.arxiv_2610_35920.sigmaRMS_eq_zero_iff_const`,
    `Papers.arxiv_2610_35920.sigmaRMS_eq_zero_iff_weightedLogVar_eq_zero`,
    `Papers.arxiv_2610_35920.kappa_le_weightedMean`,
    `Papers.arxiv_2610_35920.kappa_eq_weightedMean_iff`.
- **Fixed-$\psi$ ablation grid, validation cadence, checkpoint selection, and early stopping**:
  - `Papers.arxiv_2610_35920.AblationArch`,
    `Papers.arxiv_2610_35920.instFintypeAblationArch`,
    `Papers.arxiv_2610_35920.card_ablationArch`,
    `Papers.arxiv_2610_35920.ablationLearningRates`,
    `Papers.arxiv_2610_35920.ablationFrequencies`,
    `Papers.arxiv_2610_35920.card_ablationGrid`.
  - `Papers.arxiv_2610_35920.validationEpochs`,
    `Papers.arxiv_2610_35920.card_validationEpochs`,
    `Papers.arxiv_2610_35920.bestLoggedSigma`,
    `Papers.arxiv_2610_35920.bestLoggedSigma_le_of_mem`,
    `Papers.arxiv_2610_35920.exists_validation_log_bestLoggedSigma_lt_epoch_twoHundred`.
  - `Papers.arxiv_2610_35920.triggersEarlyStop`,
    `Papers.arxiv_2610_35920.triggersEarlyStop_iff`,
    `Papers.arxiv_2610_35920.not_triggersEarlyStop_of_le_fifty`,
    `Papers.arxiv_2610_35920.not_triggersEarlyStop_of_le_five`.

## Source correspondence

- Section 3 (`\label{sec:methodology}`, `\label{sec:metric-density}`):
  - Section 3.5, Equations (14)–(15) (`methodology_section.tex`, lines 153–165): weighted
    logarithmic normalization $\log \kappa$, weighted log-variance, and potential loss
    $\mathcal{L}_{\mathrm{pot}}$ with regularizer weight $\alpha = 0.1$ (`logKappa`, `kappa`,
    `weightedLogVar`, `potentialLoss`, `ablationPotentialLoss`, `weighted_sq_log_sub_eq`,
    `isMinOn_weighted_sq_log_sub`, `potentialLoss_eq_zero_iff`,
    `ablationPotentialLoss_eq_zero_iff`).
  - Section 3.5, Equations (16)–(17) (`methodology_section.tex`, lines 166–185): Cholesky
    direct-metric ratio $\rho_i = \det g_i / |\Omega_i|^2$, weighted mean $\bar{\rho}$, weighted
    RMS relative dispersion $\sigma$, and percentage diagnostic $100 \times \sigma$
    (`directMetricRatio`, `weightedMean`, `sigmaRMS`, `sigmaPercent`, `sigmaRMS_const_mul_density`,
    `sigmaRMS_sq_eq_centered`, `sigmaRMS_sq_eq_second_moment`, `kappa_le_weightedMean`,
    `kappa_eq_weightedMean_iff`).
  - Section 3.6 (`methodology_section.tex`, lines 186–211): $4 \times 4 \times 6 = 96$ factorial
    ablation grid, minibatch weight-normalization invariance, validation cadence at epoch $1$ and
    multiples of $5$ up to $200$, minimum logged validation $\sigma$, and post-epoch-$50$
    early-stopping criterion (`AblationArch`, `ablationLearningRates`, `ablationFrequencies`,
    `card_ablationGrid`, `validationEpochs`, `bestLoggedSigma`, `triggersEarlyStop`).
- Section 4 (`\label{sec:results}`, `\label{tab:ablation-summary}`, `\label{tab:best-configs}`):
  - Opening paragraph (`results_section.tex`, line 4): $41$ validation measurements per full
    $200$-epoch run (`card_validationEpochs`).
  - Section 4.2 (`results_section.tex`, lines 57, 63): best-of-run checkpoint strictly preceding
    epoch $200$ (`4.16%` at epoch $1$ vs `6.78%` at epoch $200` for section-Pure) without
    triggering early stopping (`exists_validation_log_bestLoggedSigma_lt_epoch_twoHundred`).
- Appendix A (`\label{app:protocol}`, `\label{tab:appendix-family-summary}`,
  `\label{tab:appendix-asymmetries}`):
  - Sections A.1 and A.4 (`appendix_protocol_section.tex`, lines 6–9, 36–41): exact 96-run
    archive cardinality, 41-point periodic validation sequence, checkpoint minimum selection,
    and post-epoch-50 stopping semantics.
-/

public section

namespace Papers.arxiv_2610_35920

open scoped ComplexOrder

/-! ### Weighted Mean and Weighted Geometric Normalization -/

section WeightedStatistics

variable {ι : Type*}

/-- Weighted arithmetic mean
$\bar{\rho} = (\sum_{i \in s} \omega_i \rho_i) / (\sum_{i \in s} \omega_i)$
of a real-valued sample $\rho$ on a finite index set $s$ with weights $\omega$. -/
noncomputable def weightedMean (s : Finset ι) (ω ρ : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ω i * ρ i) / (∑ i ∈ s, ω i)

/-- Definitional expansion of `weightedMean`. -/
theorem weightedMean_def (s : Finset ι) (ω ρ : ι → ℝ) :
    weightedMean s ω ρ = (∑ i ∈ s, ω i * ρ i) / (∑ i ∈ s, ω i) := by
  rfl

@[simp, grind =]
theorem weightedMean_empty (ω ρ : ι → ℝ) : weightedMean ∅ ω ρ = 0 := by
  simp [weightedMean_def]

/-- For positive weights and positive sample values on a nonempty finite set, `weightedMean` is
strictly positive. -/
theorem weightedMean_pos {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    0 < weightedMean s ω ρ := by
  rw [weightedMean_def]
  exact div_pos (Finset.sum_pos (fun i hi ↦ mul_pos (hω i hi) (hρ i hi)) hs)
    (Finset.sum_pos hω hs)

/-- The weighted mean of a constant function equals that constant whenever the total weight is
nonzero. -/
@[simp]
theorem weightedMean_const {s : Finset ι} {ω : ι → ℝ} (hsum : ∑ i ∈ s, ω i ≠ 0) (c : ℝ) :
    weightedMean s ω (fun _ ↦ c) = c := by
  rw [weightedMean_def, ← Finset.sum_mul, mul_div_cancel_left₀ c hsum]

/-- Scaling the sample density by a constant scales `weightedMean` by the same constant. -/
@[simp]
theorem weightedMean_const_mul_density (c : ℝ) (s : Finset ι) (ω ρ : ι → ℝ) :
    weightedMean s ω (fun i ↦ c * ρ i) = c * weightedMean s ω ρ := by
  have hnum : ∑ i ∈ s, ω i * (c * ρ i) = c * ∑ i ∈ s, ω i * ρ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [weightedMean_def, weightedMean_def, hnum, mul_div_assoc]

/-- Scaling all weights by a nonzero constant leaves `weightedMean` invariant. -/
theorem weightedMean_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (s : Finset ι) (ω ρ : ι → ℝ) :
    weightedMean s (fun i ↦ μ * ω i) ρ = weightedMean s ω ρ := by
  rw [weightedMean_def, weightedMean_def]
  have hnum : ∑ i ∈ s, μ * ω i * ρ i = μ * ∑ i ∈ s, ω i * ρ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, ← Finset.mul_sum, mul_div_mul_left _ _ hμ]

private lemma weighted_sum_sub_weightedMean_eq_zero {s : Finset ι} {ω : ι → ℝ} (f : ι → ℝ)
    (hsum : ∑ i ∈ s, ω i ≠ 0) :
    ∑ i ∈ s, ω i * (f i - weightedMean s ω f) = 0 := by
  have h1 : ∑ i ∈ s, ω i * (f i - weightedMean s ω f) =
      (∑ i ∈ s, ω i * f i) - (∑ i ∈ s, ω i) * weightedMean s ω f := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub (ω i) (f i) (weightedMean s ω f)
  rw [h1, weightedMean_def, mul_div_cancel₀ _ hsum, sub_self]

private lemma weighted_sum_sq_sub_eq {s : Finset ι} {ω : ι → ℝ} (f : ι → ℝ)
    (hsum : ∑ i ∈ s, ω i ≠ 0) (c : ℝ) :
    ∑ i ∈ s, ω i * (f i - c) ^ 2 =
      ∑ i ∈ s, ω i * (f i - weightedMean s ω f) ^ 2 +
        (c - weightedMean s ω f) ^ 2 * ∑ i ∈ s, ω i := by
  set m := weightedMean s ω f
  have hpoint : ∀ i, ω i * (f i - c) ^ 2 =
      ω i * (f i - m) ^ 2 + 2 * (m - c) * (ω i * (f i - m)) + (c - m) ^ 2 * ω i := by
    intro i
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    weighted_sum_sub_weightedMean_eq_zero f hsum, mul_zero, add_zero]

/-- Weighted logarithmic mean
$\log \kappa = (\sum_{i \in s} \omega_i \log \eta_i) / (\sum_{i \in s} \omega_i)$ of the
monitored scalar density $\eta$. -/
noncomputable def logKappa (s : Finset ι) (ω η : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ω i * Real.log (η i)) / (∑ i ∈ s, ω i)

/-- Definitional expansion of `logKappa`. -/
theorem logKappa_def (s : Finset ι) (ω η : ι → ℝ) :
    logKappa s ω η = (∑ i ∈ s, ω i * Real.log (η i)) / (∑ i ∈ s, ω i) := by
  rfl

/-- `logKappa` is the `weightedMean` of `Real.log ∘ η`. -/
theorem logKappa_eq_weightedMean_log (s : Finset ι) (ω η : ι → ℝ) :
    logKappa s ω η = weightedMean s ω (fun i ↦ Real.log (η i)) := by
  rfl

@[simp, grind =]
theorem logKappa_empty (ω η : ι → ℝ) : logKappa ∅ ω η = 0 := by
  simp [logKappa_def]

@[simp, grind =]
theorem logKappa_one (s : Finset ι) (ω : ι → ℝ) : logKappa s ω (fun _ ↦ 1) = 0 := by
  simp [logKappa_def]

/-- Weighted geometric mean normalization constant $\kappa = \exp(\log \kappa)$ of $\eta$. -/
noncomputable def kappa (s : Finset ι) (ω η : ι → ℝ) : ℝ :=
  Real.exp (logKappa s ω η)

/-- Definitional expansion of `kappa`. -/
theorem kappa_def (s : Finset ι) (ω η : ι → ℝ) :
    kappa s ω η = Real.exp (logKappa s ω η) := by
  rfl

/-- The geometric normalization constant `kappa` is strictly positive. -/
theorem kappa_pos (s : Finset ι) (ω η : ι → ℝ) : 0 < kappa s ω η :=
  Real.exp_pos (logKappa s ω η)

/-- The geometric normalization constant `kappa` is nonzero. -/
theorem kappa_ne_zero (s : Finset ι) (ω η : ι → ℝ) : kappa s ω η ≠ 0 :=
  (kappa_pos s ω η).ne'

/-- Exact logarithm of `kappa`. -/
@[simp, grind =]
theorem log_kappa (s : Finset ι) (ω η : ι → ℝ) :
    Real.log (kappa s ω η) = logKappa s ω η :=
  Real.log_exp (logKappa s ω η)

@[simp, grind =]
theorem kappa_empty (ω η : ι → ℝ) : kappa ∅ ω η = 1 := by
  simp [kappa_def]

@[simp, grind =]
theorem kappa_one (s : Finset ι) (ω : ι → ℝ) : kappa s ω (fun _ ↦ 1) = 1 := by
  simp [kappa_def]

/-- Weighted variance of $\log \eta$ around $\log \kappa$:
$(\sum_{i \in s} \omega_i (\log \eta_i - \log \kappa)^2) / (\sum_{i \in s} \omega_i)$. -/
noncomputable def weightedLogVar (s : Finset ι) (ω η : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ω i * (Real.log (η i) - logKappa s ω η) ^ 2) / (∑ i ∈ s, ω i)

/-- Definitional expansion of `weightedLogVar`. -/
theorem weightedLogVar_def (s : Finset ι) (ω η : ι → ℝ) :
    weightedLogVar s ω η =
      (∑ i ∈ s, ω i * (Real.log (η i) - logKappa s ω η) ^ 2) / (∑ i ∈ s, ω i) := by
  rfl

@[simp, grind =]
theorem weightedLogVar_empty (ω η : ι → ℝ) : weightedLogVar ∅ ω η = 0 := by
  simp [weightedLogVar_def]

@[simp, grind =]
theorem weightedLogVar_one (s : Finset ι) (ω : ι → ℝ) :
    weightedLogVar s ω (fun _ ↦ 1) = 0 := by
  simp [weightedLogVar_def]

/-- Regularized potential training objective
$\mathcal{L}_{\mathrm{pot}}(\alpha) = \mathrm{Var}_\omega(\log \eta) + \alpha (\log \kappa)^2$. -/
noncomputable def potentialLoss (α : ℝ) (s : Finset ι) (ω η : ι → ℝ) : ℝ :=
  weightedLogVar s ω η + α * (logKappa s ω η) ^ 2

/-- Definitional expansion of `potentialLoss`. -/
theorem potentialLoss_def (α : ℝ) (s : Finset ι) (ω η : ι → ℝ) :
    potentialLoss α s ω η = weightedLogVar s ω η + α * (logKappa s ω η) ^ 2 := by
  rfl

@[simp, grind =]
theorem potentialLoss_zero_reg (s : Finset ι) (ω η : ι → ℝ) :
    potentialLoss 0 s ω η = weightedLogVar s ω η := by
  simp [potentialLoss_def]

@[simp, grind =]
theorem potentialLoss_empty (α : ℝ) (ω η : ι → ℝ) : potentialLoss α ∅ ω η = 0 := by
  simp [potentialLoss_def]

@[simp, grind =]
theorem potentialLoss_one (α : ℝ) (s : Finset ι) (ω : ι → ℝ) :
    potentialLoss α s ω (fun _ ↦ 1) = 0 := by
  simp [potentialLoss_def]

/-- Potential training loss $\mathcal{L}_{\mathrm{pot}}$ with the fixed volume-regularizer weight
$\alpha = 1 / 10$ ($0.1$) used across the potential-based architectures. -/
noncomputable def ablationPotentialLoss (s : Finset ι) (ω η : ι → ℝ) : ℝ :=
  potentialLoss (1 / 10) s ω η

/-- Definitional expansion of `ablationPotentialLoss`. -/
theorem ablationPotentialLoss_def (s : Finset ι) (ω η : ι → ℝ) :
    ablationPotentialLoss s ω η = potentialLoss (1 / 10) s ω η := by
  rfl

@[simp, grind =]
theorem ablationPotentialLoss_empty (ω η : ι → ℝ) : ablationPotentialLoss ∅ ω η = 0 := by
  simp [ablationPotentialLoss_def]

@[simp, grind =]
theorem ablationPotentialLoss_one (s : Finset ι) (ω : ι → ℝ) :
    ablationPotentialLoss s ω (fun _ ↦ 1) = 0 := by
  simp [ablationPotentialLoss_def]

/-! ### Variational Bias-Variance Identity, Scaling Laws, and Zero Characterizations -/

/-- Bias-variance decomposition of the weighted mean squared logarithmic deviation around an
arbitrary shift $c \in \mathbb{R}$ when the total weight is nonzero. -/
theorem weighted_sq_log_sub_eq {s : Finset ι} {ω η : ι → ℝ} (hsum : ∑ i ∈ s, ω i ≠ 0)
    (c : ℝ) :
    (∑ i ∈ s, ω i * (Real.log (η i) - c) ^ 2) / (∑ i ∈ s, ω i) =
      weightedLogVar s ω η + (c - logKappa s ω η) ^ 2 := by
  rw [weighted_sum_sq_sub_eq (fun i ↦ Real.log (η i)) hsum c, add_div,
    mul_div_cancel_right₀ _ hsum]
  rfl

/-- `logKappa s ω η` globally minimizes $c \mapsto (\sum_{i \in s} \omega_i (\log \eta_i - c)^2) /
(\sum_{i \in s} \omega_i)$ over $\mathbb{R}$ whenever the total weight is strictly positive. -/
theorem isMinOn_weighted_sq_log_sub {s : Finset ι} {ω : ι → ℝ} (η : ι → ℝ)
    (hsum : 0 < ∑ i ∈ s, ω i) :
    IsMinOn (fun c : ℝ ↦ (∑ i ∈ s, ω i * (Real.log (η i) - c) ^ 2) / (∑ i ∈ s, ω i))
      Set.univ (logKappa s ω η) := by
  rw [isMinOn_univ_iff]
  intro c
  rw [weighted_sq_log_sub_eq hsum.ne' (logKappa s ω η), weighted_sq_log_sub_eq hsum.ne' c,
    sub_self, zero_pow two_ne_zero, add_zero, le_add_iff_nonneg_right]
  exact sq_nonneg (c - logKappa s ω η)

/-- Rescaling all sample weights by a nonzero constant leaves `logKappa` unchanged. -/
theorem logKappa_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (s : Finset ι) (ω η : ι → ℝ) :
    logKappa s (fun i ↦ μ * ω i) η = logKappa s ω η :=
  weightedMean_const_mul_weight hμ s ω (fun i ↦ Real.log (η i))

/-- Rescaling all sample weights by a nonzero constant leaves `kappa` unchanged. -/
theorem kappa_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (s : Finset ι) (ω η : ι → ℝ) :
    kappa s (fun i ↦ μ * ω i) η = kappa s ω η := by
  rw [kappa_def, kappa_def, logKappa_const_mul_weight hμ]

/-- Rescaling all sample weights by a nonzero constant leaves `weightedLogVar` unchanged. -/
theorem weightedLogVar_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (s : Finset ι) (ω η : ι → ℝ) :
    weightedLogVar s (fun i ↦ μ * ω i) η = weightedLogVar s ω η := by
  rw [weightedLogVar_def, weightedLogVar_def, logKappa_const_mul_weight hμ]
  exact weightedMean_const_mul_weight hμ s ω (fun i ↦ (Real.log (η i) - logKappa s ω η) ^ 2)

/-- Rescaling all sample weights by a nonzero constant leaves `potentialLoss` unchanged. -/
theorem potentialLoss_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (α : ℝ) (s : Finset ι)
    (ω η : ι → ℝ) :
    potentialLoss α s (fun i ↦ μ * ω i) η = potentialLoss α s ω η := by
  rw [potentialLoss_def, potentialLoss_def, weightedLogVar_const_mul_weight hμ,
    logKappa_const_mul_weight hμ]

/-- Rescaling all sample weights by a nonzero constant leaves `ablationPotentialLoss` unchanged. -/
theorem ablationPotentialLoss_const_mul_weight {μ : ℝ} (hμ : μ ≠ 0) (s : Finset ι)
    (ω η : ι → ℝ) :
    ablationPotentialLoss s (fun i ↦ μ * ω i) η = ablationPotentialLoss s ω η :=
  potentialLoss_const_mul_weight hμ (1 / 10) s ω η

/-- Multiplying a positive density $\eta$ by a positive scalar $c$ shifts `logKappa` by
$\log c$. -/
theorem logKappa_const_mul_density {s : Finset ι} {ω η : ι → ℝ} {c : ℝ}
    (hs : ∑ i ∈ s, ω i ≠ 0) (hc : 0 < c) (hη : ∀ i ∈ s, 0 < η i) :
    logKappa s ω (fun i ↦ c * η i) = logKappa s ω η + Real.log c := by
  rw [logKappa_def, logKappa_def]
  have hnum : ∑ i ∈ s, ω i * Real.log (c * η i) =
      (∑ i ∈ s, ω i * Real.log (η i)) + (∑ i ∈ s, ω i) * Real.log c := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_mul hc.ne' (hη i hi).ne']
    ring
  rw [hnum, add_div, mul_div_cancel_left₀ (Real.log c) hs]

/-- Multiplying a positive density $\eta$ by a positive scalar $c$ scales `kappa` by $c$. -/
theorem kappa_const_mul_density {s : Finset ι} {ω η : ι → ℝ} {c : ℝ}
    (hs : ∑ i ∈ s, ω i ≠ 0) (hc : 0 < c) (hη : ∀ i ∈ s, 0 < η i) :
    kappa s ω (fun i ↦ c * η i) = c * kappa s ω η := by
  rw [kappa_def, logKappa_const_mul_density hs hc hη, Real.exp_add, Real.exp_log hc, mul_comm,
    ← kappa_def]

/-- Multiplying a positive density $\eta$ by a positive scalar $c$ leaves `weightedLogVar`
invariant. -/
theorem weightedLogVar_const_mul_density {s : Finset ι} {ω η : ι → ℝ} {c : ℝ}
    (hs : ∑ i ∈ s, ω i ≠ 0) (hc : 0 < c) (hη : ∀ i ∈ s, 0 < η i) :
    weightedLogVar s ω (fun i ↦ c * η i) = weightedLogVar s ω η := by
  rw [weightedLogVar_def, weightedLogVar_def, logKappa_const_mul_density hs hc hη]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Real.log_mul hc.ne' (hη i hi).ne']
  ring

/-- Under nonnegative sample weights, `weightedLogVar` is nonnegative. -/
theorem weightedLogVar_nonneg {s : Finset ι} {ω : ι → ℝ} (hω : ∀ i ∈ s, 0 ≤ ω i)
    (η : ι → ℝ) :
    0 ≤ weightedLogVar s ω η := by
  rw [weightedLogVar_def]
  exact div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω i hi) (sq_nonneg _))
    (Finset.sum_nonneg hω)

/-- Under nonnegative regularizer weight $\alpha \ge 0$ and nonnegative sample weights,
`potentialLoss` is nonnegative. -/
theorem potentialLoss_nonneg {α : ℝ} {s : Finset ι} {ω : ι → ℝ} (hα : 0 ≤ α)
    (hω : ∀ i ∈ s, 0 ≤ ω i) (η : ι → ℝ) :
    0 ≤ potentialLoss α s ω η :=
  add_nonneg (weightedLogVar_nonneg hω η) (mul_nonneg hα (sq_nonneg _))

/-- Under nonnegative sample weights, `ablationPotentialLoss` is nonnegative. -/
theorem ablationPotentialLoss_nonneg {s : Finset ι} {ω : ι → ℝ} (hω : ∀ i ∈ s, 0 ≤ ω i)
    (η : ι → ℝ) :
    0 ≤ ablationPotentialLoss s ω η :=
  potentialLoss_nonneg (by norm_num) hω η

/-- For positive weights and positive densities on a nonempty finite set, `weightedLogVar`
vanishes if and only if $\eta_i = \kappa$ for every $i \in s$. -/
theorem weightedLogVar_eq_zero_iff_eq_kappa {s : Finset ι} {ω η : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hη : ∀ i ∈ s, 0 < η i) :
    weightedLogVar s ω η = 0 ↔ ∀ i ∈ s, η i = kappa s ω η := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  rw [weightedLogVar_def, div_eq_zero_iff, or_iff_left hsum.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ mul_nonneg (hω i hi).le (sq_nonneg _))]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mul_eq_zero, or_iff_right (hω i hi).ne', sq_eq_zero_iff, sub_eq_zero, kappa_def]
  exact ⟨fun hlog ↦ by rw [← hlog, Real.exp_log (hη i hi)],
    fun hexp ↦ by rw [hexp, Real.log_exp]⟩

/-- For positive weights and positive densities on a nonempty finite set, `weightedLogVar`
vanishes if and only if $\eta$ is constant on $s$ (the discrete Monge–Ampère constancy
condition). -/
theorem weightedLogVar_eq_zero_iff_const {s : Finset ι} {ω η : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hη : ∀ i ∈ s, 0 < η i) :
    weightedLogVar s ω η = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, η i = η j := by
  rw [weightedLogVar_eq_zero_iff_eq_kappa hs hω hη]
  refine ⟨fun h i hi j hj ↦ (h i hi).trans (h j hj).symm, fun hconst i hi ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hs
  have hsum : ∑ j ∈ s, ω j ≠ 0 := (Finset.sum_pos hω ⟨i₀, hi₀⟩).ne'
  have hlog : logKappa s ω η = Real.log (η i₀) := by
    have hnum : ∑ j ∈ s, ω j * Real.log (η j) =
        ∑ j ∈ s, ω j * Real.log (η i₀) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj i₀ hi₀]
    rw [logKappa_def, hnum, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum]
  rw [kappa_def, hlog, Real.exp_log (hη i₀ hi₀)]
  exact hconst i hi i₀ hi₀

/-- For $\alpha > 0$, positive weights, and positive densities on a nonempty finite set,
`potentialLoss α s ω η` vanishes if and only if $\eta_i = 1$ for every $i \in s$ (simultaneous
Monge–Ampère constancy and unit volume normalization $\kappa = 1$). -/
theorem potentialLoss_eq_zero_iff {α : ℝ} {s : Finset ι} {ω η : ι → ℝ} (hα : 0 < α)
    (hs : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hη : ∀ i ∈ s, 0 < η i) :
    potentialLoss α s ω η = 0 ↔ ∀ i ∈ s, η i = 1 := by
  have hvar_nn : 0 ≤ weightedLogVar s ω η := weightedLogVar_nonneg (fun i hi ↦ (hω i hi).le) η
  have hreg_nn : 0 ≤ α * (logKappa s ω η) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  rw [potentialLoss_def, add_eq_zero_iff_of_nonneg hvar_nn hreg_nn,
    weightedLogVar_eq_zero_iff_eq_kappa hs hω hη, mul_eq_zero, or_iff_right hα.ne',
    sq_eq_zero_iff]
  refine ⟨fun ⟨hconst, hlog⟩ i hi ↦ ?_, fun hone ↦ ?_⟩
  · rw [hconst i hi, kappa_def, hlog, Real.exp_zero]
  · have hlog : logKappa s ω η = 0 := by
      rw [logKappa_def, Finset.sum_eq_zero, zero_div]
      intro i hi
      rw [hone i hi, Real.log_one, mul_zero]
    refine ⟨fun i hi ↦ ?_, hlog⟩
    rw [hone i hi, kappa_def, hlog, Real.exp_zero]

/-- On a nonempty finite set with positive weights and positive densities,
`ablationPotentialLoss s ω η = 0` holds if and only if $\eta_i = 1$ for all $i \in s$. -/
theorem ablationPotentialLoss_eq_zero_iff {s : Finset ι} {ω η : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hη : ∀ i ∈ s, 0 < η i) :
    ablationPotentialLoss s ω η = 0 ↔ ∀ i ∈ s, η i = 1 :=
  potentialLoss_eq_zero_iff (by norm_num) hs hω hη

end WeightedStatistics

/-! ### Direct-Metric Density Ratio and Weighted RMS Dispersion -/

section DirectMetricAndDispersion

variable {ι : Type*}

/-- Direct-metric Monge–Ampère density ratio $\rho = \mathrm{Re}(\det g) / |\Omega|^2$ used by the
$3 \times 3$ Hermitian Cholesky metric baseline. -/
noncomputable def directMetricRatio (g : Matrix (Fin 3) (Fin 3) ℂ) (omegaNormSq : ℝ) : ℝ :=
  g.det.re / omegaNormSq

/-- Definitional expansion of `directMetricRatio`. -/
theorem directMetricRatio_def (g : Matrix (Fin 3) (Fin 3) ℂ) (omegaNormSq : ℝ) :
    directMetricRatio g omegaNormSq = g.det.re / omegaNormSq := by
  rfl

/-- For a positive-definite $3 \times 3$ Hermitian matrix $g$ and positive holomorphic volume-form
norm squared $|\Omega|^2 > 0$, the direct-metric density ratio is strictly positive. -/
theorem directMetricRatio_pos {g : Matrix (Fin 3) (Fin 3) ℂ} {omegaNormSq : ℝ}
    (hg : g.PosDef) (hΩ : 0 < omegaNormSq) :
    0 < directMetricRatio g omegaNormSq := by
  have hdet_c : (0 : ℂ) < g.det := by
    rw [hg.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ RCLike.ofReal_pos.mpr (hg.eigenvalues_pos i)
  rw [directMetricRatio_def]
  exact div_pos (Complex.pos_iff.mp hdet_c).1 hΩ

/-- When the local holomorphic volume density is expressed as the inverse affine Jacobian factor
$|\Omega_{\mathrm{aff}}|^2 = |\partial Q_\psi^{\mathrm{aff}} / \partial w_\delta|^{-2}$,
`directMetricRatio` coincides with $\mathrm{Re}(\det g) \cdot |\partial Q_\psi^{\mathrm{aff}} /
\partial w_\delta|^2$. -/
@[simp, grind =]
theorem directMetricRatio_inv_eq_mul (g : Matrix (Fin 3) (Fin 3) ℂ) (jacNormSq : ℝ) :
    directMetricRatio g jacNormSq⁻¹ = g.det.re * jacNormSq := by
  rw [directMetricRatio_def, div_inv_eq_mul]

/-- Primary accuracy diagnostic $\sigma$: the weighted root-mean-square relative dispersion
$\sqrt{(\sum_{i \in s} \omega_i (\rho_i / \bar{\rho} - 1)^2) / (\sum_{i \in s} \omega_i)}$ of a
monitored density $\rho$ around its weighted mean $\bar{\rho}$. -/
noncomputable def sigmaRMS (s : Finset ι) (ω ρ : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) ^ 2) / (∑ i ∈ s, ω i))

/-- Definitional expansion of `sigmaRMS`. -/
theorem sigmaRMS_def (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaRMS s ω ρ =
      Real.sqrt ((∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) ^ 2) / (∑ i ∈ s, ω i)) := by
  rfl

/-- Percentage relative dispersion $100 \times \sigma$ reported in the ablation tables. -/
noncomputable def sigmaPercent (s : Finset ι) (ω ρ : ι → ℝ) : ℝ :=
  100 * sigmaRMS s ω ρ

/-- Definitional expansion of `sigmaPercent`. -/
theorem sigmaPercent_def (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaPercent s ω ρ = 100 * sigmaRMS s ω ρ := by
  rfl

@[simp, grind =]
theorem sigmaRMS_empty (ω ρ : ι → ℝ) : sigmaRMS ∅ ω ρ = 0 := by
  simp [sigmaRMS_def]

@[simp, grind =]
theorem sigmaPercent_empty (ω ρ : ι → ℝ) : sigmaPercent ∅ ω ρ = 0 := by
  simp [sigmaPercent_def]

/-- The RMS relative dispersion `sigmaRMS` is always nonnegative. -/
theorem sigmaRMS_nonneg (s : Finset ι) (ω ρ : ι → ℝ) : 0 ≤ sigmaRMS s ω ρ :=
  Real.sqrt_nonneg _

/-- The percentage relative dispersion `sigmaPercent` is always nonnegative. -/
theorem sigmaPercent_nonneg (s : Finset ι) (ω ρ : ι → ℝ) : 0 ≤ sigmaPercent s ω ρ :=
  mul_nonneg (by norm_num) (sigmaRMS_nonneg s ω ρ)

@[simp, grind =]
theorem sigmaPercent_eq_zero_iff (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaPercent s ω ρ = 0 ↔ sigmaRMS s ω ρ = 0 := by
  rw [sigmaPercent_def, mul_eq_zero, or_iff_right (by norm_num : (100 : ℝ) ≠ 0)]

/-- `sigmaRMS` is invariant under multiplying the monitored density $\rho$ by any nonzero
constant $c$ (reflecting gauge freedom in the overall Monge–Ampère volume constant). -/
theorem sigmaRMS_const_mul_density {c : ℝ} (hc : c ≠ 0) (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaRMS s ω (fun i ↦ c * ρ i) = sigmaRMS s ω ρ := by
  rw [sigmaRMS_def, sigmaRMS_def, weightedMean_const_mul_density]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_mul_left (ρ i) (weightedMean s ω ρ) hc]

/-- `sigmaPercent` is invariant under multiplying the monitored density $\rho$ by any nonzero
constant $c$. -/
theorem sigmaPercent_const_mul_density {c : ℝ} (hc : c ≠ 0) (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaPercent s ω (fun i ↦ c * ρ i) = sigmaPercent s ω ρ := by
  rw [sigmaPercent_def, sigmaPercent_def, sigmaRMS_const_mul_density hc]

/-- `sigmaRMS` is invariant under rescaling all weights $\omega$ by a positive constant $\mu$. -/
theorem sigmaRMS_const_mul_weight {μ : ℝ} (hμ : 0 < μ) (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaRMS s (fun i ↦ μ * ω i) ρ = sigmaRMS s ω ρ := by
  rw [sigmaRMS_def, sigmaRMS_def, weightedMean_const_mul_weight hμ.ne']
  congr 1
  exact weightedMean_const_mul_weight hμ.ne' s ω (fun i ↦ (ρ i / weightedMean s ω ρ - 1) ^ 2)

/-- `sigmaPercent` is invariant under rescaling all weights $\omega$ by a positive constant
$\mu$. -/
theorem sigmaPercent_const_mul_weight {μ : ℝ} (hμ : 0 < μ) (s : Finset ι) (ω ρ : ι → ℝ) :
    sigmaPercent s (fun i ↦ μ * ω i) ρ = sigmaPercent s ω ρ := by
  rw [sigmaPercent_def, sigmaPercent_def, sigmaRMS_const_mul_weight hμ]

/-- Centered-variance identity for $\sigma^2$: under positive weights and positive densities on a
nonempty finite set, $\sigma^2 = (\sum_{i \in s} \omega_i (\rho_i - \bar{\rho})^2) /
(\bar{\rho}^2 \sum_{i \in s} \omega_i)$. -/
theorem sigmaRMS_sq_eq_centered {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    sigmaRMS s ω ρ ^ 2 =
      (∑ i ∈ s, ω i * (ρ i - weightedMean s ω ρ) ^ 2) /
        (weightedMean s ω ρ ^ 2 * ∑ i ∈ s, ω i) := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  have hrad_nn : 0 ≤ (∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) ^ 2) / (∑ i ∈ s, ω i) :=
    div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω i hi).le (sq_nonneg _)) hsum.le
  rw [sigmaRMS_def, Real.sq_sqrt hrad_nn]
  have hnum : ∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) ^ 2 =
      (∑ i ∈ s, ω i * (ρ i - weightedMean s ω ρ) ^ 2) / weightedMean s ω ρ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_sub_one hmean.ne', div_pow, mul_div_assoc]
  rw [hnum, div_div]

/-- Normalized second-moment identity for $\sigma^2$: under positive weights and positive
densities on a nonempty finite set,
$\sigma^2 = (\sum_{i \in s} \omega_i \rho_i^2) / (\bar{\rho}^2 \sum_{i \in s} \omega_i) - 1$. -/
theorem sigmaRMS_sq_eq_second_moment {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    sigmaRMS s ω ρ ^ 2 =
      (∑ i ∈ s, ω i * ρ i ^ 2) / (weightedMean s ω ρ ^ 2 * ∑ i ∈ s, ω i) - 1 := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  have hden : weightedMean s ω ρ ^ 2 * ∑ i ∈ s, ω i ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hmean.ne') hsum.ne'
  have hsec := weighted_sum_sq_sub_eq ρ hsum.ne' 0
  simp only [sub_zero, zero_sub, neg_sq] at hsec
  rw [sigmaRMS_sq_eq_centered hs hω hρ, eq_sub_iff_add_eq, ← div_self hden, ← add_div, ← hsec]

/-- Under positive weights and positive densities on a nonempty finite set, $\sigma = 0$ if and
only if $\rho_i = \bar{\rho}$ for all $i \in s$. -/
theorem sigmaRMS_eq_zero_iff_eq_weightedMean {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    sigmaRMS s ω ρ = 0 ↔ ∀ i ∈ s, ρ i = weightedMean s ω ρ := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  have hden : weightedMean s ω ρ ^ 2 * ∑ i ∈ s, ω i ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hmean.ne') hsum.ne'
  rw [← sq_eq_zero_iff, sigmaRMS_sq_eq_centered hs hω hρ, div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ mul_nonneg (hω i hi).le (sq_nonneg _))]
  refine forall₂_congr fun i hi ↦ ?_
  rw [mul_eq_zero, or_iff_right (hω i hi).ne', sq_eq_zero_iff, sub_eq_zero]

/-- Under positive weights and positive densities on a nonempty finite set, $\sigma = 0$ if and
only if $\rho$ is constant on $s$. -/
theorem sigmaRMS_eq_zero_iff_const {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    sigmaRMS s ω ρ = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, ρ i = ρ j := by
  rw [sigmaRMS_eq_zero_iff_eq_weightedMean hs hω hρ]
  refine ⟨fun h i hi j hj ↦ (h i hi).trans (h j hj).symm, fun hconst i hi ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hs
  have hsum : ∑ j ∈ s, ω j ≠ 0 := (Finset.sum_pos hω ⟨i₀, hi₀⟩).ne'
  have hmean : weightedMean s ω ρ = ρ i₀ := by
    have hnum : ∑ j ∈ s, ω j * ρ j = ∑ j ∈ s, ω j * ρ i₀ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj i₀ hi₀]
    rw [weightedMean_def, hnum, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum]
  rw [hmean]
  exact hconst i hi i₀ hi₀

/-- Equivalence of the RMS dispersion zero locus and the logarithmic variance zero locus on
positive densities: $\sigma = 0 \iff \mathrm{Var}_\omega(\log \rho) = 0$. -/
theorem sigmaRMS_eq_zero_iff_weightedLogVar_eq_zero {s : Finset ι} {ω ρ : ι → ℝ}
    (hs : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    sigmaRMS s ω ρ = 0 ↔ weightedLogVar s ω ρ = 0 :=
  (sigmaRMS_eq_zero_iff_const hs hω hρ).trans (weightedLogVar_eq_zero_iff_const hs hω hρ).symm

private lemma weighted_sum_div_weightedMean_sub_one_eq_zero {s : Finset ι} {ω ρ : ι → ℝ}
    (hs : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    ∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) = 0 := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  have hrew : ∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) =
      (∑ i ∈ s, ω i * (ρ i - weightedMean s ω ρ)) / weightedMean s ω ρ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_sub_one hmean.ne', mul_div_assoc]
  rw [hrew, weighted_sum_sub_weightedMean_eq_zero ρ hsum.ne', zero_div]

private lemma weighted_sum_log_div_weightedMean_eq {s : Finset ι} {ω ρ : ι → ℝ}
    (hs : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    ∑ i ∈ s, ω i * Real.log (ρ i / weightedMean s ω ρ) =
      (∑ i ∈ s, ω i) * (logKappa s ω ρ - Real.log (weightedMean s ω ρ)) := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  have h1 : ∑ i ∈ s, ω i * Real.log (ρ i / weightedMean s ω ρ) =
      (∑ i ∈ s, ω i * Real.log (ρ i)) - (∑ i ∈ s, ω i) * Real.log (weightedMean s ω ρ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_div (hρ i hi).ne' hmean.ne', mul_sub]
  rw [h1, mul_sub, logKappa_def, mul_div_cancel₀ _ hsum.ne']

/-- Weighted AM–GM inequality between the geometric normalization constant $\kappa$ and the
arithmetic mean $\bar{\rho}$: for positive weights and positive densities on a nonempty finite
set, $\kappa \le \bar{\rho}$. -/
theorem kappa_le_weightedMean {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    kappa s ω ρ ≤ weightedMean s ω ρ := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  rw [kappa_def, ← Real.le_log_iff_exp_le hmean, ← sub_nonpos]
  have hbound : ∑ i ∈ s, ω i * Real.log (ρ i / weightedMean s ω ρ) ≤
      ∑ i ∈ s, ω i * (ρ i / weightedMean s ω ρ - 1) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hρ i hi) hmean)) (hω i hi).le
  rw [weighted_sum_log_div_weightedMean_eq hs hω hρ,
    weighted_sum_div_weightedMean_sub_one_eq_zero hs hω hρ] at hbound
  exact nonpos_of_mul_nonpos_right hbound hsum

/-- Equality case of the weighted AM–GM inequality: under positive weights and positive densities
on a nonempty finite set, $\kappa = \bar{\rho}$ holds if and only if $\sigma = 0$. -/
theorem kappa_eq_weightedMean_iff {s : Finset ι} {ω ρ : ι → ℝ} (hs : s.Nonempty)
    (hω : ∀ i ∈ s, 0 < ω i) (hρ : ∀ i ∈ s, 0 < ρ i) :
    kappa s ω ρ = weightedMean s ω ρ ↔ sigmaRMS s ω ρ = 0 := by
  have hsum : 0 < ∑ i ∈ s, ω i := Finset.sum_pos hω hs
  have hmean : 0 < weightedMean s ω ρ := weightedMean_pos hs hω hρ
  rw [sigmaRMS_eq_zero_iff_eq_weightedMean hs hω hρ]
  refine ⟨fun heq i hi ↦ ?_, fun hconst ↦ ?_⟩
  · have hlog_eq : logKappa s ω ρ = Real.log (weightedMean s ω ρ) := by
      rw [← log_kappa, heq]
    have hdiff_zero : ∑ j ∈ s, ω j * ((ρ j / weightedMean s ω ρ - 1) -
        Real.log (ρ j / weightedMean s ω ρ)) = 0 := by
      have hsub : ∑ j ∈ s, ω j * ((ρ j / weightedMean s ω ρ - 1) -
          Real.log (ρ j / weightedMean s ω ρ)) =
          (∑ j ∈ s, ω j * (ρ j / weightedMean s ω ρ - 1)) -
            ∑ j ∈ s, ω j * Real.log (ρ j / weightedMean s ω ρ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
      rw [hsub, weighted_sum_div_weightedMean_sub_one_eq_zero hs hω hρ,
        weighted_sum_log_div_weightedMean_eq hs hω hρ, hlog_eq, sub_self, mul_zero, sub_zero]
    have hterm_nn : ∀ j ∈ s, 0 ≤ ω j * ((ρ j / weightedMean s ω ρ - 1) -
        Real.log (ρ j / weightedMean s ω ρ)) := fun j hj ↦
      mul_nonneg (hω j hj).le
        (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hρ j hj) hmean)))
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero i hi
    have hlog_i : Real.log (ρ i / weightedMean s ω ρ) = ρ i / weightedMean s ω ρ - 1 := by
      rcases mul_eq_zero.mp hi_zero with hω_z | hsub_z
      · exact absurd hω_z (hω i hi).ne'
      · exact (sub_eq_zero.mp hsub_z).symm
    have hdiv_one : ρ i / weightedMean s ω ρ = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos (div_pos (hρ i hi) hmean) hne).ne hlog_i
    exact (div_eq_one_iff_eq hmean.ne').mp hdiv_one
  · have hlog : logKappa s ω ρ = Real.log (weightedMean s ω ρ) := by
      have hnum : ∑ i ∈ s, ω i * Real.log (ρ i) =
          ∑ i ∈ s, ω i * Real.log (weightedMean s ω ρ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hconst i hi]
      rw [logKappa_def, hnum, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum.ne']
    rw [kappa_def, hlog, Real.exp_log hmean]

end DirectMetricAndDispersion

/-! ### Fixed-$\psi$ Ablation Grid, Validation Cadence, and Early-Stopping Rule -/

section AblationProtocol

/-- The four single-patch neural and algebraic metric architectures compared in the fixed-$\psi$
quintic ablation study. -/
inductive AblationArch
  /-- Periodic-activation coordinate potential network (`SIREN`). -/
  | siren
  /-- Positive-definite direct Hermitian metric network (`Cholesky`). -/
  | cholesky
  /-- Degree-three homogeneous algebraic section potential ansatz (`Section-Pure`). -/
  | sectionPure
  /-- Degree-three section potential plus gauge-fixed neural correction (`Section-Hybrid`). -/
  | sectionHybrid
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating the four `AblationArch` model families. -/
instance instFintypeAblationArch : Fintype AblationArch where
  elems := {.siren, .cholesky, .sectionPure, .sectionHybrid}
  complete x := by cases x <;> simp

/-- There are exactly four model architectures in the ablation study. -/
@[simp, grind =]
theorem card_ablationArch : Fintype.card AblationArch = 4 := by
  rfl

/-- The four learning rates $\{10^{-5}, 10^{-4}, 10^{-3}, 10^{-2}\}$ swept in the fixed-$\psi$
ablation archive. -/
def ablationLearningRates : Finset ℚ :=
  {1 / 100000, 1 / 10000, 1 / 1000, 1 / 100}

/-- Definitional expansion of `ablationLearningRates`. -/
theorem ablationLearningRates_def :
    ablationLearningRates = {1 / 100000, 1 / 10000, 1 / 1000, 1 / 100} := by
  rfl

/-- Cardinality of `ablationLearningRates`. -/
@[simp, grind =]
theorem card_ablationLearningRates : ablationLearningRates.card = 4 := by
  rw [ablationLearningRates_def]
  norm_num

/-- The six SIREN frequency scales $\omega_0 \in \{0.5, 1.0, 1.5, 5.0, 15.0, 30.0\}$ swept in the
fixed-$\psi$ ablation archive. -/
def ablationFrequencies : Finset ℚ :=
  {1 / 2, 1, 3 / 2, 5, 15, 30}

/-- Definitional expansion of `ablationFrequencies`. -/
theorem ablationFrequencies_def :
    ablationFrequencies = {1 / 2, 1, 3 / 2, 5, 15, 30} := by
  rfl

/-- Cardinality of `ablationFrequencies`. -/
@[simp, grind =]
theorem card_ablationFrequencies : ablationFrequencies.card = 6 := by
  rw [ablationFrequencies_def]
  norm_num

/-- Each architecture is evaluated across $4 \times 6 = 24$ hyperparameter combinations. -/
theorem card_ablationHyperparamGrid :
    (ablationLearningRates ×ˢ ablationFrequencies).card = 24 := by
  rw [Finset.card_product, card_ablationLearningRates, card_ablationFrequencies]

/-- Full factorial cardinality $4 \times 4 \times 6 = 96$ of the archived fixed-$\psi$ ablation
grid. -/
theorem card_ablationGrid :
    (Finset.univ (α := AblationArch) ×ˢ ablationLearningRates ×ˢ ablationFrequencies).card =
      96 := by
  rw [Finset.card_product, Finset.card_univ, card_ablationArch, card_ablationHyperparamGrid]

/-- Validation epochs recorded during a full $200$-epoch ablation run: epoch $1$ together with
every multiple $5 k$ for $1 \le k \le 40$. -/
def validationEpochs : Finset ℕ :=
  insert 1 ((Finset.Icc 1 40).image (5 * ·))

/-- Definitional expansion of `validationEpochs`. -/
theorem validationEpochs_def :
    validationEpochs = insert 1 ((Finset.Icc 1 40).image (5 * ·)) := by
  rfl

@[simp, grind =]
theorem mem_validationEpochs {e : ℕ} :
    e ∈ validationEpochs ↔ e = 1 ∨ ∃ k ∈ Finset.Icc 1 40, 5 * k = e := by
  simp [validationEpochs_def]

/-- Epoch $1$ is a logged validation epoch. -/
theorem one_mem_validationEpochs : 1 ∈ validationEpochs := by
  simp [validationEpochs_def]

/-- Every multiple $5 k$ for $k \in [1, 40]$ is a logged validation epoch. -/
theorem mul_five_mem_validationEpochs {k : ℕ} (hk : k ∈ Finset.Icc 1 40) :
    5 * k ∈ validationEpochs := by
  rw [mem_validationEpochs]
  exact Or.inr ⟨k, hk, rfl⟩

/-- Uniform quantifier form of periodic validation membership for $k \in [1, 40]$. -/
theorem forall_mem_Icc_mul_five_mem_validationEpochs :
    ∀ k ∈ Finset.Icc 1 40, 5 * k ∈ validationEpochs :=
  fun _ hk ↦ mul_five_mem_validationEpochs hk

/-- The final training horizon epoch $200 = 5 \times 40$ is a logged validation epoch. -/
theorem twoHundred_mem_validationEpochs : 200 ∈ validationEpochs :=
  mul_five_mem_validationEpochs (k := 40) (by simp)

/-- `validationEpochs` is nonempty. -/
theorem validationEpochs_nonempty : validationEpochs.Nonempty :=
  ⟨1, one_mem_validationEpochs⟩

/-- A full $200$-epoch run records exactly $41$ validation measurements. -/
@[simp, grind =]
theorem card_validationEpochs : validationEpochs.card = 41 := by
  rw [validationEpochs_def, Finset.card_insert_of_notMem]
  · have hinj : Function.Injective (5 * · : ℕ → ℕ) := by
      intro a b (hab : 5 * a = 5 * b)
      omega
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro k _ hk
    omega

/-- Checkpoint-selection statistic reporting the minimum validation $\sigma$ attained over a
nonempty finite set of logged checkpoints. -/
noncomputable def bestLoggedSigma {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (σLog : ι → ℝ) : ℝ :=
  s.inf' hs σLog

/-- Definitional expansion of `bestLoggedSigma`. -/
theorem bestLoggedSigma_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (σLog : ι → ℝ) :
    bestLoggedSigma s hs σLog = s.inf' hs σLog := by
  rfl

/-- `bestLoggedSigma` is bounded above by the validation $\sigma$ recorded at any logged
checkpoint $i \in s$. -/
theorem bestLoggedSigma_le_of_mem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (σLog : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    bestLoggedSigma s hs σLog ≤ σLog i := by
  rw [bestLoggedSigma_def]
  exact Finset.inf'_le σLog hi

@[simp, grind =]
theorem bestLoggedSigma_le_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (σLog : ι → ℝ)
    {b : ℝ} :
    bestLoggedSigma s hs σLog ≤ b ↔ ∃ i ∈ s, σLog i ≤ b := by
  rw [bestLoggedSigma_def, Finset.inf'_le_iff]

@[simp, grind =]
theorem le_bestLoggedSigma_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (σLog : ι → ℝ)
    {b : ℝ} :
    b ≤ bestLoggedSigma s hs σLog ↔ ∀ i ∈ s, b ≤ σLog i := by
  rw [bestLoggedSigma_def, Finset.le_inf'_iff]

/-- `bestLoggedSigma` is attained at some logged checkpoint in $s$. -/
theorem exists_mem_eq_bestLoggedSigma {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (σLog : ι → ℝ) :
    ∃ i ∈ s, σLog i = bestLoggedSigma s hs σLog := by
  rw [bestLoggedSigma_def]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs σLog
  exact ⟨i, hi, heq.symm⟩

/-- Early-stopping rule of the ablation runner: after epoch $50$, training halts if the percentage
dispersion $\sigma$ exceeds $100$ or exceeds $2 \sigma_{\mathrm{best}}$ while $\sigma > 5$. -/
def triggersEarlyStop (epoch : ℕ) (sigmaPct sigmaBestPct : ℝ) : Prop :=
  50 < epoch ∧ (100 < sigmaPct ∨ (5 < sigmaPct ∧ 2 * sigmaBestPct < sigmaPct))

/-- Definitional expansion of `triggersEarlyStop`. -/
theorem triggersEarlyStop_def (epoch : ℕ) (sigmaPct sigmaBestPct : ℝ) :
    triggersEarlyStop epoch sigmaPct sigmaBestPct =
      (50 < epoch ∧ (100 < sigmaPct ∨ (5 < sigmaPct ∧ 2 * sigmaBestPct < sigmaPct))) := by
  rfl

@[simp, grind =]
theorem triggersEarlyStop_iff (epoch : ℕ) (sigmaPct sigmaBestPct : ℝ) :
    triggersEarlyStop epoch sigmaPct sigmaBestPct ↔
      50 < epoch ∧ (100 < sigmaPct ∨ (5 < sigmaPct ∧ 2 * sigmaBestPct < sigmaPct)) := by
  rfl

/-- Early stopping never triggers at or before epoch $50$. -/
theorem not_triggersEarlyStop_of_le_fifty {epoch : ℕ} (he : epoch ≤ 50)
    (sigmaPct sigmaBestPct : ℝ) :
    ¬ triggersEarlyStop epoch sigmaPct sigmaBestPct := by
  rw [triggersEarlyStop_iff]
  rintro ⟨hgt, -⟩
  omega

/-- Early stopping never triggers when the percentage dispersion satisfies $\sigma \le 5$. -/
theorem not_triggersEarlyStop_of_le_five (epoch : ℕ) {sigmaPct : ℝ} (hσ : sigmaPct ≤ 5)
    (sigmaBestPct : ℝ) :
    ¬ triggersEarlyStop epoch sigmaPct sigmaBestPct := by
  rw [triggersEarlyStop_iff]
  rintro ⟨-, h100 | ⟨h5, -⟩⟩ <;> linarith

/-- Concrete trajectory witness matching the archived `Section-Pure` winner ($\sigma = 4.16\%$ at
epoch $1$ and $\sigma = 6.78\%$ at epoch $200$): `bestLoggedSigma` is strictly smaller than the
final epoch-$200$ value while completing all $200$ epochs without triggering early stopping. -/
theorem exists_validation_log_bestLoggedSigma_lt_epoch_twoHundred :
    ∃ σLog : ℕ → ℝ,
      (∀ e ∈ validationEpochs, 0 < σLog e) ∧
      σLog 1 = 416 / 100 ∧
      σLog 200 = 678 / 100 ∧
      bestLoggedSigma validationEpochs validationEpochs_nonempty σLog = 416 / 100 ∧
      bestLoggedSigma validationEpochs validationEpochs_nonempty σLog < σLog 200 ∧
      ∀ e ∈ validationEpochs, ¬ triggersEarlyStop e (σLog e) (416 / 100) := by
  let σLog : ℕ → ℝ := fun e ↦ if e = 1 then 416 / 100 else 678 / 100
  have hbest : bestLoggedSigma validationEpochs validationEpochs_nonempty σLog = 416 / 100 := by
    apply le_antisymm
    · exact (bestLoggedSigma_le_of_mem validationEpochs_nonempty σLog
        one_mem_validationEpochs).trans_eq (by norm_num [σLog])
    · rw [le_bestLoggedSigma_iff]
      intro e _
      dsimp only [σLog]
      split_ifs <;> norm_num
  refine ⟨σLog, ?_, by norm_num [σLog], by norm_num [σLog], hbest, ?_, ?_⟩
  · intro e _
    dsimp only [σLog]
    split_ifs <;> norm_num
  · rw [hbest]
    norm_num [σLog]
  · intro e _
    rw [triggersEarlyStop_iff]
    dsimp only [σLog]
    rintro ⟨-, h100 | ⟨-, h2⟩⟩
    · split_ifs at h100 <;> norm_num at h100
    · split_ifs at h2 <;> norm_num at h2

end AblationProtocol

end Papers.arxiv_2610_35920
