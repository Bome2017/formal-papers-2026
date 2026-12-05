module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Sequential.EProcess
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Approximate E-Processes, Finite-Horizon Type-I Error Inflation, and Double-Robustness Bounds

This module formalizes the approximate sequential testing theory and distributional expectation
perturbation primitives from Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter
Grünwald, *"Sequential Conditional Independence Testing with Machine Learning Models"*
(`arXiv:2610.11388v1`), in Lean with standard axioms:

- **Approximate e-variables and e-processes**: `IsApproxEVariable`, `IsApproxEProcess`,
  `IsMarginalApproxEProcess`, exact $(0, 0)$ equivalences with `IsEVariable` and
  `IsTestSupermartingale`, reciprocal Markov calibration, and cumulative-product builders on
  `cumProdProcess`.
- **Finite-horizon type-I error inflation**: stopped deflated supermartingale reduction to Ville's
  inequality yielding the product, exponential, excess-over-$\alpha$, and linearized bounds on
  $P(\exists n \in \{1, \dots, N\},\, E_n \ge 1 / \alpha)$.
- **Double-robustness perturbation primitives and witnesses**: scaled $1$-Wasserstein
  Kantorovich–Rubinstein perturbation, joint composition-product Pearson $\chi^2$ Cauchy–Schwarz
  perturbation, and concrete sharpness witnesses on `Bool` using canonical
  `ProbabilityTheory.probTvDist`.

## Main declarations

- `IsApproxEVariable`, `isApproxEVariable_zero_zero_iff`,
  `IsApproxEVariable.measureReal_one_div_le`.
- `IsApproxEProcess`, `IsMarginalApproxEProcess`, `IsApproxEProcess.isMarginalApproxEProcess`,
  `isMarginalApproxEProcess_zero_zero_iff`, `isApproxEProcess_zero_zero_iff`, `cumProdProcess`,
  `cumProdProcess_eq_prod`, `isApproxEProcess_cumProdProcess`,
  `isMarginalApproxEProcess_cumProdProcess`.
- `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_prod`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_exp`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_le_prod`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_le_exp`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear`, `exp_sum_sub_one_le_mul_sum`.
- `abs_integral_sub_integral_le_wasserstein_one_mul_of_integrable`,
  `abs_integral_sub_integral_le_wasserstein_one_mul`,
  `integrable_compProd_of_memLp_two_of_chiSqDiv`,
  `abs_integral_compProd_sub_le_sqrt_chiSqDiv_mul`,
  `exists_nontrivial_isApproxEProcess_and_not_isEProcess`,
  `exists_nontrivial_probTvDist_tight_witness`.

## Source correspondence

From `ml_e_values_AISTATS.tex` (`arXiv:2610.11388v1`):

- `\label{sect:approx_e_values}`: `IsApproxEVariable`, `isApproxEVariable_zero_zero_iff`,
  `IsApproxEVariable.measureReal_one_div_le`.
- `\label{def:approx_e_process}`: `IsApproxEProcess`, `IsMarginalApproxEProcess`,
  `IsApproxEProcess.isMarginalApproxEProcess`, `cumProdProcess`,
  `isApproxEProcess_cumProdProcess`, `isMarginalApproxEProcess_cumProdProcess`.
- `\label{prop:approx_e_type_I}`:
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_prod`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_exp`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le`,
  `IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_le_prod`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_le_exp`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le`,
  `IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear`, `exp_sum_sub_one_le_mul_sum`.
- `\label{sect:safety}`, `\label{prop:double_robust}`:
  `abs_integral_sub_integral_le_wasserstein_one_mul_of_integrable`,
  `abs_integral_sub_integral_le_wasserstein_one_mul`,
  `integrable_compProd_of_memLp_two_of_chiSqDiv`,
  `abs_integral_compProd_sub_le_sqrt_chiSqDiv_mul`, and canonical
  `ProbabilityTheory.probTvDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### Approximate e-variables -/

section ApproxEVariable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An $(\varepsilon, \delta)$-*approximate e-variable* for a set of measures `𝓜` is a random
variable `E : Ω → ℝ` that is `P`-a.e. nonnegative for every `P ∈ 𝓜` and admits, for each `P ∈ 𝓜`,
a measurable event `A` with `1 - δ ≤ P.real A` such that `A.indicator E` is `P`-integrable with
integral at most `1 + ε`. -/
def IsApproxEVariable (E : Ω → ℝ) (𝓜 : Set (Measure Ω)) (ε δ : ℝ) : Prop :=
  (∀ P ∈ 𝓜, 0 ≤ᵐ[P] E) ∧ ∀ P ∈ 𝓜, ∃ A : Set Ω, MeasurableSet A ∧ Integrable (A.indicator E) P ∧
    ∫ ω, A.indicator E ω ∂P ≤ 1 + ε ∧ 1 - δ ≤ P.real A

/-- Definitional unfolding of `IsApproxEVariable`. -/
lemma isApproxEVariable_def (E : Ω → ℝ) (𝓜 : Set (Measure Ω)) (ε δ : ℝ) :
    IsApproxEVariable E 𝓜 ε δ = ((∀ P ∈ 𝓜, 0 ≤ᵐ[P] E) ∧ ∀ P ∈ 𝓜, ∃ A : Set Ω,
      MeasurableSet A ∧ Integrable (A.indicator E) P ∧
        ∫ ω, A.indicator E ω ∂P ≤ 1 + ε ∧ 1 - δ ≤ P.real A) := rfl

/-- Characterization of `IsApproxEVariable`. -/
@[simp, grind =] lemma isApproxEVariable_iff {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε δ : ℝ} :
    IsApproxEVariable E 𝓜 ε δ ↔ (∀ P ∈ 𝓜, 0 ≤ᵐ[P] E) ∧ ∀ P ∈ 𝓜, ∃ A : Set Ω,
      MeasurableSet A ∧ Integrable (A.indicator E) P ∧
        ∫ ω, A.indicator E ω ∂P ≤ 1 + ε ∧ 1 - δ ≤ P.real A := Iff.rfl

/-- Every approximate e-variable for `𝓜` is `P`-almost everywhere nonnegative for all `P ∈ 𝓜`. -/
protected lemma IsApproxEVariable.ae_nonneg {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε δ : ℝ}
    (h : IsApproxEVariable E 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) : 0 ≤ᵐ[P] E := h.1 P hP

/-- Witness extraction for `IsApproxEVariable` at a member `P ∈ 𝓜`. -/
lemma IsApproxEVariable.exists_measurableSet {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε δ : ℝ}
    (h : IsApproxEVariable E 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) :
    ∃ A : Set Ω, MeasurableSet A ∧ Integrable (A.indicator E) P ∧
      ∫ ω, A.indicator E ω ∂P ≤ 1 + ε ∧ 1 - δ ≤ P.real A := h.2 P hP

/-- Whenever `P ∈ 𝓜`, any `(ε, δ)`-approximate e-variable for `𝓜` satisfies `0 ≤ 1 + ε`. -/
lemma IsApproxEVariable.one_add_nonneg {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε δ : ℝ}
    (h : IsApproxEVariable E 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) : 0 ≤ 1 + ε := by
  obtain ⟨A, _, _, hint_le, _⟩ := h.2 P hP
  refine (integral_nonneg_of_ae ?_).trans hint_le
  filter_upwards [h.1 P hP] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω

/-- Monotonicity of `IsApproxEVariable` under shrinking `𝓜` and increasing `ε` and `δ`. -/
theorem IsApproxEVariable.mono {E : Ω → ℝ} {𝓜₁ 𝓜₂ : Set (Measure Ω)} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsApproxEVariable E 𝓜₂ ε₁ δ₁) (h𝓜 : 𝓜₁ ⊆ 𝓜₂) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsApproxEVariable E 𝓜₁ ε₂ δ₂ := by
  refine ⟨fun P hP ↦ h.1 P (h𝓜 hP), fun P hP ↦ ?_⟩
  obtain ⟨A, hA, hint, hint_le, hprob_le⟩ := h.2 P (h𝓜 hP)
  exact ⟨A, hA, hint, hint_le.trans (by linarith), (by linarith : 1 - δ₂ ≤ 1 - δ₁).trans hprob_le⟩

/-- Parameter monotonicity of `IsApproxEVariable` in `(ε, δ)` for a fixed measure family `𝓜`. -/
theorem IsApproxEVariable.mono_params {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsApproxEVariable E 𝓜 ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsApproxEVariable E 𝓜 ε₂ δ₂ := h.mono Subset.rfl hε hδ

private lemma ae_mem_of_one_le_measureReal {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω}
    (hA : MeasurableSet A) (h1 : 1 ≤ P.real A) : ∀ᵐ ω ∂P, ω ∈ A := by
  have hcompl : P.real Aᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hA, le_antisymm measureReal_le_one h1, sub_self]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (h := measure_ne_top P Aᶜ)).mp hcompl)

/-- Over a family of probability measures `𝓜`, `IsApproxEVariable E 𝓜 0 0` holds if and only if
`IsEVariable E P` holds for every `P ∈ 𝓜`. -/
theorem isApproxEVariable_zero_zero_iff {E : Ω → ℝ} {𝓜 : Set (Measure Ω)}
    (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P) :
    IsApproxEVariable E 𝓜 0 0 ↔ ∀ P ∈ 𝓜, IsEVariable E P := by
  refine ⟨fun h P hP ↦ ?_, fun h ↦ ⟨fun P hP ↦ (h P hP).ae_nonneg, fun P hP ↦ ?_⟩⟩
  · have : IsProbabilityMeasure P := hprob P hP
    obtain ⟨A, hA, hint, hle, hmass⟩ := h.2 P hP
    have heq : A.indicator E =ᵐ[P] E := by
      filter_upwards [ae_mem_of_one_le_measureReal hA (by linarith)] with ω hω using
        Set.indicator_of_mem hω E
    exact isEVariable_iff.mpr ⟨hint.congr heq, h.1 P hP,
      (integral_congr_ae heq).symm.trans_le (by linarith)⟩
  · have : IsProbabilityMeasure P := hprob P hP
    exact ⟨Set.univ, MeasurableSet.univ,
      by simpa only [Set.indicator_univ] using (h P hP).integrable,
      by simpa only [Set.indicator_univ, add_zero] using (h P hP).integral_le_one, by simp⟩

/-- For a single probability measure `P`, `IsApproxEVariable E {P} 0 0 ↔ IsEVariable E P`. -/
theorem isApproxEVariable_singleton_zero_zero_iff {E : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] : IsApproxEVariable E {P} 0 0 ↔ IsEVariable E P := by
  rw [isApproxEVariable_zero_zero_iff (by rintro Q rfl; infer_instance)]; simp

/-- **Reciprocal Markov tail calibration for approximate e-variables**: if `E` is an
`(ε, δ)`-approximate e-variable for `𝓜`, `P ∈ 𝓜` is a probability measure, and `0 < α`, then
`P.real {ω | 1 / α ≤ E ω} ≤ δ + α * (1 + ε)`. -/
theorem IsApproxEVariable.measureReal_one_div_le {E : Ω → ℝ} {𝓜 : Set (Measure Ω)} {ε δ : ℝ}
    (h : IsApproxEVariable E 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P]
    {α : ℝ} (hα : 0 < α) : P.real {ω | 1 / α ≤ E ω} ≤ δ + α * (1 + ε) := by
  obtain ⟨A, hA, hint, hint_le, hPA⟩ := h.2 P hP
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  have h1ε : 0 ≤ 1 + ε := h.one_add_nonneg hP
  have hnn : 0 ≤ᵐ[P] A.indicator E := by
    filter_upwards [h.1 P hP] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hsub : {ω | 1 / α ≤ E ω} ⊆ Aᶜ ∪ {ω | 1 / α ≤ A.indicator E ω} := fun ω hω ↦ by
    by_cases hωA : ω ∈ A <;> [exact Or.inr (by simpa [hωA] using hω); exact Or.inl hωA]
  have hsplit := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le Aᶜ _)
  have hcompl : P.real Aᶜ ≤ δ := by rw [probReal_compl_eq_one_sub hA]; linarith
  have hset_ofReal : {ω | 1 / α ≤ A.indicator E ω} =
      {ω | ENNReal.ofReal (1 / α) ≤ ENNReal.ofReal (A.indicator E ω)} := by
    ext ω; simp only [mem_ofPred_eq]
    exact ⟨ENNReal.ofReal_le_ofReal, fun hle ↦ (ENNReal.ofReal_le_ofReal_iff
      (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans_le hle)).le).mp hle⟩
  have hmarkov := mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal (1 / α))
  rw [← hset_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint hnn] at hmarkov
  have h_lhs_ne_top : ENNReal.ofReal (1 / α) * P {ω | 1 / α ≤ A.indicator E ω} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
  have hreal := (ENNReal.toReal_le_toReal h_lhs_ne_top ENNReal.ofReal_ne_top).mpr
    (hmarkov.trans (ENNReal.ofReal_le_ofReal hint_le))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
    ENNReal.toReal_ofReal h1ε] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal hα.le
  rw [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at hmul; linarith

end ApproxEVariable

/-! ### Approximate e-processes and cumulative product builders -/

section ApproxEProcess
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An $(\varepsilon_n, \delta_n)_{n \ge 1}$-*approximate e-process* for `𝓜` on `ℱ` is a strongly
`ℱ`-adapted, coordinatewise `P`-a.e. nonnegative process `E` with `E 0 =ᵐ[P] 1` such that for all
`P ∈ 𝓜` and `n ≥ 1`, there exists an `ℱ n`-measurable event `A` with `P`-integrable
`A.indicator (E n)` satisfying `P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] (1 + ε n) * E (n - 1)` and
`1 - δ n ≤ᵐ[P] P[A.indicator 1 | ℱ (n - 1)]`. -/
def IsApproxEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (𝓜 : Set (Measure Ω))
    (ε δ : ℕ → ℝ) : Prop :=
  StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
    ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
      (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
      ((fun _ : Ω ↦ 1 - δ n) ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℱ (n - 1)])

/-- Definitional unfolding of `IsApproxEProcess`. -/
lemma isApproxEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (𝓜 : Set (Measure Ω))
    (ε δ : ℕ → ℝ) : IsApproxEProcess E ℱ 𝓜 ε δ =
      (StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
          (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
          ((fun _ : Ω ↦ 1 - δ n) ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℱ (n - 1)])) := rfl

/-- Characterization of `IsApproxEProcess`. -/
@[simp, grind =] lemma isApproxEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ} : IsApproxEProcess E ℱ 𝓜 ε δ ↔
      StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
          (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
          ((fun _ : Ω ↦ 1 - δ n) ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℱ (n - 1)]) := Iff.rfl

/-- A *marginal* $(\varepsilon_n, \delta_n)_{n \ge 1}$-approximate e-process replaces the almost
sure conditional probability lower bound in `IsApproxEProcess` by the marginal
event-probability bound `1 - δ n ≤ P.real A`. -/
def IsMarginalApproxEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (𝓜 : Set (Measure Ω))
    (ε δ : ℕ → ℝ) : Prop :=
  StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
    ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
      (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
      1 - δ n ≤ P.real A

/-- Definitional unfolding of `IsMarginalApproxEProcess`. -/
lemma isMarginalApproxEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (𝓜 : Set (Measure Ω)) (ε δ : ℕ → ℝ) : IsMarginalApproxEProcess E ℱ 𝓜 ε δ =
      (StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
          (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
          1 - δ n ≤ P.real A) := rfl

/-- Characterization of `IsMarginalApproxEProcess`. -/
@[simp, grind =] lemma isMarginalApproxEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ} : IsMarginalApproxEProcess E ℱ 𝓜 ε δ ↔
      StronglyAdapted ℱ E ∧ (∀ P ∈ 𝓜, E 0 =ᵐ[P] 1) ∧ (∀ P ∈ 𝓜, ∀ n, 0 ≤ᵐ[P] E n) ∧
        ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ Integrable (A.indicator (E n)) P ∧
          (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε n) * E (n - 1) ω) ∧
          1 - δ n ≤ P.real A := Iff.rfl

/-- Monotonicity of `IsApproxEProcess` under shrinking `𝓜` and pointwise increasing `ε` and `δ`. -/
theorem IsApproxEProcess.mono {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜₁ 𝓜₂ : Set (Measure Ω)} {ε₁ ε₂ δ₁ δ₂ : ℕ → ℝ} (h : IsApproxEProcess E ℱ 𝓜₂ ε₁ δ₁)
    (h𝓜 : 𝓜₁ ⊆ 𝓜₂) (hε : ∀ n ≥ 1, ε₁ n ≤ ε₂ n) (hδ : ∀ n ≥ 1, δ₁ n ≤ δ₂ n) :
    IsApproxEProcess E ℱ 𝓜₁ ε₂ δ₂ := by
  refine ⟨h.1, fun P hP ↦ h.2.1 P (h𝓜 hP), fun P hP ↦ h.2.2.1 P (h𝓜 hP), fun P hP n hn ↦ ?_⟩
  obtain ⟨A, hA, hint, hcondE, hcondP⟩ := h.2.2.2 P (h𝓜 hP) n hn
  refine ⟨A, hA, hint, ?_, ?_⟩
  · filter_upwards [hcondE, h.2.2.1 P (h𝓜 hP) (n - 1)] with ω hω hnn using
      hω.trans (mul_le_mul_of_nonneg_right (by linarith [hε n hn]) hnn)
  · filter_upwards [hcondP] with ω hω using (by linarith [hδ n hn] : 1 - δ₂ n ≤ 1 - δ₁ n).trans hω

/-- Monotonicity of `IsMarginalApproxEProcess` under shrinking `𝓜` and increasing `ε` and `δ`. -/
theorem IsMarginalApproxEProcess.mono {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜₁ 𝓜₂ : Set (Measure Ω)} {ε₁ ε₂ δ₁ δ₂ : ℕ → ℝ} (h : IsMarginalApproxEProcess E ℱ 𝓜₂ ε₁ δ₁)
    (h𝓜 : 𝓜₁ ⊆ 𝓜₂) (hε : ∀ n ≥ 1, ε₁ n ≤ ε₂ n) (hδ : ∀ n ≥ 1, δ₁ n ≤ δ₂ n) :
    IsMarginalApproxEProcess E ℱ 𝓜₁ ε₂ δ₂ := by
  refine ⟨h.1, fun P hP ↦ h.2.1 P (h𝓜 hP), fun P hP ↦ h.2.2.1 P (h𝓜 hP), fun P hP n hn ↦ ?_⟩
  obtain ⟨A, hA, hint, hcondE, hprobA⟩ := h.2.2.2 P (h𝓜 hP) n hn
  refine ⟨A, hA, hint, ?_, (by linarith [hδ n hn] : 1 - δ₂ n ≤ 1 - δ₁ n).trans hprobA⟩
  filter_upwards [hcondE, h.2.2.1 P (h𝓜 hP) (n - 1)] with ω hω hnn using
    hω.trans (mul_le_mul_of_nonneg_right (by linarith [hε n hn]) hnn)

/-- Over any family of probability measures `𝓜`, every `IsApproxEProcess` satisfies
`IsMarginalApproxEProcess` with the same parameters `(ε, δ)`. -/
theorem IsApproxEProcess.isMarginalApproxEProcess {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ} (h : IsApproxEProcess E ℱ 𝓜 ε δ)
    (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P) : IsMarginalApproxEProcess E ℱ 𝓜 ε δ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun P hP n hn ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  obtain ⟨A, hA, hint, hcondE, hcondP⟩ := h.2.2.2 P hP n hn
  have hle := integral_mono_ae (integrable_const (1 - δ n)) integrable_condExp hcondP
  rw [integral_const, probReal_univ, one_smul, integral_condExp (ℱ.le (n - 1)),
    integral_indicator_one (ℱ.le n A hA)] at hle
  exact ⟨A, hA, hint, hcondE, hle⟩

/-- Over a family of probability measures `𝓜`, `IsMarginalApproxEProcess E ℱ 𝓜 0 0` holds iff for
every `P ∈ 𝓜`, `E 0 =ᵐ[P] 1` and `IsTestSupermartingale E ℱ P`. -/
theorem isMarginalApproxEProcess_zero_zero_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P) :
    IsMarginalApproxEProcess E ℱ 𝓜 0 0 ↔
      StronglyAdapted ℱ E ∧ ∀ P ∈ 𝓜, (E 0 =ᵐ[P] 1) ∧ IsTestSupermartingale E ℱ P := by
  refine ⟨fun h ↦ ⟨h.1, fun P hP ↦ ⟨h.2.1 P hP, ?_⟩⟩, fun ⟨hadp, hP_all⟩ ↦ ?_⟩
  · have : IsProbabilityMeasure P := hprob P hP
    have hint_all : ∀ n, Integrable (E n) P
      | 0 => (integrable_const (1 : ℝ)).congr (h.2.1 P hP).symm
      | k + 1 => by
        obtain ⟨A, hA, hint, _, hPA⟩ := h.2.2.2 P hP (k + 1) (Nat.succ_pos k)
        have haeA := ae_mem_of_one_le_measureReal (ℱ.le (k + 1) A hA) (by simpa using hPA)
        exact hint.congr (by filter_upwards [haeA] with ω hω using Set.indicator_of_mem hω _)
    have hsup : Supermartingale E ℱ P := supermartingale_nat h.1 hint_all fun k ↦ by
      obtain ⟨A, hA, _, hcondE, hPA⟩ := h.2.2.2 P hP (k + 1) (Nat.succ_pos k)
      have haeA := ae_mem_of_one_le_measureReal (ℱ.le (k + 1) A hA) (by simpa using hPA)
      have heq : E (k + 1) =ᵐ[P] A.indicator (E (k + 1)) := by
        filter_upwards [haeA] with ω hω using (Set.indicator_of_mem hω _).symm
      exact (condExp_congr_ae heq).trans_le
        (by simpa only [Nat.add_sub_cancel, Pi.zero_apply, add_zero, one_mul] using hcondE)
    exact isTestSupermartingale_iff.mpr
      ⟨hsup, h.2.2.1 P hP, by rw [integral_congr_ae (h.2.1 P hP)]; simp⟩
  · refine ⟨hadp, fun P hP ↦ (hP_all P hP).1, fun P hP ↦ (hP_all P hP).2.ae_nonneg,
      fun P hP n _ ↦ ?_⟩
    have : IsProbabilityMeasure P := hprob P hP
    have hts := (hP_all P hP).2
    exact ⟨Set.univ, MeasurableSet.univ, by simpa only [Set.indicator_univ] using hts.integrable n,
      by simpa only [Set.indicator_univ, Pi.zero_apply, add_zero, one_mul] using
        hts.supermartingale.2.1 (n - 1) n (Nat.sub_le n 1), by simp⟩

/-- Over a family of probability measures `𝓜`, `IsApproxEProcess E ℱ 𝓜 0 0` holds iff for every
`P ∈ 𝓜`, `E 0 =ᵐ[P] 1` and `IsTestSupermartingale E ℱ P`. -/
theorem isApproxEProcess_zero_zero_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P) :
    IsApproxEProcess E ℱ 𝓜 0 0 ↔
      StronglyAdapted ℱ E ∧ ∀ P ∈ 𝓜, (E 0 =ᵐ[P] 1) ∧ IsTestSupermartingale E ℱ P := by
  refine ⟨fun h ↦ (isMarginalApproxEProcess_zero_zero_iff hprob).mp
    (h.isMarginalApproxEProcess hprob), fun ⟨hadp, hP_all⟩ ↦ ?_⟩
  refine ⟨hadp, fun P hP ↦ (hP_all P hP).1, fun P hP ↦ (hP_all P hP).2.ae_nonneg,
    fun P hP n _ ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  have hts := (hP_all P hP).2
  have hce := condExp_const (μ := P) (ℱ.le (n - 1)) (1 : ℝ)
  exact ⟨Set.univ, MeasurableSet.univ, by simpa only [Set.indicator_univ] using hts.integrable n,
    by simpa only [Set.indicator_univ, Pi.zero_apply, add_zero, one_mul] using
      hts.supermartingale.2.1 (n - 1) n (Nat.sub_le n 1),
    Eventually.of_forall fun ω ↦ by
      simp only [Set.indicator_univ, Pi.zero_apply, sub_zero]; exact (congrFun hce ω).symm.le⟩

/-- The recursive cumulative product process `E^{(n)} = ∏_{k=1}^n f_k`, satisfying
`cumProdProcess f 0 ω = 1` and `cumProdProcess f (n + 1) ω = cumProdProcess f n ω * f (n + 1) ω`. -/
def cumProdProcess {Ω : Type*} (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ cumProdProcess f n ω * f (n + 1) ω

/-- Recursor representation of `cumProdProcess`. -/
lemma cumProdProcess_def {Ω : Type*} (f : ℕ → Ω → ℝ) :
    cumProdProcess f = Nat.rec (fun _ ↦ 1) (fun n prev ω ↦ prev ω * f (n + 1) ω) := by
  ext n ω; induction n with | zero => rfl | succ _ ih => exact congrArg (· * f _ ω) ih

/-- Initial value `cumProdProcess f 0 ω = 1`. -/
@[simp, grind =] lemma cumProdProcess_zero {Ω : Type*} (f : ℕ → Ω → ℝ) (ω : Ω) :
    cumProdProcess f 0 ω = 1 := rfl

/-- One-step recursion `cumProdProcess f (n + 1) ω = cumProdProcess f n ω * f (n + 1) ω`. -/
@[simp, grind =] lemma cumProdProcess_succ {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cumProdProcess f (n + 1) ω = cumProdProcess f n ω * f (n + 1) ω := rfl

/-- Closed-form product expression `cumProdProcess f n ω = ∏ k ∈ Finset.Icc 1 n, f k ω`. -/
theorem cumProdProcess_eq_prod {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cumProdProcess f n ω = ∏ k ∈ Finset.Icc 1 n, f k ω := by
  induction n with
  | zero => simp
  | succ k ih => rw [cumProdProcess_succ, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]

/-- If `f` is strongly adapted to `ℱ`, then `cumProdProcess f` is strongly adapted to `ℱ`. -/
theorem stronglyAdapted_cumProdProcess {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hf : StronglyAdapted ℱ f) : StronglyAdapted ℱ (cumProdProcess f)
  | 0 => stronglyMeasurable_const
  | k + 1 => ((stronglyAdapted_cumProdProcess hf k).mono (ℱ.mono (Nat.le_succ k))).mul (hf (k + 1))

private lemma cumProdProcess_nonneg_and_bdd {f : ℕ → Ω → ℝ} {P : Measure Ω}
    (hf_nn : ∀ n ≥ 1, 0 ≤ᵐ[P] f n) (hf_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, f n ω ≤ C) :
    ∀ n, (0 ≤ᵐ[P] cumProdProcess f n) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂P, cumProdProcess f n ω ≤ B
  | 0 => ⟨Eventually.of_forall fun _ ↦ zero_le_one, 1, zero_le_one,
      Eventually.of_forall fun _ ↦ le_rfl⟩
  | k + 1 => by
    obtain ⟨hnn_k, B, hB_nn, hbdd_k⟩ := cumProdProcess_nonneg_and_bdd hf_nn hf_bdd k
    obtain ⟨C, hbdd_fk⟩ := hf_bdd (k + 1) (Nat.le_add_left 1 k)
    have hnn_fk := hf_nn (k + 1) (Nat.le_add_left 1 k)
    refine ⟨?_, B * max C 0, mul_nonneg hB_nn (le_max_right C 0), ?_⟩
    · filter_upwards [hnn_k, hnn_fk] with ω h1 h2 using mul_nonneg h1 h2
    · filter_upwards [hnn_k, hbdd_k, hnn_fk, hbdd_fk] with ω _ h2 h3 h4 using
        mul_le_mul h2 (h4.trans (le_max_left C 0)) h3 hB_nn

private lemma cumProdProcess_step_condExp {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hf_adp : StronglyAdapted ℱ f)
    (hf_nn : ∀ n ≥ 1, 0 ≤ᵐ[P] f n) (hf_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, f n ω ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) {εn : ℝ}
    (hcond : P[A.indicator (f n) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + εn) :
    Integrable (A.indicator (cumProdProcess f n)) P ∧
      (P[A.indicator (cumProdProcess f n) | ℱ (n - 1)] ≤ᵐ[P]
        fun ω ↦ (1 + εn) * cumProdProcess f (n - 1) ω) := by
  have hadp_cum := stronglyAdapted_cumProdProcess hf_adp
  have hprops := cumProdProcess_nonneg_and_bdd hf_nn hf_bdd
  have hint_cum (m : ℕ) : Integrable (cumProdProcess f m) P := by
    obtain ⟨hnn_m, B, _, hbdd_m⟩ := hprops m
    refine Integrable.of_bound ((hadp_cum m).mono (ℱ.le m)).aestronglyMeasurable B ?_
    filter_upwards [hnn_m, hbdd_m] with ω h1 h2 using (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg h1).trans_le h2)
  obtain ⟨C, hC⟩ := hf_bdd n hn
  have hint_fn : Integrable (f n) P := by
    refine Integrable.of_bound ((hf_adp n).mono (ℱ.le n)).aestronglyMeasurable (max C 0) ?_
    filter_upwards [hf_nn n hn, hC] with ω h1 h2 using (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg h1).trans_le (h2.trans (le_max_left C 0)))
  have hint_ind_cum := (hint_cum n).indicator (ℱ.le n A hA)
  have hint_ind_fn := hint_fn.indicator (ℱ.le n A hA)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hprod_eq : A.indicator (cumProdProcess f (k + 1)) =
      cumProdProcess f k * A.indicator (f (k + 1)) := by ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have hpull : P[A.indicator (cumProdProcess f (k + 1)) | ℱ k] =ᵐ[P]
      cumProdProcess f k * P[A.indicator (f (k + 1)) | ℱ k] := by
    rw [hprod_eq]
    exact condExp_mul_of_stronglyMeasurable_left (hadp_cum k) (hprod_eq ▸ hint_ind_cum) hint_ind_fn
  refine ⟨hint_ind_cum, ?_⟩
  simp only [Nat.add_sub_cancel] at hcond ⊢
  filter_upwards [hpull, (hprops k).1, hcond] with ω hω hnn hle using
    hω.trans_le ((mul_le_mul_of_nonneg_left hle hnn).trans_eq (mul_comm _ _))

/-- **Multiplicative-factor builder for `IsApproxEProcess`**: if `f` is strongly `ℱ`-adapted and,
under every probability measure `P ∈ 𝓜` and step `n ≥ 1`, `f n` is `P`-a.e. nonnegative, `P`-a.e.
bounded above, and admits an `ℱ n`-measurable event `A` with
`P[A.indicator (f n) | ℱ (n - 1)] ≤ᵐ[P] 1 + ε n` and
`1 - δ n ≤ᵐ[P] P[A.indicator 1 | ℱ (n - 1)]`, then `cumProdProcess f` satisfies
`IsApproxEProcess (cumProdProcess f) ℱ 𝓜 ε δ`. -/
theorem isApproxEProcess_cumProdProcess {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ} (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P)
    (hf_adp : StronglyAdapted ℱ f) (hf_nn : ∀ P ∈ 𝓜, ∀ n ≥ 1, 0 ≤ᵐ[P] f n)
    (hf_bdd : ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, f n ω ≤ C)
    (hstep : ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧
      (P[A.indicator (f n) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + ε n) ∧
      ((fun _ : Ω ↦ 1 - δ n) ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℱ (n - 1)])) :
    IsApproxEProcess (cumProdProcess f) ℱ 𝓜 ε δ := by
  refine ⟨stronglyAdapted_cumProdProcess hf_adp, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun P hP n ↦ (cumProdProcess_nonneg_and_bdd (hf_nn P hP) (hf_bdd P hP) n).1,
    fun P hP n hn ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  obtain ⟨A, hA, hcondE, hcondP⟩ := hstep P hP n hn
  obtain ⟨hint, hpull⟩ :=
    cumProdProcess_step_condExp hf_adp (hf_nn P hP) (hf_bdd P hP) hn hA hcondE
  exact ⟨A, hA, hint, hpull, hcondP⟩

/-- **Multiplicative-factor builder for `IsMarginalApproxEProcess`**: under the same adaptedness,
nonnegativity, and boundedness conditions as `isApproxEProcess_cumProdProcess`, with marginal event
control `1 - δ n ≤ P.real A`, `cumProdProcess f` satisfies
`IsMarginalApproxEProcess (cumProdProcess f) ℱ 𝓜 ε δ`. -/
theorem isMarginalApproxEProcess_cumProdProcess {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ} (hprob : ∀ P ∈ 𝓜, IsProbabilityMeasure P)
    (hf_adp : StronglyAdapted ℱ f) (hf_nn : ∀ P ∈ 𝓜, ∀ n ≥ 1, 0 ≤ᵐ[P] f n)
    (hf_bdd : ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, f n ω ≤ C)
    (hstep : ∀ P ∈ 𝓜, ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧
      (P[A.indicator (f n) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + ε n) ∧ 1 - δ n ≤ P.real A) :
    IsMarginalApproxEProcess (cumProdProcess f) ℱ 𝓜 ε δ := by
  refine ⟨stronglyAdapted_cumProdProcess hf_adp, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun P hP n ↦ (cumProdProcess_nonneg_and_bdd (hf_nn P hP) (hf_bdd P hP) n).1,
    fun P hP n hn ↦ ?_⟩
  have : IsProbabilityMeasure P := hprob P hP
  obtain ⟨A, hA, hcondE, hPA⟩ := hstep P hP n hn
  obtain ⟨hint, hpull⟩ :=
    cumProdProcess_step_condExp hf_adp (hf_nn P hP) (hf_bdd P hP) hn hA hcondE
  exact ⟨A, hA, hint, hpull, hPA⟩

end ApproxEProcess

/-! ### Finite-horizon type-I error inflation for approximate e-processes -/

section TypeIErrorInflation

/-- Convexity linearization of `Real.exp` on `[0, 1]` for finite nonnegative sums: whenever
`0 ≤ ε i` for `i ∈ s` and `∑ i ∈ s, ε i ≤ 1`,
`Real.exp (∑ i ∈ s, ε i) - 1 ≤ (Real.exp 1 - 1) * ∑ i ∈ s, ε i`. -/
theorem exp_sum_sub_one_le_mul_sum {ι : Type*} (s : Finset ι) {ε : ι → ℝ}
    (hε_nn : ∀ i ∈ s, 0 ≤ ε i) (hε_le : ∑ i ∈ s, ε i ≤ 1) :
    Real.exp (∑ i ∈ s, ε i) - 1 ≤ (Real.exp 1 - 1) * ∑ i ∈ s, ε i := by
  set x := ∑ i ∈ s, ε i
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hε_le) (Finset.sum_nonneg hε_nn) (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv; linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
  {𝓜 : Set (Measure Ω)} {ε δ : ℕ → ℝ}

/-- **Finite-horizon product bound on the type-I error of a marginal approximate e-process**: for
any probability measure `P ∈ 𝓜`, horizon `N : ℕ`, level `0 < α`, and
`∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n`, `P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ≤
  (∑ n ∈ Finset.Icc 1 N, δ n) + α * ∏ n ∈ Finset.Icc 1 N, (1 + ε n)`. -/
theorem IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_prod
    (h : IsMarginalApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜)
    [IsProbabilityMeasure P] (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * ∏ n ∈ Finset.Icc 1 N, (1 + ε n) := by
  classical
  let A' : ℕ → Set Ω := fun k ↦ if hk : 1 ≤ k then (h.2.2.2 P hP k hk).choose else Set.univ
  have hA'_spec (k : ℕ) (hk : 1 ≤ k) :
      MeasurableSet[ℱ k] (A' k) ∧ Integrable ((A' k).indicator (E k)) P ∧
        (P[(A' k).indicator (E k) | ℱ (k - 1)] ≤ᵐ[P] fun ω ↦ (1 + ε k) * E (k - 1) ω) ∧
        1 - δ k ≤ P.real (A' k) := by
    simpa only [A', hk, ↓reduceDIte] using (h.2.2.2 P hP k hk).choose_spec
  let G : ℕ → Set Ω := Nat.rec Set.univ (fun k Gk ↦ Gk ∩ A' (k + 1))
  have hG_zero : G 0 = Set.univ := rfl
  have hG_succ (k : ℕ) : G (k + 1) = G k ∩ A' (k + 1) := rfl
  have hG_meas (k : ℕ) : MeasurableSet[ℱ k] (G k) := by
    induction k with
    | zero => exact MeasurableSet.univ
    | succ m ih =>
      exact (ℱ.mono (Nat.le_succ m) _ ih).inter (hA'_spec (m + 1) (Nat.le_add_left 1 m)).1
  have hG_anti : Antitone G := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
  have hGE_int (k : ℕ) : Integrable ((G k).indicator (E k)) P := by
    induction k with
    | zero =>
      rw [hG_zero, Set.indicator_univ]; exact (integrable_const (1 : ℝ)).congr (h.2.1 P hP).symm
    | succ m _ =>
      rw [hG_succ, ← Set.indicator_indicator]
      exact (hA'_spec (m + 1) (Nat.le_add_left 1 m)).2.1.indicator (ℱ.le m _ (hG_meas m))
  let C : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.Icc 1 m, (1 + ε j)
  have hC_pos (m : ℕ) (hm : m ≤ N) : 0 < C m := zero_lt_one.trans_le
    (Finset.one_le_prod₀ fun j hj ↦ by linarith [hε j (Finset.Icc_subset_Icc_right hm hj)])
  have hC_le_CN (m : ℕ) (hm : m ≤ N) : C m ≤ C N :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Icc_subset_Icc_right hm)
      (fun j hj ↦ by linarith [hε j (Finset.Icc_subset_Icc_right hm hj)])
      fun j hj _ ↦ by linarith [hε j hj]
  let M : ℕ → Ω → ℝ := fun n ω ↦ (G (min n N)).indicator (E (min n N)) ω / C (min n N)
  have hM_adp : StronglyAdapted ℱ M := fun n ↦ by
    simp only [M, div_eq_mul_inv]
    exact (((h.1 (min n N)).indicator (hG_meas (min n N))).mul_const (C (min n N))⁻¹).mono
      (ℱ.mono (Nat.min_le_left n N))
  have hM_int (n : ℕ) : Integrable (M n) P := (hGE_int (min n N)).div_const (C (min n N))
  have hM_nn (n : ℕ) : 0 ≤ᵐ[P] M n := by
    have hpos := hC_pos (min n N) (Nat.min_le_right n N)
    filter_upwards [h.2.2.1 P hP (min n N)] with ω hω using
      div_nonneg (Set.indicator_nonneg (fun _ _ ↦ hω) ω) hpos.le
  have hM_sup : Supermartingale M ℱ P := supermartingale_nat hM_adp hM_int fun n ↦ by
    by_cases hnN : n < N
    · have hspec := hA'_spec (n + 1) (Nat.le_add_left 1 n)
      have h1ε_pos : 0 < 1 + ε (n + 1) := by
        linarith [hε (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, hnN⟩)]
      have hC_succ : C (n + 1) = C n * (1 + ε (n + 1)) :=
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 n) (fun j ↦ 1 + ε j)
      have hM_succ_eq : M (n + 1) =
          (C (n + 1))⁻¹ • (G n).indicator ((A' (n + 1)).indicator (E (n + 1))) := by
        ext ω
        simp only [M, Nat.min_eq_left hnN, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hG_succ,
          ← Set.indicator_indicator]
      rw [hM_succ_eq]
      have hsmul_ce : P[(C (n + 1))⁻¹ • (G n).indicator ((A' (n + 1)).indicator (E (n + 1))) |
          ℱ n] =ᵐ[P] (C (n + 1))⁻¹ •
            P[(G n).indicator ((A' (n + 1)).indicator (E (n + 1))) | ℱ n] :=
        condExp_smul (C (n + 1))⁻¹ _ (ℱ n)
      filter_upwards [hsmul_ce, condExp_indicator (μ := P) hspec.2.1 (hG_meas n),
        hspec.2.2.1] with ω hsm hi hl
      rw [hsm]; simp only [Pi.smul_apply, smul_eq_mul, M, Nat.min_eq_left hnN.le]; rw [hi]
      have hind_le : (G n).indicator (P[(A' (n + 1)).indicator (E (n + 1)) | ℱ n]) ω ≤
          (1 + ε (n + 1)) * (G n).indicator (E n) ω := by
        by_cases hωG : ω ∈ G n
        · simp only [Set.indicator_of_mem hωG]; simpa only [Nat.add_sub_cancel] using hl
        · simp [hωG]
      calc (C (n + 1))⁻¹ * (G n).indicator (P[(A' (n + 1)).indicator (E (n + 1)) | ℱ n]) ω
          ≤ (C (n + 1))⁻¹ * ((1 + ε (n + 1)) * (G n).indicator (E n) ω) :=
            mul_le_mul_of_nonneg_left hind_le (inv_nonneg.mpr (hC_pos (n + 1) hnN).le)
        _ = (G n).indicator (E n) ω / C n := by
            rw [hC_succ]; field_simp [h1ε_pos.ne', (hC_pos n hnN.le).ne']
    · have hN_le : N ≤ n := le_of_not_gt hnN
      have hM_eq : M (n + 1) = M n := by
        ext ω; simp [M, Nat.min_eq_right hN_le, Nat.min_eq_right (hN_le.trans (Nat.le_succ n))]
      rw [hM_eq, condExp_of_stronglyMeasurable (ℱ.le n) (hM_adp n) (hM_int n)]
  have hM0_int : ∫ ω, M 0 ω ∂P = 1 := by
    have hM0_ae : M 0 =ᵐ[P] 1 := by
      filter_upwards [h.2.1 P hP] with ω hω using by simp [M, hG_zero, C, hω]
    rw [integral_congr_ae hM0_ae]; simp
  have hGN_compl : ∀ m : ℕ, P.real (G m)ᶜ ≤ ∑ k ∈ Finset.Icc 1 m, δ k := by
    intro m; induction m with
    | zero => simp [hG_zero]
    | succ k ih =>
      have hspec := hA'_spec (k + 1) (Nat.le_add_left 1 k)
      have hAk_compl : P.real (A' (k + 1))ᶜ ≤ δ (k + 1) := by
        rw [probReal_compl_eq_one_sub (ℱ.le (k + 1) _ hspec.1)]; linarith [hspec.2.2.2]
      calc P.real (G (k + 1))ᶜ
          ≤ P.real (G k)ᶜ + P.real (A' (k + 1))ᶜ := by
            rw [hG_succ, Set.compl_inter]; exact measureReal_union_le _ _
        _ ≤ (∑ j ∈ Finset.Icc 1 k, δ j) + δ (k + 1) := add_le_add ih hAk_compl
        _ = ∑ j ∈ Finset.Icc 1 (k + 1), δ j :=
            (Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) δ).symm
  have hCN_pos : 0 < C N := hC_pos N le_rfl
  have hsub : {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ⊆
      (G N)ᶜ ∪ {ω | ∃ n : ℕ, 1 / (α * C N) ≤ M n ω} := fun ω hω ↦ by
    by_cases hωG : ω ∈ G N
    · rcases hω with ⟨n, hn_mem, hn_le⟩
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn_mem).2
      refine Or.inr ⟨n, ?_⟩
      simp only [M, Nat.min_eq_left hnN, Set.indicator_of_mem (hG_anti hnN hωG)]
      calc 1 / (α * C N) = (1 / α) / C N := (div_div 1 α (C N)).symm
        _ ≤ E n ω / C N := div_le_div_of_nonneg_right hn_le hCN_pos.le
        _ ≤ E n ω / C n := div_le_div_of_nonneg_left ((one_div_pos.mpr hα).le.trans hn_le)
            (hC_pos n hnN) (hC_le_CN n hnN)
    · exact Or.inl hωG
  have hville := hM_sup.measureReal_exists_ge_le_div hM_nn (one_div_pos.mpr (mul_pos hα hCN_pos))
  rw [hM0_int, one_div_one_div] at hville
  exact ((measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add (hGN_compl N) hville)

/-- **Finite-horizon exponential bound on the type-I error of a marginal approximate e-process**. -/
theorem IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_le_exp
    (h : IsMarginalApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜)
    [IsProbabilityMeasure P] (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * Real.exp (∑ n ∈ Finset.Icc 1 N, ε n) := by
  have hprod_le : (∏ n ∈ Finset.Icc 1 N, (1 + ε n)) ≤ Real.exp (∑ n ∈ Finset.Icc 1 N, ε n) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun n hn ↦ by linarith [hε n hn])
      fun n _ ↦ by linarith [Real.add_one_le_exp (ε n)]
  exact (h.measureReal_exists_Icc_one_div_le_prod hP N hα hε).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod_le hα.le))

/-- **Type-I error inflation subtraction bound for a marginal approximate e-process**. -/
theorem IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le
    (h : IsMarginalApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜)
    [IsProbabilityMeasure P] (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} - α ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * (Real.exp (∑ n ∈ Finset.Icc 1 N, ε n) - 1) := by
  linarith [h.measureReal_exists_Icc_one_div_le_exp hP N hα hε]

/-- **Linearized small-sum type-I error inflation bound for a marginal approximate e-process**. -/
theorem IsMarginalApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear
    (h : IsMarginalApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜)
    [IsProbabilityMeasure P] (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) (hsum : ∑ n ∈ Finset.Icc 1 N, ε n ≤ 1) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} - α ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * ((Real.exp 1 - 1) * ∑ n ∈ Finset.Icc 1 N, ε n) :=
  (h.measureReal_exists_Icc_one_div_sub_le hP N hα hε).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (exp_sum_sub_one_le_mul_sum (Finset.Icc 1 N) hε hsum) hα.le))

private lemma IsApproxEProcess.toMarginalSingleton (h : IsApproxEProcess E ℱ 𝓜 ε δ)
    {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P] :
    IsMarginalApproxEProcess E ℱ {P} ε δ :=
  (h.mono (Set.singleton_subset_iff.mpr hP) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)).isMarginalApproxEProcess (by rintro Q rfl; infer_instance)

/-- **Finite-horizon product bound on the type-I error of an approximate e-process**. -/
theorem IsApproxEProcess.measureReal_exists_Icc_one_div_le_prod
    (h : IsApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P]
    (N : ℕ) {α : ℝ} (hα : 0 < α) (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * ∏ n ∈ Finset.Icc 1 N, (1 + ε n) :=
  (h.toMarginalSingleton hP).measureReal_exists_Icc_one_div_le_prod rfl N hα hε

/-- **Finite-horizon exponential bound on the type-I error of an approximate e-process**. -/
theorem IsApproxEProcess.measureReal_exists_Icc_one_div_le_exp
    (h : IsApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P]
    (N : ℕ) {α : ℝ} (hα : 0 < α) (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * Real.exp (∑ n ∈ Finset.Icc 1 N, ε n) :=
  (h.toMarginalSingleton hP).measureReal_exists_Icc_one_div_le_exp rfl N hα hε

/-- **Type-I error inflation subtraction bound for an approximate e-process**. -/
theorem IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le
    (h : IsApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P]
    (N : ℕ) {α : ℝ} (hα : 0 < α) (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} - α ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * (Real.exp (∑ n ∈ Finset.Icc 1 N, ε n) - 1) :=
  (h.toMarginalSingleton hP).measureReal_exists_Icc_one_div_sub_le rfl N hα hε

/-- **Linearized small-sum type-I error inflation bound for an approximate e-process**. -/
theorem IsApproxEProcess.measureReal_exists_Icc_one_div_sub_le_linear
    (h : IsApproxEProcess E ℱ 𝓜 ε δ) {P : Measure Ω} (hP : P ∈ 𝓜) [IsProbabilityMeasure P]
    (N : ℕ) {α : ℝ} (hα : 0 < α) (hε : ∀ n ∈ Finset.Icc 1 N, 0 ≤ ε n)
    (hsum : ∑ n ∈ Finset.Icc 1 N, ε n ≤ 1) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ E n ω} - α ≤
      (∑ n ∈ Finset.Icc 1 N, δ n) + α * ((Real.exp 1 - 1) * ∑ n ∈ Finset.Icc 1 N, ε n) :=
  (h.toMarginalSingleton hP).measureReal_exists_Icc_one_div_sub_le_linear rfl N hα hε hsum

end TypeIErrorInflation

/-! ### 1-Wasserstein and Pearson χ² expectation perturbation bounds -/

section WassersteinPerturbation
variable {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]

private lemma abs_integral_sub_integral_le_wasserstein_one_mul_pos {μ ν : Measure 𝒳} {f : 𝒳 → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) (hW : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤)
    {b : ℝ} (hb : 0 < b) (hlip : ∀ x x', |f x - f x'| ≤ b * dist x x') :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal * b := by
  let g : 𝒳 → ℝ := fun x ↦ b⁻¹ * f x
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hb)]
    exact (mul_le_mul_of_nonneg_left (hlip x x') (inv_pos.mpr hb).le).trans_eq
      (inv_mul_cancel_left₀ hb.ne' _)
  have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
    (hμ.const_mul b⁻¹) (hν.const_mul b⁻¹)
  have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip.neg
    (hμ.const_mul b⁻¹).neg (hν.const_mul b⁻¹).neg
  simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at h2
  have habs : ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
    rcases le_total 0 (∫ x, g x ∂μ - ∫ x, g x ∂ν) with hnn | hnp
    · rwa [abs_of_nonneg hnn]
    · rwa [abs_of_nonpos hnp, neg_sub]
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hW).mpr habs
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  simp only [g, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hb)] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal hb.le
  rwa [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, mul_comm] at hmul

/-- **Scaled 1-Wasserstein expectation perturbation (integrable form)**. -/
theorem abs_integral_sub_integral_le_wasserstein_one_mul_of_integrable {μ ν : Measure 𝒳}
    {f : 𝒳 → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (hlip : ∀ x x', |f x - f x'| ≤ b * dist x x') :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal * b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [mul_zero]; by_contra! hpos
    set D := |∫ x, f x ∂μ - ∫ x, f x ∂ν|
    set W := (TauCeti.wassersteinEDist 1 μ ν).toReal
    have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
    have hε_pos : 0 < D / (W + 1) := div_pos hpos (by linarith)
    have hle := abs_integral_sub_integral_le_wasserstein_one_mul_pos hμ hν hW hε_pos fun x x' ↦
      (hlip x x').trans (by simpa only [zero_mul] using mul_nonneg hε_pos.le dist_nonneg)
    have hlt : W * (D / (W + 1)) < D := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith
    exact hlt.not_ge hle
  · exact abs_integral_sub_integral_le_wasserstein_one_mul_pos hμ hν hW hb_pos hlip

/-- **Scaled 1-Wasserstein expectation perturbation under finite first moments**. -/
theorem abs_integral_sub_integral_le_wasserstein_one_mul [OpensMeasurableSpace 𝒳]
    [SecondCountableTopology 𝒳] {μ ν : Measure 𝒳} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) {f : 𝒳 → ℝ}
    {b : ℝ} (hb : 0 ≤ b) (hlip : ∀ x x', |f x - f x'| ≤ b * dist x x') :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal * b := by
  let K : ℝ≥0 := ⟨b, hb⟩
  have hf_lip : LipschitzWith K f := LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [Real.dist_eq]; exact hlip x x'
  have hW : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).mp hν
  exact abs_integral_sub_integral_le_wasserstein_one_mul_of_integrable
    (hμ.integrable_of_lipschitzWith hf_lip) (hν.integrable_of_lipschitzWith hf_lip) hW hb hlip

end WassersteinPerturbation

/-! ### Joint composition-product Pearson χ² Cauchy–Schwarz perturbation -/

section JointChiSqPerturbation
open InformationTheory
variable {𝒲 𝒳 : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒳]

/-- **Joint `L²`-to-`L¹` integrability transfer across Markov kernels under finite expected `χ²`
divergence**: if `P_W` is a finite measure, `K₁, K₂ : Kernel 𝒲 𝒳` are Markov kernels with
`∀ᵐ w ∂P_W, chiSqDiv (K₁ w) (K₂ w) ≠ ⊤` and integrable `w ↦ (chiSqDiv (K₁ w) (K₂ w)).toReal`,
and `r ∈ L²(P_W ⊗ₘ K₂)`, then `r` is integrable with respect to `P_W ⊗ₘ K₁`. -/
theorem integrable_compProd_of_memLp_two_of_chiSqDiv {P_W : Measure 𝒲} [IsFiniteMeasure P_W]
    {K₁ K₂ : Kernel 𝒲 𝒳} [IsMarkovKernel K₁] [IsMarkovKernel K₂] {r : 𝒲 × 𝒳 → ℝ}
    (hχ_fin : ∀ᵐ w ∂P_W, chiSqDiv (K₁ w) (K₂ w) ≠ ⊤)
    (hχ_int : Integrable (fun w ↦ (chiSqDiv (K₁ w) (K₂ w)).toReal) P_W)
    (hr : MemLp r 2 (P_W ⊗ₘ K₂)) : Integrable r (P_W ⊗ₘ K₁) := by
  have hac_joint : P_W ⊗ₘ K₁ ≪ P_W ⊗ₘ K₂ := Measure.AbsolutelyContinuous.compProd_right
    (hχ_fin.mono fun _ hw ↦ absolutelyContinuous_of_chiSqDiv_ne_top hw)
  have hr_aesm₁ : AEStronglyMeasurable r (P_W ⊗ₘ K₁) := hr.aestronglyMeasurable.mono_ac hac_joint
  have hr2_int : Integrable (fun p ↦ r p ^ 2) (P_W ⊗ₘ K₂) := hr.integrable_sq
  have hr_slice_memLp : ∀ᵐ w ∂P_W, MemLp (fun x ↦ r (w, x)) 2 (K₂ w) := by
    filter_upwards [hr.aestronglyMeasurable.compProd_mk_left, hr2_int.ae_of_compProd] with w ha hi
    exact (memLp_two_iff_integrable_sq ha).mpr hi
  rw [Measure.integrable_compProd_iff hr_aesm₁]
  refine ⟨?_, ?_⟩
  · filter_upwards [hr_slice_memLp, hχ_fin] with w hmem hχw using
      integrable_of_memLp_two_of_chiSqDiv_ne_top hmem hχw
  · have hr2_outer : Integrable (fun w ↦ ∫ x, r (w, x) ^ 2 ∂(K₂ w)) P_W := hr2_int.integral_compProd
    have hmaj_int : Integrable
        (fun w ↦ 2⁻¹ * ((∫ x, r (w, x) ^ 2 ∂(K₂ w)) + (1 + (chiSqDiv (K₁ w) (K₂ w)).toReal)))
        P_W := (hr2_outer.add ((integrable_const (1 : ℝ)).add hχ_int)).const_mul 2⁻¹
    refine hmaj_int.mono' hr_aesm₁.norm.integral_kernel_compProd ?_
    filter_upwards [hr_slice_memLp, hχ_fin] with w hmem hχw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hcs := abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv
      (μ := K₁ w) (ν := K₂ w) hmem.norm hχw
    simp only [Real.norm_eq_abs, sq_abs] at hcs ⊢
    have ha : 0 ≤ ∫ x, r (w, x) ^ 2 ∂(K₂ w) := integral_nonneg fun _ ↦ sq_nonneg _
    have hb : 0 ≤ 1 + (chiSqDiv (K₁ w) (K₂ w)).toReal :=
      add_nonneg zero_le_one ENNReal.toReal_nonneg
    have hamgm := two_mul_le_add_sq (√(∫ x, r (w, x) ^ 2 ∂(K₂ w)))
      (√(1 + (chiSqDiv (K₁ w) (K₂ w)).toReal))
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at hamgm
    exact ((le_abs_self _).trans hcs).trans (by linarith)

/-- **Joint composition-product Pearson `χ²` Cauchy–Schwarz expectation perturbation**: for a
finite measure `P_W : Measure 𝒲`, Markov kernels `K₁, K₂ : Kernel 𝒲 𝒳` with
`∀ᵐ w ∂P_W, chiSqDiv (K₁ w) (K₂ w) ≠ ⊤` and integrable `w ↦ (chiSqDiv (K₁ w) (K₂ w)).toReal`,
and `r ∈ L²(P_W ⊗ₘ K₂)`, `|∫ p, r p ∂(P_W ⊗ₘ K₁) - ∫ p, r p ∂(P_W ⊗ₘ K₂)| ≤
  Real.sqrt (∫ w, (chiSqDiv (K₁ w) (K₂ w)).toReal ∂P_W) *
    Real.sqrt (∫ p, r p ^ 2 ∂(P_W ⊗ₘ K₂))`. -/
theorem abs_integral_compProd_sub_le_sqrt_chiSqDiv_mul {P_W : Measure 𝒲} [IsFiniteMeasure P_W]
    {K₁ K₂ : Kernel 𝒲 𝒳} [IsMarkovKernel K₁] [IsMarkovKernel K₂] {r : 𝒲 × 𝒳 → ℝ}
    (hχ_fin : ∀ᵐ w ∂P_W, chiSqDiv (K₁ w) (K₂ w) ≠ ⊤)
    (hχ_int : Integrable (fun w ↦ (chiSqDiv (K₁ w) (K₂ w)).toReal) P_W)
    (hr : MemLp r 2 (P_W ⊗ₘ K₂)) :
    |∫ p, r p ∂(P_W ⊗ₘ K₁) - ∫ p, r p ∂(P_W ⊗ₘ K₂)| ≤
      Real.sqrt (∫ w, (chiSqDiv (K₁ w) (K₂ w)).toReal ∂P_W) *
        Real.sqrt (∫ p, r p ^ 2 ∂(P_W ⊗ₘ K₂)) := by
  have hr_int₁ := integrable_compProd_of_memLp_two_of_chiSqDiv hχ_fin hχ_int hr
  have hr_int₂ : Integrable r (P_W ⊗ₘ K₂) := hr.integrable one_le_two
  have hr2_int : Integrable (fun p ↦ r p ^ 2) (P_W ⊗ₘ K₂) := hr.integrable_sq
  have hr2_outer_int : Integrable (fun w ↦ ∫ x, r (w, x) ^ 2 ∂(K₂ w)) P_W :=
    hr2_int.integral_compProd
  have hr_slice_memLp : ∀ᵐ w ∂P_W, MemLp (fun x ↦ r (w, x)) 2 (K₂ w) := by
    filter_upwards [hr.aestronglyMeasurable.compProd_mk_left, hr2_int.ae_of_compProd] with w ha hi
    exact (memLp_two_iff_integrable_sq ha).mpr hi
  let u : 𝒲 → ℝ := fun w ↦ √(chiSqDiv (K₁ w) (K₂ w)).toReal
  let v : 𝒲 → ℝ := fun w ↦ √(∫ x, r (w, x) ^ 2 ∂(K₂ w))
  have hu_sq : (fun w ↦ u w ^ 2) = fun w ↦ (chiSqDiv (K₁ w) (K₂ w)).toReal :=
    funext fun _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
  have hv_sq : (fun w ↦ v w ^ 2) = fun w ↦ ∫ x, r (w, x) ^ 2 ∂(K₂ w) :=
    funext fun _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hu_memLp : MemLp u 2 P_W := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hχ_int.aestronglyMeasurable)).mpr
    (hu_sq ▸ hχ_int)
  have hv_memLp : MemLp v 2 P_W := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hr2_outer_int.aestronglyMeasurable)).mpr
    (hv_sq ▸ hr2_outer_int)
  have hslice_int₁ : Integrable (fun w ↦ ∫ x, r (w, x) ∂(K₁ w)) P_W := hr_int₁.integral_compProd
  have hslice_int₂ : Integrable (fun w ↦ ∫ x, r (w, x) ∂(K₂ w)) P_W := hr_int₂.integral_compProd
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (by simpa using hu_memLp) (by simpa using hv_memLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hholder
  calc |∫ p, r p ∂(P_W ⊗ₘ K₁) - ∫ p, r p ∂(P_W ⊗ₘ K₂)|
      = |∫ w, ((∫ x, r (w, x) ∂(K₁ w)) - ∫ x, r (w, x) ∂(K₂ w)) ∂P_W| := by
        rw [Measure.integral_compProd hr_int₁, Measure.integral_compProd hr_int₂,
          ← integral_sub hslice_int₁ hslice_int₂]
    _ ≤ ∫ w, |(∫ x, r (w, x) ∂(K₁ w)) - ∫ x, r (w, x) ∂(K₂ w)| ∂P_W := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm fun w ↦ (∫ x, r (w, x) ∂(K₁ w)) - ∫ x, r (w, x) ∂(K₂ w)
    _ ≤ ∫ w, u w * v w ∂P_W := by
        refine integral_mono_ae (hslice_int₁.sub hslice_int₂).abs
          (hu_memLp.integrable_mul hv_memLp) ?_
        filter_upwards [hr_slice_memLp, hχ_fin] with w hmem hχw using
          (abs_integral_sub_integral_le_sqrt_integral_sq_mul_sqrt_chiSqDiv hmem hχw).trans_eq
            (mul_comm _ _)
    _ ≤ √(∫ w, u w ^ 2 ∂P_W) * √(∫ w, v w ^ 2 ∂P_W) := hholder
    _ = √(∫ w, (chiSqDiv (K₁ w) (K₂ w)).toReal ∂P_W) * √(∫ p, r p ^ 2 ∂(P_W ⊗ₘ K₂)) := by
        rw [hu_sq, hv_sq, Measure.integral_compProd hr2_int]

end JointChiSqPerturbation

/-! ### Concrete benchmark and sharpness witnesses on `Bool` -/

section ApproxWitnesses

private noncomputable abbrev fairBoolCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private lemma integral_fairBoolCoin (g : Bool → ℝ) :
    ∫ b, g b ∂fairBoolCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  simp only [fairBoolCoin, integral_bernoulliMeasure, smul_eq_mul]; ring

private def boolRevealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]

private lemma condExp_bot_fairBoolCoin (g : Bool → ℝ) :
    fairBoolCoin[g | (⊥ : MeasurableSpace Bool)] =ᵐ[fairBoolCoin]
      fun _ ↦ 2⁻¹ * g true + 2⁻¹ * g false := by
  have hm : (⊥ : MeasurableSpace Bool) ≤ (inferInstance : MeasurableSpace Bool) := bot_le
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
    (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
    stronglyMeasurable_const.aestronglyMeasurable
  change MeasurableSet[⊥] s at hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · rw [setIntegral_condExp hm Integrable.of_finite (by trivial), setIntegral_univ,
      setIntegral_univ, integral_fairBoolCoin, integral_const, probReal_univ, one_smul]

private def oneStepBoolFactor (c : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun b ↦ if b then c else 0 | _ + 2 => fun _ ↦ 1

private lemma isApproxEProcess_oneStepBoolFactor {c : ℝ} (hc : 0 ≤ c) {ε δ : ℕ → ℝ}
    (hε : ∀ k, 0 ≤ ε (k + 2)) (hδ : ∀ k, 0 ≤ δ (k + 2))
    (hstep1 : ∃ A : Set Bool,
      (fairBoolCoin[A.indicator (oneStepBoolFactor c 1) | (⊥ : MeasurableSpace Bool)]
        ≤ᵐ[fairBoolCoin] fun _ ↦ 1 + ε 1) ∧
      ((fun _ : Bool ↦ 1 - δ 1) ≤ᵐ[fairBoolCoin]
        fairBoolCoin[A.indicator (1 : Bool → ℝ) | (⊥ : MeasurableSpace Bool)])) :
    IsApproxEProcess (cumProdProcess (oneStepBoolFactor c)) boolRevealFiltration
      {fairBoolCoin} ε δ := by
  have hprob : ∀ Q ∈ ({fairBoolCoin} : Set (Measure Bool)), IsProbabilityMeasure Q := by
    rintro Q rfl; infer_instance
  refine isApproxEProcess_cumProdProcess hprob (fun n ↦ ?_) ?_ ?_ ?_
  · cases n
    · exact stronglyMeasurable_const
    · exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  · rintro Q rfl (_ | _ | k) hn
    · omega
    · exact Eventually.of_forall fun b ↦ by cases b <;> simp [oneStepBoolFactor, hc]
    · exact Eventually.of_forall fun _ ↦ zero_le_one
  · rintro Q rfl (_ | _ | k) hn
    · omega
    · exact ⟨c, Eventually.of_forall fun b ↦ by cases b <;> simp [oneStepBoolFactor, hc]⟩
    · exact ⟨1, Eventually.of_forall fun _ ↦ le_rfl⟩
  · rintro Q rfl (_ | _ | k) hn
    · omega
    · obtain ⟨A, hA1, hA2⟩ := hstep1
      exact ⟨A, by trivial, hA1, hA2⟩
    · have hce : fairBoolCoin[(1 : Bool → ℝ) | boolRevealFiltration (k + 1)] = fun _ ↦ (1 : ℝ) :=
        condExp_const (μ := fairBoolCoin) (boolRevealFiltration.le (k + 1)) (1 : ℝ)
      refine ⟨Set.univ, by trivial, ?_, ?_⟩
      · simp only [Set.indicator_univ, Nat.add_sub_cancel]
        rw [show oneStepBoolFactor c (k + 2) = (1 : Bool → ℝ) from rfl, hce]
        exact Eventually.of_forall fun _ ↦ by linarith [hε k]
      · simp only [Set.indicator_univ, Nat.add_sub_cancel]; rw [hce]
        exact Eventually.of_forall fun _ ↦ by linarith [hδ k]

/-- Concrete witnesses on `Bool` separating `IsApproxEProcess` from `IsEProcess` and demonstrating
sharpness of the finite-horizon approximate Ville product bound:
1. `E₁ = cumProdProcess f₁` has `ε 1 = 2⁻¹ > 0` and `δ = 0`, satisfies `IsApproxEProcess`, fails
   `IsEProcess`, and attains equality in `IsApproxEProcess.measureReal_exists_Icc_one_div_le_prod`.
2. `E₂ = cumProdProcess f₂` has `ε = 0` and `δ 1 = 2⁻¹ > 0`, satisfies `IsApproxEProcess`, and
   fails `IsEProcess`. -/
theorem exists_nontrivial_isApproxEProcess_and_not_isEProcess :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (f₁ f₂ : ℕ → Bool → ℝ) (ε δ : ℕ → ℝ),
        IsProbabilityMeasure P ∧ 0 < ε 1 ∧ 0 < δ 1 ∧
        IsApproxEProcess (cumProdProcess f₁) ℱ {P} ε 0 ∧
        ¬ IsEProcess (cumProdProcess f₁) ℱ P ∧
        P.real {b | ∃ n ∈ Finset.Icc 1 1, 1 / (3⁻¹ : ℝ) ≤ cumProdProcess f₁ n b} =
          (∑ n ∈ Finset.Icc 1 1, (0 : ℕ → ℝ) n) + 3⁻¹ * ∏ n ∈ Finset.Icc 1 1, (1 + ε n) ∧
        IsApproxEProcess (cumProdProcess f₂) ℱ {P} 0 δ ∧
        ¬ IsEProcess (cumProdProcess f₂) ℱ P := by
  let f₁ := oneStepBoolFactor 3
  let f₂ := oneStepBoolFactor 4
  let ε : ℕ → ℝ | 1 => 2⁻¹ | _ => 0
  let δ : ℕ → ℝ | 1 => 2⁻¹ | _ => 0
  have hE₁ : IsApproxEProcess (cumProdProcess f₁) boolRevealFiltration {fairBoolCoin} ε 0 := by
    refine isApproxEProcess_oneStepBoolFactor (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      ⟨Set.univ, ?_, ?_⟩
    · filter_upwards [condExp_bot_fairBoolCoin (f₁ 1)] with b hb
      simpa [f₁, oneStepBoolFactor, ε] using hb.trans_le (by norm_num [f₁, oneStepBoolFactor, ε])
    · simp only [Set.indicator_univ, Pi.zero_apply, sub_zero]
      have hce0 : fairBoolCoin[(1 : Bool → ℝ) | (⊥ : MeasurableSpace Bool)] = fun _ ↦ (1 : ℝ) :=
        condExp_const (μ := fairBoolCoin) bot_le (1 : ℝ)
      rw [hce0]
  have hnot₁ : ¬ IsEProcess (cumProdProcess f₁) boolRevealFiltration fairBoolCoin := fun hep ↦ by
    have hle := hep.integral_le_one 1
    rw [integral_fairBoolCoin] at hle; norm_num [f₁, oneStepBoolFactor] at hle
  have hsharp : fairBoolCoin.real
      {b | ∃ n ∈ Finset.Icc 1 1, 1 / (3⁻¹ : ℝ) ≤ cumProdProcess f₁ n b} =
      (∑ n ∈ Finset.Icc 1 1, (0 : ℕ → ℝ) n) + 3⁻¹ * ∏ n ∈ Finset.Icc 1 1, (1 + ε n) := by
    have hset : {b : Bool | ∃ n ∈ Finset.Icc 1 1, 1 / (3⁻¹ : ℝ) ≤ cumProdProcess f₁ n b} =
        {true} := by ext b; cases b <;> simp [f₁, oneStepBoolFactor]
    rw [hset]; simp [fairBoolCoin, ε]; norm_num
  have hE₂ : IsApproxEProcess (cumProdProcess f₂) boolRevealFiltration {fairBoolCoin} 0 δ := by
    refine isApproxEProcess_oneStepBoolFactor (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      ⟨{false}, ?_, ?_⟩
    · have hind0 : ({false} : Set Bool).indicator (f₂ 1) = 0 := by
        ext b; cases b <;> simp [f₂, oneStepBoolFactor]
      rw [hind0, condExp_zero]; exact Eventually.of_forall fun _ ↦ by norm_num
    · filter_upwards [condExp_bot_fairBoolCoin
        (({false} : Set Bool).indicator (1 : Bool → ℝ))] with b hb
      rw [hb]; norm_num [δ]
  have hnot₂ : ¬ IsEProcess (cumProdProcess f₂) boolRevealFiltration fairBoolCoin := fun hep ↦ by
    have hle := hep.integral_le_one 1
    rw [integral_fairBoolCoin] at hle; norm_num [f₂, oneStepBoolFactor] at hle
  exact ⟨inferInstance, fairBoolCoin, boolRevealFiltration, f₁, f₂, ε, δ, inferInstance,
    by norm_num [ε], by norm_num [δ], hE₁, hnot₁, hsharp, hE₂, hnot₂⟩

end ApproxWitnesses

/-- Concrete tightness witness on `Bool` for `ProbabilityTheory.probTvDist` and
`ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist`: `δ_true` and `δ_false` attain
`probTvDist = 1` and `|∫ x, f x ∂δ_true - ∫ x, f x ∂δ_false| = 2 = 2 * probTvDist δ_true δ_false`.
-/
theorem exists_nontrivial_probTvDist_tight_witness :
    Nontrivial Bool ∧
      ∃ (μ ν : Measure Bool) (f : Bool → ℝ),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        (∀ b, |f b| ≤ 1) ∧ probTvDist μ ν = 1 ∧
        |∫ b, f b ∂μ - ∫ b, f b ∂ν| = 2 * probTvDist μ ν * 1 := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := Measure.dirac false
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have htv : probTvDist μ ν = 1 := by rw [probTvDist_dirac_left]; simp [ν]
  refine ⟨inferInstance, μ, ν, f, inferInstance, inferInstance,
    fun b ↦ by cases b <;> norm_num [f], htv, ?_⟩
  rw [htv]; simp [μ, ν, f]; norm_num

end Papers.arxiv_2610_11388
