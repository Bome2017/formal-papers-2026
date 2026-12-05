module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xijia Liu, "Rethinking Individual Risk and
   Aggregation in Survival Analysis: A Latent Mechanism Framework", arXiv:2603.24276 (v1),
   https://arxiv.org/abs/2603.24276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Sub
public import Papers.arxiv_2603_24276.ObservableInfo

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Degeneracy, Conditional Local Richness, and Structural Non-Identifiability

Section 3 and Appendix B of Xijia Liu, `arXiv:2603.24276v1`: non-degeneracy, conditional local
richness, survival aggregation, two-point mixture perturbations, structural non-identifiability,
Dirac boundary identifiability, a smooth witness, and a zero-atom uniqueness counterexample.

## Main declarations
- `Papers.arxiv_2603_24276.IsNonDegenerateMeasure`,
  `Papers.arxiv_2603_24276.IsLocalRichnessFamily`,
  `Papers.arxiv_2603_24276.ConditionalLocalRichness`,
  `Papers.arxiv_2603_24276.observationOperator`, `Papers.arxiv_2603_24276.localMixtureMeasure`,
  `Papers.arxiv_2603_24276.perturbedMechanismLaw`.
- `Papers.arxiv_2603_24276.observationOperator_not_injective`,
  `Papers.arxiv_2603_24276.structural_nonidentifiability_individual`,
  `Papers.arxiv_2603_24276.structural_nonidentifiability_hazard`,
  `Papers.arxiv_2603_24276.pointMass_survival_identifiable`,
  `Papers.arxiv_2603_24276.smoothLocalRichnessMechanism`,
  `Papers.arxiv_2603_24276.exists_localRichness_unique_preimage_of_zero_atom`.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:493-586`, `966-1049`: `\label{ass:local_richness}`,
  `\label{thm:nonid-individual}`, `\label{proof:thm_nonid}`, `\label{eq:baseline-mu0}`,
  `\label{eq:local-variation}`, `\label{eq:mu-eps}`, and `\label{eq:mu0-eps}`.

## Formalization notes
In `M0_arXiv_v1_afterSS.tex:1002-1003` (`arXiv:2603.24276v1`), `μ_ε := μ₀ - η δ_{θ₀} + η ν_ε` uses
`0 < η ≤ μ₀({θ₀})`; `exists_localRichness_unique_preimage_of_zero_atom` shows a fixed `μ₀` can be
the unique preimage when `μ₀ {θ₀} = 0`, so `observationOperator_not_injective` is unconditional
while `structural_nonidentifiability_individual` requires `0 < μ₀ {θ₀}`.
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276
section GeneralTheory
variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]

/-! ### 1. Non-degeneracy, conditional local richness, and the observation operator -/

/-- Measurability of `M.individualSurvival : ΘSpace → (ℝ → ℝ)` into the product σ-algebra. -/
@[fun_prop] theorem IndividualHazardMechanism.measurable_individualSurvival_pi
    (M : IndividualHazardMechanism Ω ΘSpace) : Measurable M.individualSurvival := by
  exact measurable_pi_iff.mpr M.measurable_individualSurvival

/-- Non-collapse of a mechanism measure `μ` on `ΘSpace` to any Dirac point mass. -/
def IsNonDegenerateMeasure (μ : Measure ΘSpace) : Prop := ∀ θ : ΘSpace, μ ≠ Measure.dirac θ
theorem isNonDegenerateMeasure_def (μ : Measure ΘSpace) :
    IsNonDegenerateMeasure μ = (∀ θ : ΘSpace, μ ≠ Measure.dirac θ) := by rfl
@[simp] theorem isNonDegenerateMeasure_iff (μ : Measure ΘSpace) :
    IsNonDegenerateMeasure μ ↔ ∀ θ : ΘSpace, μ ≠ Measure.dirac θ := by rfl

/-- Local richness family around `θ₀` with `S_{θ(ε)}(t) = S_{θ₀}(t) * (1 + ε * g(t))`. -/
def IsLocalRichnessFamily (M : IndividualHazardMechanism Ω ΘSpace) (θ₀ : ΘSpace) (g : ℝ → ℝ)
    (δ : ℝ) (θ : ℝ → ΘSpace) : Prop :=
  0 < δ ∧ Measurable g ∧ (∃ B : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → |g t| ≤ B) ∧ (∃ t : ℝ, 0 ≤ t ∧ g t ≠ 0) ∧
    Measurable θ ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo (-δ) δ → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      M.individualSurvival (θ ε) t = M.individualSurvival θ₀ t * (1 + ε * g t)
theorem isLocalRichnessFamily_def (M : IndividualHazardMechanism Ω ΘSpace) (θ₀ : ΘSpace)
    (g : ℝ → ℝ) (δ : ℝ) (θ : ℝ → ΘSpace) : IsLocalRichnessFamily M θ₀ g δ θ ↔ 0 < δ ∧
      Measurable g ∧ (∃ B : ℝ, ∀ ⦃t : ℝ⦄, 0 ≤ t → |g t| ≤ B) ∧ (∃ t : ℝ, 0 ≤ t ∧ g t ≠ 0) ∧
      Measurable θ ∧ ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo (-δ) δ → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        M.individualSurvival (θ ε) t = M.individualSurvival θ₀ t * (1 + ε * g t) := by rfl

/-- Every local-richness perturbation profile `g` vanishes at `t = 0` since `S_θ(0) = 1`. -/
theorem IsLocalRichnessFamily.apply_zero_eq_zero {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace}
    (h : IsLocalRichnessFamily M θ₀ g δ θ) : g 0 = 0 := by
  have h0 := h.2.2.2.2.2 (ε := δ / 2) ⟨by linarith [h.1], by linarith [h.1]⟩ (le_refl (0 : ℝ))
  rw [M.individualSurvival_zero, M.individualSurvival_zero] at h0; nlinarith [h.1]

/-- Conditional local richness of `M`: existence of a local richness family `(θ₀, g, δ, θ)`. -/
def ConditionalLocalRichness (M : IndividualHazardMechanism Ω ΘSpace) : Prop :=
  ∃ θ₀ g δ θ, IsLocalRichnessFamily M θ₀ g δ θ
theorem conditionalLocalRichness_def (M : IndividualHazardMechanism Ω ΘSpace) :
    ConditionalLocalRichness M = ∃ θ₀ g δ θ, IsLocalRichnessFamily M θ₀ g δ θ := by rfl
@[simp] theorem conditionalLocalRichness_iff (M : IndividualHazardMechanism Ω ΘSpace) :
    ConditionalLocalRichness M ↔ ∃ θ₀ g δ θ, IsLocalRichnessFamily M θ₀ g δ θ := by rfl

/-- Aggregation (observation) operator `μ ↦ (t ↦ ∫ θ, S_θ(t) ∂μ)`. -/
noncomputable def observationOperator (M : IndividualHazardMechanism Ω ΘSpace)
    (μ : Measure ΘSpace) (t : ℝ) : ℝ := ∫ θ, M.individualSurvival θ t ∂μ
theorem observationOperator_def (M : IndividualHazardMechanism Ω ΘSpace) (μ : Measure ΘSpace)
    (t : ℝ) : observationOperator M μ t = ∫ θ, M.individualSurvival θ t ∂μ := by rfl

/-- Evaluating `observationOperator` at `Measure.dirac θ` recovers `M.individualSurvival θ`. -/
@[simp] theorem observationOperator_dirac (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace)
    (t : ℝ) : observationOperator M (Measure.dirac θ) t = M.individualSurvival θ t := by
  rw [observationOperator_def]
  exact integral_dirac' _ θ (M.measurable_individualSurvival t).stronglyMeasurable

/-! ### 2. Local two-point mixture perturbations and structural non-identifiability -/

/-- Two-point mixture `ν_ε = α • δ_{θ(ε)} + (1 - α) • δ_{θ(-(α / (1 - α)) * ε)}`. -/
noncomputable def localMixtureMeasure (θ : ℝ → ΘSpace) (α ε : ℝ) : Measure ΘSpace :=
  ENNReal.ofReal α • Measure.dirac (θ ε) +
    ENNReal.ofReal (1 - α) • Measure.dirac (θ (-(α / (1 - α)) * ε))
theorem localMixtureMeasure_def (θ : ℝ → ΘSpace) (α ε : ℝ) : localMixtureMeasure θ α ε =
    ENNReal.ofReal α • Measure.dirac (θ ε) +
      ENNReal.ofReal (1 - α) • Measure.dirac (θ (-(α / (1 - α)) * ε)) := by rfl

/-- Local replacement measure `μ_ε = (μ₀ - η • δ_{θ₀}) + η • ν_ε`. -/
noncomputable def perturbedMechanismLaw (μ₀ : Measure ΘSpace) (θ₀ : ΘSpace) (θ : ℝ → ΘSpace)
    (α η ε : ℝ) : Measure ΘSpace :=
  (μ₀ - ENNReal.ofReal η • Measure.dirac θ₀) + ENNReal.ofReal η • localMixtureMeasure θ α ε
theorem perturbedMechanismLaw_def (μ₀ : Measure ΘSpace) (θ₀ : ΘSpace) (θ : ℝ → ΘSpace)
    (α η ε : ℝ) : perturbedMechanismLaw μ₀ θ₀ θ α η ε =
      (μ₀ - ENNReal.ofReal η • Measure.dirac θ₀) +
        ENNReal.ofReal η • localMixtureMeasure θ α ε := by rfl
private theorem isFiniteMeasure_smul_of_lt_top {α₀ : Type*} [MeasurableSpace α₀] (μ : Measure α₀)
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c < ⊤) : IsFiniteMeasure (c • μ) := by
  exact ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc (measure_lt_top μ _)⟩
private theorem isFiniteMeasure_ofReal_smul {α₀ : Type*} [MeasurableSpace α₀] (μ : Measure α₀)
    [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • μ) := by
  exact isFiniteMeasure_smul_of_lt_top μ ENNReal.ofReal_lt_top
private theorem observationOperator_add_smul_dirac (M : IndividualHazardMechanism Ω ΘSpace)
    {a b : ℝ≥0∞} (ha : a < ⊤) (hb : b < ⊤) (x y : ΘSpace) (t : ℝ) :
    observationOperator M (a • Measure.dirac x + b • Measure.dirac y) t =
      a.toReal * M.individualSurvival x t + b.toReal * M.individualSurvival y t := by
  have _ := isFiniteMeasure_smul_of_lt_top (Measure.dirac x) ha
  have _ := isFiniteMeasure_smul_of_lt_top (Measure.dirac y) hb
  have hsm := (M.measurable_individualSurvival t).stronglyMeasurable
  rw [observationOperator_def, integral_add_measure (M.integrable_individualSurvival _ t)
      (M.integrable_individualSurvival _ t), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm]
private theorem observationOperator_add_ofReal_smul (M : IndividualHazardMechanism Ω ΘSpace)
    (μ ν : Measure ΘSpace) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (η t : ℝ) :
    observationOperator M (μ + ENNReal.ofReal η • ν) t =
      observationOperator M μ t + (ENNReal.ofReal η).toReal * observationOperator M ν t := by
  have _ := isFiniteMeasure_ofReal_smul ν η
  rw [observationOperator_def, integral_add_measure (M.integrable_individualSurvival _ t)
      (M.integrable_individualSurvival _ t), integral_smul_measure, smul_eq_mul,
    ← observationOperator_def, ← observationOperator_def]
private theorem smul_dirac_le_of_le_singleton {μ₀ : Measure ΘSpace} {θ₀ : ΘSpace} {η : ℝ}
    (hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀}) : ENNReal.ofReal η • Measure.dirac θ₀ ≤ μ₀ := by
  refine Measure.le_intro fun s hs _ ↦ ?_; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' θ₀ hs]
  by_cases hθ₀ : θ₀ ∈ s
  · rw [Set.indicator_of_mem hθ₀, Pi.one_apply, mul_one]
    exact hη_le.trans (measure_mono (Set.singleton_subset_iff.mpr hθ₀))
  · rw [Set.indicator_of_notMem hθ₀, mul_zero]; exact zero_le
private theorem isProbabilityMeasure_localMixtureMeasure (θ : ℝ → ΘSpace) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) : IsProbabilityMeasure (localMixtureMeasure θ α ε) := by
  refine ⟨?_⟩; rw [localMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα.1.le (sub_nonneg.mpr hα.2.le), add_sub_cancel, ENNReal.ofReal_one]

/-- `perturbedMechanismLaw μ₀ θ₀ θ α η ε` is a probability measure when `ofReal η ≤ μ₀ {θ₀}`. -/
theorem isProbabilityMeasure_perturbedMechanismLaw {μ₀ : Measure ΘSpace} [IsProbabilityMeasure μ₀]
    {θ₀ : ΘSpace} (θ : ℝ → ΘSpace) {α η : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀}) (ε : ℝ) :
    IsProbabilityMeasure (perturbedMechanismLaw μ₀ θ₀ θ α η ε) := by
  have _ := isFiniteMeasure_ofReal_smul (Measure.dirac θ₀) η
  have _ := isProbabilityMeasure_localMixtureMeasure θ hα ε; refine ⟨?_⟩
  rw [perturbedMechanismLaw_def, add_apply,
    Measure.sub_apply MeasurableSet.univ (smul_dirac_le_of_le_singleton hη_le), smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, measure_univ, mul_one]
  exact tsub_add_cancel_of_le ((hη_le.trans (measure_mono (subset_univ _))).trans_eq measure_univ)
private theorem neg_ratio_mem_Ioo {δ α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hε : |ε| < min δ ((1 - α) / α * δ)) :
    ε ∈ Set.Ioo (-δ) δ ∧ -(α / (1 - α)) * ε ∈ Set.Ioo (-δ) δ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2; have hrat : 0 < α / (1 - α) := div_pos hα.1 h1α
  refine ⟨abs_lt.mp (hε.trans_le (min_le_left _ _)), abs_lt.mp ?_⟩
  rw [abs_mul, abs_neg, abs_of_pos hrat]; exact (mul_lt_mul_of_pos_left
    (hε.trans_le (min_le_right _ _)) hrat).trans_eq (by field_simp [hα.1.ne', h1α.ne'])

/-- `perturbedMechanismLaw μ₀ θ₀ θ α η ε` preserves `observationOperator M μ₀` on `[0, ∞)`. -/
theorem observationOperator_perturbedMechanismLaw {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    {μ₀ : Measure ΘSpace} [IsFiniteMeasure μ₀] {α η ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀}) (hε : |ε| < min δ ((1 - α) / α * δ)) {t : ℝ} (ht : 0 ≤ t) :
    observationOperator M (perturbedMechanismLaw μ₀ θ₀ θ α η ε) t = observationOperator M μ₀ t := by
  obtain ⟨hε_mem, hε'_mem⟩ := neg_ratio_mem_Ioo hα hε; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have _ := isProbabilityMeasure_localMixtureMeasure θ hα ε
  have _ := isFiniteMeasure_ofReal_smul (Measure.dirac θ₀) η
  have _ := isFiniteMeasure_ofReal_smul (localMixtureMeasure θ α ε) η
  have _ : IsFiniteMeasure (μ₀ - ENNReal.ofReal η • Measure.dirac θ₀) :=
    isFiniteMeasure_of_le μ₀ Measure.sub_le
  have _ : IsFiniteMeasure (perturbedMechanismLaw μ₀ θ₀ θ α η ε) := by
    rw [perturbedMechanismLaw_def]; infer_instance
  have hmix : observationOperator M (localMixtureMeasure θ α ε) t = M.individualSurvival θ₀ t := by
    rw [localMixtureMeasure_def, observationOperator_add_smul_dirac M ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hα.1.le, ENNReal.toReal_ofReal h1α.le,
      hrich.2.2.2.2.2 hε_mem ht, hrich.2.2.2.2.2 hε'_mem ht]; field_simp [h1α.ne']; ring
  have heq := congrArg (fun ν ↦ observationOperator M ν t) (show
      perturbedMechanismLaw μ₀ θ₀ θ α η ε + ENNReal.ofReal η • Measure.dirac θ₀ =
        μ₀ + ENNReal.ofReal η • localMixtureMeasure θ α ε by
    rw [perturbedMechanismLaw_def, add_right_comm,
      Measure.sub_add_cancel_of_le (smul_dirac_le_of_le_singleton hη_le)])
  rw [observationOperator_add_ofReal_smul, observationOperator_add_ofReal_smul,
    observationOperator_dirac, hmix] at heq; linarith
private theorem IsLocalRichnessFamily.exists_pos_injOn {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (h : IsLocalRichnessFamily M θ₀ g δ θ) :
    ∃ t₀ > 0, Set.InjOn (fun ξ ↦ M.individualSurvival (θ ξ) t₀) (Set.Ioo (-δ) δ) := by
  have hg0 := h.apply_zero_eq_zero; rcases h with ⟨-, -, -, ⟨t₀, ht₀, hgt₀⟩, -, hsurv⟩
  refine ⟨t₀, lt_of_le_of_ne ht₀ fun h0 ↦ hgt₀ (h0 ▸ hg0), fun ξ₁ h1 ξ₂ h2 heq ↦ ?_⟩
  dsimp only at heq; rw [hsurv h1 ht₀, hsurv h2 ht₀] at heq
  have hlin := mul_left_cancel₀ (M.individualSurvival_pos θ₀ t₀).ne' heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (ξ₁ - ξ₂) * g t₀ = 0)).resolve_right hgt₀)
private theorem perturbedMechanismLaw_ne_on_set {μ₀ : Measure ΘSpace} [IsFiniteMeasure μ₀]
    {θ₀ : ΘSpace} {θ : ℝ → ΘSpace} {α η ε₁ ε₂ : ℝ} {s : Set ΘSpace} (hs : MeasurableSet s)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη_pos : 0 < η) (hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀})
    (h₁ : θ ε₁ ∈ s) (h₂ : θ ε₂ ∉ s) (h₂' : θ (-(α / (1 - α)) * ε₂) ∉ s) :
    perturbedMechanismLaw μ₀ θ₀ θ α η ε₁ s ≠ perturbedMechanismLaw μ₀ θ₀ θ α η ε₂ s := by
  have _ := isFiniteMeasure_ofReal_smul (Measure.dirac θ₀) η
  have hmix₂ : localMixtureMeasure θ α ε₂ s = 0 := by
    rw [localMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h₂,
      Set.indicator_of_notMem h₂', mul_zero, mul_zero, add_zero]
  have hmix₁ : 0 < ENNReal.ofReal η * localMixtureMeasure θ α ε₁ s := by
    rw [localMixtureMeasure_def, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' (θ ε₁) hs,
      Set.indicator_of_mem h₁, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη_pos).ne'
      (ENNReal.ofReal_pos.mpr hα.1).ne') (mul_le_mul_right le_self_add _)
  rw [perturbedMechanismLaw_def, perturbedMechanismLaw_def, add_apply, add_apply,
    Measure.sub_apply hs (smul_dirac_le_of_le_singleton hη_le), smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hmix₂, mul_zero, add_zero]
  exact (ENNReal.lt_add_right (ne_top_of_le_ne_top (measure_ne_top μ₀ s) tsub_le_self)
    hmix₁.ne').ne'

/-- Distinct positive amplitudes `ε₁ ≠ ε₂` induce distinct survival-path distributions. -/
theorem perturbedMechanismLaw_map_individualSurvival_ne {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    {μ₀ : Measure ΘSpace} [IsFiniteMeasure μ₀] {α η ε₁ ε₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη_pos : 0 < η) (hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀}) (hε₁_pos : 0 < ε₁)
    (hε₁_lt : ε₁ < min δ ((1 - α) / α * δ)) (hε₂_pos : 0 < ε₂)
    (hε₂_lt : ε₂ < min δ ((1 - α) / α * δ)) (hne : ε₁ ≠ ε₂) :
    (perturbedMechanismLaw μ₀ θ₀ θ α η ε₁).map M.individualSurvival ≠
      (perturbedMechanismLaw μ₀ θ₀ θ α η ε₂).map M.individualSurvival := by
  obtain ⟨hε₁_mem, _⟩ := neg_ratio_mem_Ioo hα (by rwa [abs_of_pos hε₁_pos])
  obtain ⟨hε₂_mem, hε₂'_mem⟩ := neg_ratio_mem_Ioo hα (by rwa [abs_of_pos hε₂_pos])
  obtain ⟨t₀, -, hS_inj⟩ := hrich.exists_pos_injOn
  set E₁ : Set (ℝ → ℝ) := {S | S t₀ = M.individualSurvival (θ ε₁) t₀}
  have hE₁ : MeasurableSet E₁ := measurable_pi_apply t₀ (measurableSet_singleton _)
  have hε₂'_lt : -(α / (1 - α)) * ε₂ < 0 := by
    linarith [mul_pos (div_pos hα.1 (sub_pos.mpr hα.2)) hε₂_pos]
  intro hmap_eq; have hval := congrArg (fun ν ↦ ν E₁) hmap_eq
  rw [Measure.map_apply M.measurable_individualSurvival_pi hE₁,
    Measure.map_apply M.measurable_individualSurvival_pi hE₁] at hval
  exact perturbedMechanismLaw_ne_on_set (M.measurable_individualSurvival_pi hE₁) hα hη_pos hη_le
    rfl (fun hm ↦ hne.symm (hS_inj hε₂_mem hε₁_mem hm))
    (fun hm ↦ (by linarith : -(α / (1 - α)) * ε₂ ≠ ε₁) (hS_inj hε₂'_mem hε₁_mem hm)) hval
private theorem exists_perturbed_sequence {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    (μ₀ : Measure ΘSpace) [IsProbabilityMeasure μ₀] (hμ₀ : 0 < μ₀ {θ₀}) : ∃ μ : ℕ → Measure ΘSpace,
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsNonDegenerateMeasure (μ k)) ∧
      (∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (μ k) t = observationOperator M μ₀ t) ∧
      Function.Injective μ ∧ Function.Injective (fun k ↦ (μ k).map M.individualSurvival) ∧
      ((∀ θ' : ΘSpace, ContinuousOn (M.hazard θ') (Set.Ioi 0)) →
        Function.Injective (fun k ↦ (μ k).map M.hazard)) := by
  have hδ : 0 < δ := hrich.1; obtain ⟨t₀, ht₀_pos, hS_inj⟩ := hrich.exists_pos_injOn
  have htoReal_pos : 0 < (μ₀ {θ₀}).toReal := ENNReal.toReal_pos hμ₀.ne' (measure_ne_top μ₀ _)
  set η : ℝ := (μ₀ {θ₀}).toReal / 2; have hη_pos : 0 < η := half_pos htoReal_pos
  have hη_le : ENNReal.ofReal η ≤ μ₀ {θ₀} := (ENNReal.ofReal_le_ofReal
    (half_le_self htoReal_pos.le)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ₀ _))
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set εs : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < εs k := fun k ↦ div_pos hδ (by positivity)
  have hε_lt : ∀ k : ℕ, εs k < min δ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) * δ) := fun k ↦ by
    rw [show (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) * δ = δ by ring, min_self]
    exact div_lt_self hδ (by linarith : (1 : ℝ) < (k : ℝ) + 2)
  have hε_abs : ∀ k : ℕ, |εs k| < min δ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) * δ) := fun k ↦ by
    rw [abs_of_pos (hε_pos k)]; exact hε_lt k
  have hε_inj : Function.Injective εs := fun k₁ k₂ heq ↦ by
    rw [div_eq_div_iff (by positivity : (0 : ℝ) < k₁ + 2).ne'
      (by positivity : (0 : ℝ) < k₂ + 2).ne'] at heq
    exact Nat.cast_injective (by nlinarith [hδ] : (k₁ : ℝ) = (k₂ : ℝ))
  have hmapS : Function.Injective
      (fun k ↦ (perturbedMechanismLaw μ₀ θ₀ θ (1 / 2) η (εs k)).map M.individualSurvival) :=
    fun k₁ k₂ hmap_eq ↦ by_contra fun hne ↦ perturbedMechanismLaw_map_individualSurvival_ne hrich hα
      hη_pos hη_le (hε_pos k₁) (hε_lt k₁) (hε_pos k₂) (hε_lt k₂) (fun hε ↦ hne (hε_inj hε)) hmap_eq
  refine ⟨fun k ↦ perturbedMechanismLaw μ₀ θ₀ θ (1 / 2) η (εs k),
    fun k ↦ isProbabilityMeasure_perturbedMechanismLaw θ hα hη_le (εs k), fun k z hdirac ↦ ?_,
    fun k t ht ↦ observationOperator_perturbedMechanismLaw hrich hα hη_le (hε_abs k) ht,
    fun k₁ k₂ hμ ↦ hmapS (congrArg (fun ν ↦ ν.map M.individualSurvival) hμ),
    hmapS, fun hcont k₁ k₂ hmap_eq ↦ ?_⟩
  · dsimp only at hdirac; obtain ⟨hk_mem, hk'_mem⟩ := neg_ratio_mem_Ioo hα (hε_abs k)
    rw [show -((1 / 2 : ℝ) / (1 - 1 / 2)) * εs k = -εs k by ring] at hk'_mem
    have hcpos : 0 < ENNReal.ofReal η * ENNReal.ofReal (1 / 2) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hη_pos).ne' (by simp)
    let S (ξ : ℝ) : Set ΘSpace := {θ' | M.individualSurvival θ' t₀ = M.individualSurvival (θ ξ) t₀}
    have heq_of : ∀ {ξ : ℝ}, (ξ = εs k ∨ ξ = -εs k) →
        M.individualSurvival z t₀ = M.individualSurvival (θ ξ) t₀ := fun {ξ} hξ ↦ by
      by_contra hne; have hS : MeasurableSet (S ξ) :=
        M.measurable_individualSurvival t₀ (measurableSet_singleton _)
      have hp : 0 < perturbedMechanismLaw μ₀ θ₀ θ (1 / 2) η (εs k) (S ξ) := by
        rw [perturbedMechanismLaw_def, add_apply, smul_apply, smul_eq_mul, localMixtureMeasure_def,
          show -((1 / 2 : ℝ) / (1 - 1 / 2)) * εs k = -εs k by ring,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, add_apply, smul_apply, smul_apply, smul_eq_mul,
          smul_eq_mul, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
        rcases hξ with rfl | rfl
        · rw [Set.indicator_of_mem (a := θ (εs k)) rfl, Pi.one_apply, mul_one]
          exact lt_of_lt_of_le hcpos ((mul_le_mul_right le_self_add _).trans le_add_self)
        · rw [Set.indicator_of_mem (a := θ (-εs k)) rfl, Pi.one_apply, mul_one]
          exact lt_of_lt_of_le hcpos ((mul_le_mul_right le_add_self _).trans le_add_self)
      rw [hdirac, Measure.dirac_apply' z hS, indicator_of_notMem hne] at hp; exact lt_irrefl 0 hp
    exact (by linarith [hε_pos k] : εs k ≠ -εs k)
      (hS_inj hk_mem hk'_mem ((heq_of (Or.inl rfl)).symm.trans (heq_of (Or.inr rfl))))
  · by_contra hne; obtain ⟨h1_mem, _⟩ := neg_ratio_mem_Ioo hα (hε_abs k₁)
    obtain ⟨h2_mem, h2'_mem⟩ := neg_ratio_mem_Ioo hα (hε_abs k₂)
    set B₁ : Set (ℝ → ℝ) :=
      ⋂ (q : {q : ℚ // (0 : ℝ) < q}), {h : ℝ → ℝ | h (q : ℝ) = M.hazard (θ (εs k₁)) (q : ℝ)}
    have hB₁ : MeasurableSet B₁ :=
      MeasurableSet.iInter fun q ↦ measurable_pi_apply (q : ℝ) (measurableSet_singleton _)
    have hnot : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (-δ) δ → ξ ≠ εs k₁ → θ ξ ∉ M.hazard ⁻¹' B₁ := by
      intro ξ hξ hξ_ne hmem; refine hξ_ne (hS_inj hξ h1_mem ?_); dsimp only
      have hpt : Set.EqOn (M.hazard (θ ξ)) (M.hazard (θ (εs k₁))) (Set.Ioc 0 t₀) := fun u hu ↦ by
        by_contra hdiff; obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
          (((hcont (θ ξ) u hu.1).sub (hcont (θ (εs k₁)) u hu.1)).continuousAt
            (isOpen_Ioi.mem_nhds hu.1))
          |M.hazard (θ ξ) u - M.hazard (θ (εs k₁)) u| (abs_pos.mpr (sub_ne_zero.mpr hdiff))
        obtain ⟨q, huq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right u hr)
        have hq : M.hazard (θ ξ) q = M.hazard (θ (εs k₁)) q :=
          Set.mem_iInter.mp hmem ⟨q, hu.1.trans huq⟩
        have hv := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huq)]; linarith)
        simp only [Real.dist_eq, Pi.sub_apply, hq, sub_self, zero_sub, abs_neg] at hv
        exact lt_irrefl _ hv
      rw [M.individualSurvival_of_nonneg _ ht₀_pos.le, M.individualSurvival_of_nonneg _ ht₀_pos.le,
        intervalIntegral.integral_of_le ht₀_pos.le, intervalIntegral.integral_of_le ht₀_pos.le,
        setIntegral_congr_fun measurableSet_Ioc hpt]
    have hval := congrArg (fun ν ↦ ν B₁) hmap_eq; dsimp only at hval
    rw [Measure.map_apply M.measurable_hazard_pi hB₁,
      Measure.map_apply M.measurable_hazard_pi hB₁] at hval
    exact perturbedMechanismLaw_ne_on_set (M.measurable_hazard_pi hB₁) hα hη_pos hη_le
      (Set.mem_iInter.mpr fun _ ↦ rfl) (hnot h2_mem fun hε ↦ hne (hε_inj hε.symm))
      (hnot h2'_mem (by linarith [hε_pos k₁, hε_pos k₂])) hval

/-- Structural non-identifiability at any probability measure `μ₀` with `0 < μ₀ {θ₀}`. -/
theorem structural_nonidentifiability_individual {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    (μ₀ : Measure ΘSpace) [IsProbabilityMeasure μ₀] (hμ₀ : 0 < μ₀ {θ₀}) : ∃ μ : ℕ → Measure ΘSpace,
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsNonDegenerateMeasure (μ k)) ∧
      (∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (μ k) t = observationOperator M μ₀ t) ∧
      Function.Injective μ ∧ Function.Injective (fun k ↦ (μ k).map M.individualSurvival) := by
  obtain ⟨μ, h1, h2, h3, h4, h5, -⟩ := exists_perturbed_sequence hrich μ₀ hμ₀
  exact ⟨μ, h1, h2, h3, h4, h5⟩

/-- Hazard-trajectory non-identifiability under positive-time hazard continuity. -/
theorem structural_nonidentifiability_hazard {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    (hcont : ∀ θ' : ΘSpace, ContinuousOn (M.hazard θ') (Set.Ioi 0))
    (μ₀ : Measure ΘSpace) [IsProbabilityMeasure μ₀] (hμ₀ : 0 < μ₀ {θ₀}) : ∃ μ : ℕ → Measure ΘSpace,
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsNonDegenerateMeasure (μ k)) ∧
      (∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (μ k) t = observationOperator M μ₀ t) ∧
      Function.Injective (fun k ↦ (μ k).map M.individualSurvival) ∧
      Function.Injective (fun k ↦ (μ k).map M.hazard) := by
  obtain ⟨μ, h1, h2, h3, -, h5, h6⟩ := exists_perturbed_sequence hrich μ₀ hμ₀
  exact ⟨μ, h1, h2, h3, h5, h6 hcont⟩

/-- Unconditional non-injectivity of `observationOperator M` under `ConditionalLocalRichness M`. -/
theorem observationOperator_not_injective {M : IndividualHazardMechanism Ω ΘSpace}
    (hrich : ConditionalLocalRichness M) : ∃ μ : ℕ → Measure ΘSpace,
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsNonDegenerateMeasure (μ k)) ∧
      (∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (μ k) t = observationOperator M (μ 0) t) ∧
      Function.Injective μ ∧ Function.Injective (fun k ↦ (μ k).map M.individualSurvival) := by
  obtain ⟨θ₀, g, δ, θ, hfam⟩ := hrich
  have hatom : 0 < (Measure.dirac θ₀ : Measure ΘSpace) {θ₀} := by
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton θ₀)]; exact zero_lt_one
  obtain ⟨μ, hp, hnd, hobs, hinj, hmap⟩ :=
    structural_nonidentifiability_individual hfam (Measure.dirac θ₀) hatom
  exact ⟨μ, hp, hnd, fun k t ht ↦ (hobs k ht).trans (hobs 0 ht).symm, hinj, hmap⟩

/-- Specialization of `structural_nonidentifiability_individual` to `condMechanismLaw M X P x`. -/
theorem structural_nonidentifiability_condMechanismLaw {M : IndividualHazardMechanism Ω ΘSpace}
    {θ₀ : ΘSpace} {g : ℝ → ℝ} {δ : ℝ} {θ : ℝ → ΘSpace} (hrich : IsLocalRichnessFamily M θ₀ g δ θ)
    (X : Ω → XSpace) (P : Measure Ω) [IsFiniteMeasure P] {x : XSpace} (hx : P (X ⁻¹' {x}) ≠ 0)
    (hatom : 0 < condMechanismLaw M X P x {θ₀}) : ∃ μ : ℕ → Measure ΘSpace,
      (∀ k, IsProbabilityMeasure (μ k)) ∧ (∀ k, IsNonDegenerateMeasure (μ k)) ∧
      (∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (μ k) t =
        ∫ θ', M.individualSurvival θ' t ∂condMechanismLaw M X P x) ∧
      Function.Injective μ ∧ Function.Injective (fun k ↦ (μ k).map M.individualSurvival) := by
  have _ := isProbabilityMeasure_condMechanismLaw M X P hx
  obtain ⟨μ, hp, hnd, hobs, hinj, hmap⟩ :=
    structural_nonidentifiability_individual hrich (condMechanismLaw M X P x) hatom
  exact ⟨μ, hp, hnd, fun k t ht ↦ by rw [hobs k ht, observationOperator_def], hinj, hmap⟩

/-! ### 3. Point-mass boundary identifiability -/

/-- Point-mass identifiability of individual survival curves from `observationOperator`. -/
theorem pointMass_survival_identifiable (M : IndividualHazardMechanism Ω ΘSpace) {θ₁ θ₂ : ΘSpace}
    (hobs : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (Measure.dirac θ₁) t =
      observationOperator M (Measure.dirac θ₂) t) :
    M.individualSurvival θ₁ = M.individualSurvival θ₂ := by
  ext t; by_cases ht : 0 ≤ t; · simpa using hobs ht
  · simp [M.individualSurvival_of_neg _ (not_le.mp ht)]

/-- Point-mass identifiability of continuous hazard trajectories on `[0, ∞)`. -/
theorem pointMass_hazard_identifiable (M : IndividualHazardMechanism Ω ΘSpace) {θ₁ θ₂ : ΘSpace}
    (hcont₁ : ContinuousOn (M.hazard θ₁) (Set.Ici 0))
    (hcont₂ : ContinuousOn (M.hazard θ₂) (Set.Ici 0))
    (hobs : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M (Measure.dirac θ₁) t =
      observationOperator M (Measure.dirac θ₂) t) :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → M.hazard θ₁ t = M.hazard θ₂ t := by
  have hS := pointMass_survival_identifiable M hobs; intro t ht
  have hd₁ := M.hasDerivWithinAt_individualSurvival_Ici θ₁ ht
    ((hcont₁ t ht).mono (Set.Ici_subset_Ici.mpr ht))
  have hd₂ := M.hasDerivWithinAt_individualSurvival_Ici θ₂ ht
    ((hcont₂ t ht).mono (Set.Ici_subset_Ici.mpr ht))
  rw [hS] at hd₁; have h1 := congrArg (· 1) ((uniqueDiffWithinAt_Ici t).eq hd₁ hd₂)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  linarith [mul_right_cancel₀ (M.individualSurvival_pos θ₂ t).ne' h1]
end GeneralTheory

/-! ### 4. Concrete smooth intended-domain witness and zero-atom uniqueness counterexample -/

section ConcreteWitnessAndCounterexample
private abbrev SmoothRichnessParam : Type := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
private abbrev ZeroAtomSpace : Type := Bool ⊕ SmoothRichnessParam
private noncomputable def smoothSurvivalCurve (θ : SmoothRichnessParam) (t : ℝ) : ℝ :=
  (1 - θ.1) * Real.exp (-2 * t) + θ.1 * Real.exp (-3 * t)
private noncomputable def smoothHazardNumer (θ : SmoothRichnessParam) (t : ℝ) : ℝ :=
  (2 - 2 * θ.1) * Real.exp (-2 * t) + 3 * θ.1 * Real.exp (-3 * t)
private theorem smoothSurvivalCurve_lower_bound (θ : SmoothRichnessParam) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.exp (-2 * t) + (1 / 2 : ℝ) * Real.exp (-3 * t) ≤
      smoothSurvivalCurve θ t := by
  have hexp_le : Real.exp (-3 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hring : smoothSurvivalCurve θ t - ((1 / 2 : ℝ) * Real.exp (-2 * t) +
      (1 / 2 : ℝ) * Real.exp (-3 * t)) = (1 / 2 - θ.1) * (Real.exp (-2 * t) - Real.exp (-3 * t)) :=
    by dsimp [smoothSurvivalCurve]; ring
  linarith [mul_nonneg (by linarith [θ.2.2] : 0 ≤ 1 / 2 - θ.1) (sub_nonneg.mpr hexp_le)]
private theorem smoothSurvivalCurve_pos (θ : SmoothRichnessParam) {t : ℝ} (ht : 0 ≤ t) :
    0 < smoothSurvivalCurve θ t := by
  exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-2 * t) + (1 / 2 : ℝ) * Real.exp (-3 * t))
    |>.trans_le (smoothSurvivalCurve_lower_bound θ ht)
private theorem smoothHazardNumer_nonneg (θ : SmoothRichnessParam) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smoothHazardNumer θ t := by
  have hexp2 := Real.exp_pos (-2 * t); have hexp3 := Real.exp_pos (-3 * t)
  have hexp_le : Real.exp (-3 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
  rcases θ with ⟨x, hx_lo, hx_hi⟩; dsimp [smoothHazardNumer]; by_cases hx : 0 ≤ x <;> nlinarith

/-- Smooth individual hazard mechanism on `Set.Ioo (-1 / 2 : ℝ) (1 / 2)`. -/
noncomputable def smoothLocalRichnessMechanism :
    IndividualHazardMechanism (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) where
  mech := id
  hazard θ t := if 0 ≤ t then smoothHazardNumer θ t / smoothSurvivalCurve θ t else 0
  measurable_mech := measurable_id
  measurable_hazard := Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    ((by unfold smoothHazardNumer; fun_prop : Measurable _).div
      (by unfold smoothSurvivalCurve; fun_prop)) measurable_const
  hazard_nonneg θ t ht := by
    rw [ite_eq_left ht]; exact div_nonneg (smoothHazardNumer_nonneg θ ht)
      (smoothSurvivalCurve_pos θ ht).le
  hazard_intervalIntegrable θ t ht := by
    have hcont : ContinuousOn (fun u ↦ smoothHazardNumer θ u / smoothSurvivalCurve θ u)
        (uIcc 0 t) := by
      rw [uIcc_of_le ht]; exact (by unfold smoothHazardNumer; fun_prop : ContinuousOn _ _).div
        (by unfold smoothSurvivalCurve; fun_prop) fun u hu ↦ (smoothSurvivalCurve_pos θ hu.1).ne'
    exact hcont.intervalIntegrable.congr fun u hu ↦ (ite_eq_left (uIoc_of_le ht ▸ hu).1.le).symm

/-- Survival curves of `smoothLocalRichnessMechanism` equal `(1 - θ) e^{-2 t} + θ e^{-3 t}`. -/
theorem smoothLocalRichnessMechanism_individualSurvival (θ : Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    {t : ℝ} (ht : 0 ≤ t) : smoothLocalRichnessMechanism.individualSurvival θ t =
      (1 - θ.1) * Real.exp (-2 * t) + θ.1 * Real.exp (-3 * t) := by
  have hderiv : ∀ u ∈ uIcc 0 t, HasDerivAt (fun s ↦ -Real.log (smoothSurvivalCurve θ s))
      (smoothLocalRichnessMechanism.hazard θ u) u := fun u hu ↦ by
    rw [uIcc_of_le ht] at hu; have hD : HasDerivAt (smoothSurvivalCurve θ)
        (-smoothHazardNumer θ u) u := ((((hasDerivAt_id' u).const_mul (-2)).exp.const_mul (1 - θ.1))
          |>.add (((hasDerivAt_id' u).const_mul (-3)).exp.const_mul θ.1)).congr_deriv
            (by dsimp [smoothHazardNumer]; ring)
    refine ((hD.log (smoothSurvivalCurve_pos θ hu.1).ne').neg).congr_deriv ?_
    change -(-smoothHazardNumer θ u / smoothSurvivalCurve θ u) =
      if 0 ≤ u then smoothHazardNumer θ u / smoothSurvivalCurve θ u else 0
    rw [ite_eq_left hu.1]; ring
  rw [smoothLocalRichnessMechanism.individualSurvival_of_nonneg θ ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (smoothLocalRichnessMechanism.hazard_intervalIntegrable θ ht),
    show smoothSurvivalCurve θ 0 = 1 by simp [smoothSurvivalCurve], Real.log_one,
    neg_zero, sub_zero, neg_neg, Real.exp_log (smoothSurvivalCurve_pos θ ht)]; rfl

/-- `smoothLocalRichnessMechanism` satisfies `IsLocalRichnessFamily` around `θ₀ = 0`. -/
theorem isLocalRichnessFamily_smoothLocalRichnessMechanism :
    IsLocalRichnessFamily smoothLocalRichnessMechanism ⟨0, by norm_num⟩ (fun t ↦ Real.exp (-t) - 1)
      (1 / 2) (fun ε ↦ ⟨if ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then ε else 0, by
        split_ifs with h; exacts [h, ⟨by norm_num, by norm_num⟩]⟩) := by
  refine ⟨by norm_num, by fun_prop, ⟨1, fun t ht ↦ abs_le.mpr ⟨by linarith [Real.exp_pos (-t)],
      by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]⟩⟩,
    ⟨1, by norm_num, by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]⟩,
    Measurable.subtype_mk (measurable_id.ite measurableSet_Ioo measurable_const),
    fun ε hε t ht ↦ ?_⟩; have hε' : ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hε.1], hε.2⟩
  rw [smoothLocalRichnessMechanism_individualSurvival _ ht,
    smoothLocalRichnessMechanism_individualSurvival _ ht]; dsimp only
  rw [ite_eq_left hε', show Real.exp (-3 * t) = Real.exp (-2 * t) * Real.exp (-t) by
    rw [← Real.exp_add]; ring_nf]; ring

/-- `smoothLocalRichnessMechanism` satisfies `ConditionalLocalRichness`. -/
theorem conditionalLocalRichness_smoothLocalRichnessMechanism :
    ConditionalLocalRichness smoothLocalRichnessMechanism := by
  exact ⟨_, _, _, _, isLocalRichnessFamily_smoothLocalRichnessMechanism⟩
private local instance instMeasurableSingletonClassZeroAtomSpace :
    MeasurableSingletonClass ZeroAtomSpace := ⟨fun z ↦ by
  rcases z with a | b
  · rw [show ({Sum.inl a} : Set ZeroAtomSpace) =
        Sum.elim (· == a) (fun _ ↦ false) ⁻¹' {true} by ext (_ | _) <;> simp]
    exact ((measurable_of_countable _).sumElim measurable_const) (measurableSet_singleton true)
  · rw [show ({Sum.inr b} : Set ZeroAtomSpace) = Sum.elim (fun _ ↦ (1 : ℝ)) Subtype.val ⁻¹' {b.1} by
      ext (_ | y); · simp [ne_of_gt (b.2.2.trans (by norm_num : (1 / 2 : ℝ) < 1))]
      · simp [Subtype.ext_iff]]
    exact (measurable_const.sumElim measurable_subtype_coe) (measurableSet_singleton b.1)⟩
private noncomputable def twoPointUniform {α₀ : Type*} [MeasurableSpace α₀] (a b : α₀) :
    Measure α₀ := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
private theorem twoPointUniform_props {α₀ : Type*} [MeasurableSpace α₀]
    [MeasurableSingletonClass α₀] {a b : α₀} (hab : a ≠ b) :
    IsProbabilityMeasure (twoPointUniform a b) ∧
      IsNonDegenerateMeasure (twoPointUniform a b) ∧ 0 < twoPointUniform a b {a} := by
  have hpos : ∀ {x y : α₀}, 0 < twoPointUniform x y {x} := fun {x y} ↦ by
    rw [twoPointUniform, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem rfl,
      mul_one]; exact (by simp : (0 : ℝ≥0∞) < 1 / 2).trans_le le_self_add
  have hsymm : twoPointUniform a b = twoPointUniform b a := add_comm _ _
  refine ⟨⟨by rw [twoPointUniform, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one]; exact ENNReal.add_halves 1⟩, fun z hz ↦ ?_, hpos⟩
  by_cases h : z = a
  · have hb : 0 < twoPointUniform a b {b} := hsymm ▸ hpos
    rw [hz, h, Measure.dirac_apply, indicator_of_notMem (by simpa using hab)] at hb
    exact lt_irrefl 0 hb
  · have ha : 0 < twoPointUniform a b {a} := hpos
    rw [hz, Measure.dirac_apply, indicator_of_notMem (by simpa using h)] at ha; exact lt_irrefl 0 ha

/-- Non-degenerate baseline law `(1 / 2) • δ_0 + (1 / 2) • δ_{1 / 4}` on `(-1 / 2, 1 / 2)`. -/
noncomputable def smoothLocalRichnessBaselineLaw : Measure (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨0, by norm_num⟩ +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨1 / 4, by norm_num⟩

/-- Joint satisfiability of all hypotheses on `smoothLocalRichnessMechanism`. -/
theorem smoothLocalRichnessBaselineLaw_satisfies_hypotheses :
    IsProbabilityMeasure smoothLocalRichnessBaselineLaw ∧
      IsNonDegenerateMeasure smoothLocalRichnessBaselineLaw ∧
      0 < smoothLocalRichnessBaselineLaw {⟨0, by norm_num⟩} ∧ ∀ θ : Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        ContinuousOn (smoothLocalRichnessMechanism.hazard θ) (Set.Ioi 0) := by
  obtain ⟨hprob, hnondeg, hatom⟩ := twoPointUniform_props
    (a := (⟨0, by norm_num⟩ : SmoothRichnessParam)) (b := ⟨1 / 4, by norm_num⟩)
    (fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv)
  exact ⟨hprob, hnondeg, hatom, fun θ ↦ ((by unfold smoothHazardNumer; fun_prop : ContinuousOn _ _)
    |>.div (by unfold smoothSurvivalCurve; fun_prop) fun t ht ↦
      (smoothSurvivalCurve_pos θ (mem_Ioi.mp ht).le).ne').congr fun t ht ↦
        ite_eq_left (mem_Ioi.mp ht).le⟩
private noncomputable def zeroAtomMech :
    IndividualHazardMechanism ZeroAtomSpace ZeroAtomSpace where
  mech := id
  hazard := Sum.elim (fun b _ ↦ if b then 5 else 4) smoothLocalRichnessMechanism.hazard
  measurable_mech := measurable_id
  measurable_hazard := by
    let g0 : ZeroAtomSpace → SmoothRichnessParam := Sum.elim (fun _ ↦ ⟨0, by norm_num⟩) id
    have h1 : ∀ b, MeasurableSet {p : ZeroAtomSpace × ℝ | p.1 = Sum.inl b} :=
      fun _ ↦ measurable_fst (measurableSet_singleton _)
    rw [show Function.uncurry (Sum.elim (fun b _ ↦ if b then (5 : ℝ) else 4)
        smoothLocalRichnessMechanism.hazard) = fun p : ZeroAtomSpace × ℝ ↦
        if p.1 = Sum.inl false then 4 else if p.1 = Sum.inl true then 5
        else smoothLocalRichnessMechanism.hazard (g0 p.1) p.2 by ext ⟨(_ | _) | _, _⟩ <;> simp [g0]]
    exact Measurable.ite (h1 false) measurable_const (Measurable.ite (h1 true) measurable_const
      (smoothLocalRichnessMechanism.measurable_hazard.comp
        (((measurable_const.sumElim measurable_id).comp measurable_fst).prodMk measurable_snd)))
  hazard_nonneg z _ ht := by
    rcases z with (_ | _) | θ
    exacts [by norm_num, by norm_num, smoothLocalRichnessMechanism.hazard_nonneg θ ht]
  hazard_intervalIntegrable z _ ht := by
    rcases z with _ | θ
    exacts [intervalIntegrable_const, smoothLocalRichnessMechanism.hazard_intervalIntegrable θ ht]
private theorem zeroAtomMech_surv_inl (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    zeroAtomMech.individualSurvival (Sum.inl b) t = Real.exp (-(if b then 5 else 4) * t) := by
  cases b <;> rw [zeroAtomMech.individualSurvival_of_nonneg _ ht]
  · change Real.exp (-∫ _ in (0 : ℝ)..t, (4 : ℝ)) = _; simp [mul_comm]
  · change Real.exp (-∫ _ in (0 : ℝ)..t, (5 : ℝ)) = _; simp [mul_comm]
private theorem zeroAtomMech_surv_inr (θ : SmoothRichnessParam) {t : ℝ} (ht : 0 ≤ t) :
    zeroAtomMech.individualSurvival (Sum.inr θ) t =
      smoothLocalRichnessMechanism.individualSurvival θ t := by
  rw [zeroAtomMech.individualSurvival_of_nonneg _ ht,
    smoothLocalRichnessMechanism.individualSurvival_of_nonneg θ ht]; rfl

/-- Counterexample when `μ₀ {θ₀} = 0`: `μ₀` can be the unique probability preimage of
`observationOperator M μ₀` on `[0, ∞)` despite `IsLocalRichnessFamily M θ₀ g δ θ`. -/
theorem exists_localRichness_unique_preimage_of_zero_atom : ∃ (M : IndividualHazardMechanism
      (Bool ⊕ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (Bool ⊕ Set.Ioo (-1 / 2 : ℝ) (1 / 2)))
    (θ₀ : _) (g : ℝ → ℝ) (δ : ℝ) (θ : _) (μ₀ : _),
    IsLocalRichnessFamily M θ₀ g δ θ ∧ ConditionalLocalRichness M ∧
    IsProbabilityMeasure μ₀ ∧ IsNonDegenerateMeasure μ₀ ∧ μ₀ {θ₀} = 0 ∧ ∀ μ,
      IsProbabilityMeasure μ →
      (∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator M μ t = observationOperator M μ₀ t) → μ = μ₀ := by
  set θ₀ : ZeroAtomSpace := Sum.inr ⟨0, by norm_num⟩
  set μ₀ : Measure ZeroAtomSpace := twoPointUniform (Sum.inl false) (Sum.inl true)
  obtain ⟨θ_sub, hδ, hg_meas, hg_bdd, hg_nz, hθ_meas, hsurv⟩ : ∃ θ_sub, IsLocalRichnessFamily
      smoothLocalRichnessMechanism ⟨0, by norm_num⟩ (fun t ↦ Real.exp (-t) - 1) (1 / 2) θ_sub :=
    ⟨_, isLocalRichnessFamily_smoothLocalRichnessMechanism⟩
  have hfam : IsLocalRichnessFamily zeroAtomMech θ₀ (fun t ↦ Real.exp (-t) - 1) (1 / 2)
      (fun ε ↦ Sum.inr (θ_sub ε)) := ⟨hδ, hg_meas, hg_bdd, hg_nz, measurable_inr.comp hθ_meas,
    fun ε hε t ht ↦ by simpa only [θ₀, zeroAtomMech_surv_inr _ ht] using hsurv hε ht⟩
  obtain ⟨hprob₀, hnondeg₀, -⟩ := twoPointUniform_props
    (hab := (by decide : (Sum.inl false : ZeroAtomSpace) ≠ Sum.inl true))
  refine ⟨zeroAtomMech, θ₀, fun t ↦ Real.exp (-t) - 1, 1 / 2, fun ε ↦ Sum.inr (θ_sub ε), μ₀, hfam,
    ⟨_, _, _, _, hfam⟩, hprob₀, hnondeg₀, by simp [μ₀, twoPointUniform, θ₀], fun μ hprobμ hobs ↦ ?_⟩
  have hobs_two : ∀ (a b : ℝ≥0∞) (ha : a < ⊤) (hb : b < ⊤) {t : ℝ} (ht : 0 ≤ t),
      observationOperator zeroAtomMech
        (a • Measure.dirac (Sum.inl false) + b • Measure.dirac (Sum.inl true)) t =
        a.toReal * Real.exp (-4 * t) + b.toReal * Real.exp (-5 * t) := fun a b ha hb t ht ↦ by
    rw [observationOperator_add_smul_dirac zeroAtomMech ha hb, zeroAtomMech_surv_inl false ht,
      zeroAtomMech_surv_inl true ht]; norm_num
  have hhalf_lt : (1 / 2 : ℝ≥0∞) < ⊤ := by simp
  set r : ℝ := μ.real (range Sum.inr)
  have hr0 : r = 0 := by
    by_contra hne; have hr_pos : 0 < r := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    set t : ℝ := 1 / r; have ht : 0 ≤ t := div_nonneg zero_le_one hr_pos.le
    have hlow_pt : ∀ z ∈ range (Sum.inr : SmoothRichnessParam → ZeroAtomSpace),
        (1 / 2 + t) * Real.exp (-4 * t) ≤ zeroAtomMech.individualSurvival z t := by
      rintro _ ⟨θ, rfl⟩; rw [zeroAtomMech_surv_inr θ ht,
        smoothLocalRichnessMechanism_individualSurvival θ ht]
      have hlb := smoothSurvivalCurve_lower_bound θ ht; dsimp [smoothSurvivalCurve] at hlb
      have hexp : Real.exp (-2 * t) = Real.exp (2 * t) * Real.exp (-4 * t) := by
        rw [← Real.exp_add]; ring_nf
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t))
        (Real.exp_pos (-4 * t)).le; linarith [Real.exp_pos (-3 * t)]
    have hs : r * ((1 / 2 + t) * Real.exp (-4 * t)) ≤ observationOperator zeroAtomMech μ t := by
      rw [← smul_eq_mul, ← setIntegral_const, observationOperator_def]
      exact (setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
        (zeroAtomMech.integrable_individualSurvival μ t).integrableOn measurableSet_range_inr
        hlow_pt).trans (setIntegral_le_integral (zeroAtomMech.integrable_individualSurvival μ t)
          (Eventually.of_forall fun z ↦ (zeroAtomMech.individualSurvival_pos z t).le))
    have hup : observationOperator zeroAtomMech μ t ≤ Real.exp (-4 * t) := by
      rw [hobs ht]; dsimp only [μ₀, twoPointUniform]
      rw [hobs_two _ _ hhalf_lt hhalf_lt ht, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
      linarith [Real.exp_le_exp.mpr (by linarith : -5 * t ≤ -4 * t)]
    have hle1 : r * (1 / 2 + t) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith [hs.trans hup]) (Real.exp_pos (-4 * t))
    linarith [show r * (1 / 2 + t) = r / 2 + 1 by dsimp [t]; field_simp [hr_pos.ne']]
  have hz0 : μ (range Sum.inr) = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hr0
  have hμ_decomp : μ = μ {Sum.inl false} • Measure.dirac (Sum.inl false) +
      μ {Sum.inl true} • Measure.dirac (Sum.inl true) := by
    ext S hS; simp only [add_apply, smul_apply, smul_eq_mul]
    have hsing : ∀ b : Bool, μ (S ∩ {Sum.inl b}) = μ {Sum.inl b} * Measure.dirac (Sum.inl b) S :=
      fun b ↦ by by_cases hb : Sum.inl b ∈ S <;> simp [hb]
    have hd1 : Disjoint (S ∩ {Sum.inl false}) (S ∩ {Sum.inl true}) :=
      disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by cases h1.symm.trans h2
    have hd2 : Disjoint ((S ∩ {Sum.inl false}) ∪ (S ∩ {Sum.inl true})) (S ∩ range Sum.inr) := by
      refine disjoint_left.mpr ?_; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) ⟨_, θ, hθ⟩ <;> cases hθ
    conv_lhs => rw [show S = ((S ∩ {Sum.inl false}) ∪ (S ∩ {Sum.inl true})) ∪
      (S ∩ range Sum.inr) by ext ((_ | _) | _) <;> simp]
    rw [measure_union hd2 (hS.inter measurableSet_range_inr),
      measure_mono_null inter_subset_right hz0, add_zero,
      measure_union hd1 (hS.inter (measurableSet_singleton _)), hsing false, hsing true]
  have hlin : ∀ {t : ℝ}, 0 ≤ t → (μ {Sum.inl false}).toReal * Real.exp (-4 * t) +
      (μ {Sum.inl true}).toReal * Real.exp (-5 * t) = (1 / 2 : ℝ≥0∞).toReal * Real.exp (-4 * t) +
        (1 / 2 : ℝ≥0∞).toReal * Real.exp (-5 * t) := fun {t} ht ↦ by
    have h := hobs ht; conv_lhs at h => rw [hμ_decomp]
    dsimp only [μ₀, twoPointUniform] at h
    rwa [hobs_two _ _ (measure_lt_top μ _) (measure_lt_top μ _) ht,
      hobs_two _ _ hhalf_lt hhalf_lt ht] at h
  have hobs0 := hlin (le_refl 0); simp only [mul_zero, Real.exp_zero, mul_one] at hobs0
  have hzero : ((μ {Sum.inl false}).toReal - (1 / 2 : ℝ≥0∞).toReal) *
      (Real.exp (-4 * 1) - Real.exp (-5 * 1)) = 0 := by
    let a := (μ {Sum.inl false}).toReal; let b := (μ {Sum.inl true}).toReal
    let c := (1 / 2 : ℝ≥0∞).toReal; have hobs1 := hlin zero_le_one
    calc (a - c) * (Real.exp (-4 * 1) - Real.exp (-5 * 1)) = (a * Real.exp (-4 * 1) +
          b * Real.exp (-5 * 1)) - (c * Real.exp (-4 * 1) + c * Real.exp (-5 * 1)) -
          (a + b - (c + c)) * Real.exp (-5 * 1) := by ring
      _ = 0 := by rw [sub_eq_zero.mpr hobs1, sub_eq_zero.mpr hobs0, zero_mul, sub_zero]
  have hp_val : (μ {Sum.inl false}).toReal = (1 / 2 : ℝ≥0∞).toReal := by
    linarith [(mul_eq_zero.mp hzero).resolve_right
      (sub_ne_zero.mpr (Real.exp_strictMono (by norm_num : (-5 * 1 : ℝ) < -4 * 1)).ne')]
  have hto : ∀ {x : ℝ≥0∞}, x ≠ ⊤ → x.toReal = (1 / 2 : ℝ≥0∞).toReal → x = 1 / 2 := fun hx h ↦ by
    rw [← ENNReal.ofReal_toReal hx, h, ENNReal.ofReal_toReal hhalf_lt.ne]
  rw [hμ_decomp, hto (measure_ne_top μ _) hp_val, hto (measure_ne_top μ _) (by linarith)]; rfl
end ConcreteWitnessAndCounterexample
end Papers.arxiv_2603_24276
