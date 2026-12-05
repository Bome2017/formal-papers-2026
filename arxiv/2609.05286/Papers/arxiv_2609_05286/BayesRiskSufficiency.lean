module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rianne de Heide, "Statistical reduction
   before the target is known: two boundary results", arXiv:2609.05286,
   https://arxiv.org/abs/2609.05286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.Probability.Decision.Risk.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Decision.Risk.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Bayes-Risk Preservation and Sufficiency in Finite Statistical Experiments

This module formalizes Section 2 ("Bayes-risk preservation and sufficiency") of Rianne de Heide,
*"Statistical reduction before the target is known: two boundary results"* (`arXiv:2609.05286`), in
standard Lean axioms:

1. **Finite decision problems and Bayes-risk data processing**: `finiteBayesRisk`, the explicit
   triple-sum formula `avgRisk_eq_sum` / `avgRisk_coe_eq_sum` for randomized decision rules, and
   Bayes-risk monotonicity `finiteBayesRisk_le_map` under deterministic statistics `T : X → S`.
2. **Bayes-risk preservation and prior invariance**: `IsBayesRiskPreserving P T π`, universe
   transfer `IsBayesRiskPreserving.finiteBayesRisk_eq` to arbitrary action universes via
   `Fintype.equivFin`, and invariance `isBayesRiskPreserving_iff_of_fullSupport` across full-support
   priors via likelihood-ratio loss rescaling.
3. **Sufficiency and conditional characterizations**: `IsSufficientStatistic P T` and its
   equivalences with the mixture-conditional identity `isSufficientStatistic_iff_mixture_eq` and the
   cross-likelihood identity `isSufficientStatistic_iff_cross_mul_eq`.
4. **Equivalence of Bayes-risk preservation, Blackwell sufficiency, and sufficiency**: three-way
   equivalence `equiv_sufficiency_tfae` (with pairwise equivalences
   `isBayesRiskPreserving_iff_blackwellSufficient` and
   `isBayesRiskPreserving_iff_isSufficientStatistic`), together with the coordinate-sum
   characterization `comp_map_eq_iff_real` / `isBlackwellSufficient_map_iff_real`.
5. **Injectivity on the support under non-proportional likelihoods**:
   `injOn_support_of_isBayesRiskPreserving`, showing that when distinct support points have
   non-proportional likelihood vectors, every Bayes-risk preserving statistic is injective on the
   mixture support.
6. **Non-vacuity and counterexample witnesses**: explicit witnesses on `Bool × Bool` (sufficient
   coordinate projection `Prod.fst` preserving Bayes risk) and on `Bool` (full-support
   non-proportional likelihoods forcing injectivity and strict Bayes-risk increase under constant
   reduction).

## Main declarations

* `Papers.«arxiv-2609.05286».finiteBayesRisk`: Bayes risk of a finite decision problem with
  nonnegative real loss `L : Θ → A → ℝ≥0`.
* `Papers.«arxiv-2609.05286».avgRisk_eq_sum`, `Papers.«arxiv-2609.05286».avgRisk_coe_eq_sum`:
  explicit finite sum formulas for average risk.
* `Papers.«arxiv-2609.05286».finiteBayesRisk_le_map`: Bayes-risk data-processing inequality along
  a statistic `T : X → S`.
* `Papers.«arxiv-2609.05286».IsBayesRiskPreserving`: Bayes-risk preservation at a full-support
  prior `π`.
* `Papers.«arxiv-2609.05286».IsBayesRiskPreserving.finiteBayesRisk_eq`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_of_fullSupport`: universe-polymorphic
  transfer and invariance across full-support priors.
* `Papers.«arxiv-2609.05286».IsSufficientStatistic`,
  `Papers.«arxiv-2609.05286».isSufficientStatistic_iff_mixture_eq`,
  `Papers.«arxiv-2609.05286».isSufficientStatistic_iff_cross_mul_eq`: classical sufficiency and
  its mixture-conditional and cross-likelihood characterizations.
* `Papers.«arxiv-2609.05286».equiv_sufficiency_tfae`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_blackwellSufficient`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_isSufficientStatistic`: equivalence of
  Bayes-risk preservation, Blackwell sufficiency, and classical sufficiency.
* `Papers.«arxiv-2609.05286».injOn_support_of_isBayesRiskPreserving`: injectivity of Bayes-risk
  preserving statistics on the support when likelihood vectors are pairwise non-proportional.

## Source correspondence

* Section 2, Definition 1 in
  `statistical_reduction_boundary_results_v4.tex`:
  `Papers.«arxiv-2609.05286».finiteBayesRisk`,
  `Papers.«arxiv-2609.05286».IsBayesRiskPreserving`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_of_fullSupport`.
* Section 2, Theorem 1 (`\label{thm:universal}`) in
  `statistical_reduction_boundary_results_v4.tex`:
  `Papers.«arxiv-2609.05286».equiv_sufficiency_tfae`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_blackwellSufficient`,
  `Papers.«arxiv-2609.05286».isBayesRiskPreserving_iff_isSufficientStatistic`.
* Section 2, Corollary 2 (`\label{cor:no-compression}`) in
  `statistical_reduction_boundary_results_v4.tex`:
  `Papers.«arxiv-2609.05286».injOn_support_of_isBayesRiskPreserving`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_05286

/-! ### Finite decision problems, Bayes risk, and data processing -/

section FiniteDecision

variable {Θ X S A : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace S]
  [MeasurableSpace A]

/-- Bayes risk of a statistical experiment `P : Kernel Θ X` under prior `π : Measure Θ` and
nonnegative real loss `L : Θ → A → ℝ≥0`. -/
noncomputable def finiteBayesRisk (P : Kernel Θ X) (π : Measure Θ) (L : Θ → A → ℝ≥0) : ℝ≥0∞ :=
  ProbabilityTheory.bayesRisk (fun θ a ↦ (L θ a : ℝ≥0∞)) P π

/-- Definitional unfolding of `finiteBayesRisk`. -/
lemma finiteBayesRisk_def (P : Kernel Θ X) (π : Measure Θ) (L : Θ → A → ℝ≥0) :
    finiteBayesRisk P π L = ProbabilityTheory.bayesRisk (fun θ a ↦ (L θ a : ℝ≥0∞)) P π :=
  rfl

/-- Explicit triple-sum formula for `avgRisk` on finite discrete parameter, sample, and action
spaces. -/
theorem avgRisk_eq_sum [Fintype Θ] [DiscreteMeasurableSpace Θ]
    [Fintype X] [DiscreteMeasurableSpace X] [Fintype A] [DiscreteMeasurableSpace A]
    (ℓ : Θ → A → ℝ≥0∞) (P : Kernel Θ X) (δ : Kernel X A) (π : Measure Θ) :
    avgRisk ℓ P δ π =
      ∑ θ : Θ, ∑ x : X, ∑ a : A, π {θ} * P θ {x} * δ x {a} * ℓ θ a := by
  rw [avgRisk, lintegral_fintype]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [lintegral_fintype, mul_comm _ (π {θ}), Finset.mul_sum]
  have hinner : ∑ a : A, π {θ} * (ℓ θ a * ((δ ∘ₖ P) θ) {a}) =
      ∑ a : A, ∑ x : X, π {θ} * P θ {x} * δ x {a} * ℓ θ a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Kernel.comp_apply' δ P θ (measurableSet_singleton a), lintegral_fintype,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hinner, Finset.sum_comm]

/-- Explicit triple-sum formula for `avgRisk` with a nonnegative real loss `L : Θ → A → ℝ≥0`. -/
theorem avgRisk_coe_eq_sum [Fintype Θ] [DiscreteMeasurableSpace Θ]
    [Fintype X] [DiscreteMeasurableSpace X] [Fintype A] [DiscreteMeasurableSpace A]
    (P : Kernel Θ X) (δ : Kernel X A) (π : Measure Θ) (L : Θ → A → ℝ≥0) :
    avgRisk (fun θ a ↦ (L θ a : ℝ≥0∞)) P δ π =
      ∑ θ : Θ, ∑ x : X, ∑ a : A, π {θ} * P θ {x} * δ x {a} * (L θ a : ℝ≥0∞) :=
  avgRisk_eq_sum (fun θ a ↦ (L θ a : ℝ≥0∞)) P δ π

/-- **Bayes-risk data-processing inequality** for a deterministic statistic `T : X → S`:
reducing `X` to `T x` cannot decrease the Bayes risk. -/
theorem finiteBayesRisk_le_map [DiscreteMeasurableSpace X]
    (P : Kernel Θ X) (T : X → S) (π : Measure Θ) (L : Θ → A → ℝ≥0) :
    finiteBayesRisk P π L ≤ finiteBayesRisk (P.map T) π L :=
  bayesRisk_le_bayesRisk_map (fun θ a ↦ (L θ a : ℝ≥0∞)) P π Measurable.of_discrete

end FiniteDecision

/-! ### Bayes-risk preservation, universe transfer, and prior invariance -/

section BayesRiskPreserving

/-- A statistic `T : X → S` is **Bayes-risk preserving at `π`** if for every finite action space
`A` and nonnegative real loss `L : Θ → A → ℝ≥0`, the Bayes risk of `P` equals the Bayes risk of
the pushforward experiment `P.map T`. -/
def IsBayesRiskPreserving {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] (P : Kernel Θ X) (T : X → S) (π : Measure Θ) : Prop :=
  ∀ (A : Type) [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (L : Θ → A → ℝ≥0), finiteBayesRisk P π L = finiteBayesRisk (P.map T) π L

/-- Definitional unfolding of `IsBayesRiskPreserving`. -/
lemma isBayesRiskPreserving_def {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] (P : Kernel Θ X) (T : X → S) (π : Measure Θ) :
    IsBayesRiskPreserving P T π =
      (∀ (A : Type) [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
        (L : Θ → A → ℝ≥0), finiteBayesRisk P π L = finiteBayesRisk (P.map T) π L) :=
  rfl

/-- Characterization of `IsBayesRiskPreserving`. -/
@[simp, grind =]
lemma isBayesRiskPreserving_iff {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] {P : Kernel Θ X} {T : X → S} {π : Measure Θ} :
    IsBayesRiskPreserving P T π ↔
      ∀ (A : Type) [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
        (L : Θ → A → ℝ≥0), finiteBayesRisk P π L = finiteBayesRisk (P.map T) π L :=
  Iff.rfl

private lemma finiteBayesRisk_le_of_equiv {Θ X A B : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] [DiscreteMeasurableSpace B]
    (P : Kernel Θ X) (π : Measure Θ) (L : Θ → A → ℝ≥0) (e : A ≃ B) :
    finiteBayesRisk P π (fun θ b ↦ L θ (e.symm b)) ≤ finiteBayesRisk P π L := by
  simp only [finiteBayesRisk, bayesRisk, le_iInf_iff]
  intro δ hδ
  let κ : Kernel A B := Kernel.deterministic e Measurable.of_discrete
  refine iInf₂_le_of_le (κ ∘ₖ δ) inferInstance ?_
  refine lintegral_mono fun θ ↦ ?_
  rw [Kernel.comp_assoc, Kernel.deterministic_comp_eq_map Measurable.of_discrete,
    Kernel.map_apply _ Measurable.of_discrete θ,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp only [e.symm_apply_apply, le_rfl]

private lemma finiteBayesRisk_equiv_right {Θ X A B : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] [DiscreteMeasurableSpace B]
    (P : Kernel Θ X) (π : Measure Θ) (L : Θ → A → ℝ≥0) (e : A ≃ B) :
    finiteBayesRisk P π L = finiteBayesRisk P π (fun θ b ↦ L θ (e.symm b)) := by
  refine le_antisymm ?_ (finiteBayesRisk_le_of_equiv P π L e)
  have hL : (fun θ b ↦ L θ (e.symm (e.symm.symm b))) = L := by ext θ b; simp
  have hback := finiteBayesRisk_le_of_equiv P π (fun θ b ↦ L θ (e.symm b)) e.symm
  rwa [hL] at hback

/-- Universe-polymorphic transfer of `IsBayesRiskPreserving`: if `T` preserves Bayes risk at `π`
for finite action spaces in `Type`, then it preserves Bayes risk for finite action spaces in any
universe `Type v`. -/
theorem IsBayesRiskPreserving.finiteBayesRisk_eq {Θ X S : Type*} {A : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace S]
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {P : Kernel Θ X} {T : X → S} {π : Measure Θ}
    (h : IsBayesRiskPreserving P T π) (L : Θ → A → ℝ≥0) :
    finiteBayesRisk P π L = finiteBayesRisk (P.map T) π L := by
  have : Fintype A := Fintype.ofFinite A
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  rw [finiteBayesRisk_equiv_right P π L e, finiteBayesRisk_equiv_right (P.map T) π L e]
  exact h (Fin (Fintype.card A)) (fun θ i ↦ L θ (e.symm i))

private lemma finiteBayesRisk_eq_of_scaled {Θ X A : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : Kernel Θ X) (π ρ : Measure Θ) [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    (hπ : ∀ θ : Θ, π {θ} ≠ 0) (L : Θ → A → ℝ≥0) :
    finiteBayesRisk P ρ L =
      finiteBayesRisk P π (fun θ a ↦ (ρ {θ} / π {θ}).toNNReal * L θ a) := by
  have : Fintype Θ := Fintype.ofFinite Θ
  have : Fintype X := Fintype.ofFinite X
  have : Fintype A := Fintype.ofFinite A
  simp only [finiteBayesRisk, bayesRisk]
  refine iInf_congr fun δ ↦ iInf_congr fun _ ↦ ?_
  rw [avgRisk_coe_eq_sum, avgRisk_coe_eq_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun a _ ↦ ?_
  have hdiv : ((ρ {θ} / π {θ}).toNNReal : ℝ≥0∞) = ρ {θ} / π {θ} :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top ρ {θ}) (hπ θ))
  have hmul : (((ρ {θ} / π {θ}).toNNReal * L θ a : ℝ≥0) : ℝ≥0∞) =
      (ρ {θ} / π {θ}) * (L θ a : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, hdiv]
  rw [hmul]
  calc ρ {θ} * P θ {x} * δ x {a} * (L θ a : ℝ≥0∞)
      = (π {θ} * (ρ {θ} / π {θ})) * P θ {x} * δ x {a} * (L θ a : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel (hπ θ) (measure_ne_top π {θ})]
    _ = π {θ} * P θ {x} * δ x {a} * ((ρ {θ} / π {θ}) * (L θ a : ℝ≥0∞)) := by ring

/-- Under `IsBayesRiskPreserving P T π` with a full-support finite prior `π`, Bayes-risk equality
extends to every finite measure `ρ` on `Θ` and every finite action space `A` in any universe. -/
theorem IsBayesRiskPreserving.finiteBayesRisk_eq_of_isFiniteMeasure {Θ X S A : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {P : Kernel Θ X} {T : X → S} {π : Measure Θ} [IsFiniteMeasure π]
    (hπ : ∀ θ : Θ, π {θ} ≠ 0) (h : IsBayesRiskPreserving P T π)
    (ρ : Measure Θ) [IsFiniteMeasure ρ] (L : Θ → A → ℝ≥0) :
    finiteBayesRisk P ρ L = finiteBayesRisk (P.map T) ρ L := by
  rw [finiteBayesRisk_eq_of_scaled P π ρ hπ L, finiteBayesRisk_eq_of_scaled (P.map T) π ρ hπ L]
  exact h.finiteBayesRisk_eq (fun θ a ↦ (ρ {θ} / π {θ}).toNNReal * L θ a)

/-- **Prior invariance of Bayes-risk preservation**: if `π` and `ρ` are two full-support
probability priors on `Θ`, then `T` is Bayes-risk preserving at `π` if and only if `T` is
Bayes-risk preserving at `ρ`. -/
theorem isBayesRiskPreserving_iff_of_fullSupport {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (π ρ : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0)
    [IsProbabilityMeasure ρ] (hρ : ∀ θ : Θ, ρ {θ} ≠ 0) :
    IsBayesRiskPreserving P T π ↔ IsBayesRiskPreserving P T ρ :=
  ⟨fun h _ _ _ _ L ↦ h.finiteBayesRisk_eq_of_isFiniteMeasure hπ ρ L,
   fun h _ _ _ _ L ↦ h.finiteBayesRisk_eq_of_isFiniteMeasure hρ π L⟩

end BayesRiskPreserving

/-! ### Sufficiency and conditional / cross-likelihood characterizations -/

section Sufficiency

/-- A statistic `T : X → S` is **sufficient** for the experiment `P : Kernel Θ X` if for every
`s : S` charged by at least one `P θ`, there exists a probability measure `μ` on `X` supported
on `T ⁻¹' {s}` such that `P θ {x} = (P.map T) θ {s} * μ {x}` for all `θ` and `x` with `T x = s`. -/
def IsSufficientStatistic {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] (P : Kernel Θ X) (T : X → S) : Prop :=
  ∀ s : S, (∃ θ : Θ, (P.map T) θ {s} ≠ 0) →
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      (∀ x : X, T x ≠ s → μ {x} = 0) ∧
      (∀ θ : Θ, (P.map T) θ {s} ≠ 0 → ∀ x : X, T x = s →
        P θ {x} = (P.map T) θ {s} * μ {x})

/-- Definitional unfolding of `IsSufficientStatistic`. -/
lemma isSufficientStatistic_def {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] (P : Kernel Θ X) (T : X → S) :
    IsSufficientStatistic P T =
      (∀ s : S, (∃ θ : Θ, (P.map T) θ {s} ≠ 0) →
        ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          (∀ x : X, T x ≠ s → μ {x} = 0) ∧
          (∀ θ : Θ, (P.map T) θ {s} ≠ 0 → ∀ x : X, T x = s →
            P θ {x} = (P.map T) θ {s} * μ {x})) :=
  rfl

/-- Characterization of `IsSufficientStatistic`. -/
@[simp, grind =]
lemma isSufficientStatistic_iff {Θ X S : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace S] {P : Kernel Θ X} {T : X → S} :
    IsSufficientStatistic P T ↔
      ∀ s : S, (∃ θ : Θ, (P.map T) θ {s} ≠ 0) →
        ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          (∀ x : X, T x ≠ s → μ {x} = 0) ∧
          (∀ θ : Θ, (P.map T) θ {s} ≠ 0 → ∀ x : X, T x = s →
            P θ {x} = (P.map T) θ {s} * μ {x}) :=
  Iff.rfl

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma map_apply_singleton {Θ X S : Type*} [MeasurableSpace Θ]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [DecidableEq S]
    (P : Kernel Θ X) (T : X → S) (θ : Θ) (s : S) :
    ((P.map T) θ) {s} = ∑ x ∈ Finset.univ.filter (fun x : X ↦ T x = s), P θ {x} := by
  rw [Kernel.map_apply' P Measurable.of_discrete θ (measurableSet_singleton s)]
  have hset : (T ⁻¹' {s} : Set X) =
      ((Finset.univ.filter (fun x : X ↦ T x = s) : Finset X) : Set X) := by
    ext x; simp
  rw [hset, sum_measure_singleton]

private lemma singleton_le_map_singleton {Θ X S : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (θ : Θ) {x : X} {s : S} (hx : T x = s) :
    P θ {x} ≤ ((P.map T) θ) {s} := by
  rw [Kernel.map_apply' P Measurable.of_discrete θ (measurableSet_singleton s)]
  exact measure_mono (Set.singleton_subset_iff.mpr hx)

private lemma eq_zero_of_map_singleton_eq_zero {Θ X S : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (θ : Θ) (x : X)
    (h0 : ((P.map T) θ) {T x} = 0) : P θ {x} = 0 :=
  le_zero_iff.mp ((singleton_le_map_singleton P T θ rfl).trans_eq h0)

private lemma comp_apply_singleton {α β : Type*}
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (κ : Kernel α β) (μ : Measure α) (b : β) :
    (κ ∘ₘ μ) {b} = ∑ a : α, μ {a} * κ a {b} := by
  rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable, lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma comp_map_apply_singleton {Θ X S : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (π : Measure Θ) (s : S) :
    ((P.map T) ∘ₘ π) {s} = (P ∘ₘ π) (T ⁻¹' {s}) := by
  rw [← Measure.map_comp π P Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton s)]

private lemma cross_mul_eq_of_isSufficientStatistic {Θ X S : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Kernel Θ X} {T : X → S} (hS : IsSufficientStatistic P T)
    (θ₁ θ₂ : Θ) (x : X) :
    (P.map T) θ₁ {T x} * P θ₂ {x} = (P.map T) θ₂ {T x} * P θ₁ {x} := by
  by_cases h₁ : (P.map T) θ₁ {T x} = 0
  · rw [h₁, eq_zero_of_map_singleton_eq_zero P T θ₁ x h₁, zero_mul, mul_zero]
  by_cases h₂ : (P.map T) θ₂ {T x} = 0
  · rw [h₂, eq_zero_of_map_singleton_eq_zero P T θ₂ x h₂, mul_zero, zero_mul]
  obtain ⟨μ, _, _, hfac⟩ := hS (T x) ⟨θ₁, h₁⟩
  rw [hfac θ₁ h₁ x rfl, hfac θ₂ h₂ x rfl]
  ring

private lemma mixture_eq_of_cross_mul_eq {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (π : Measure Θ)
    (hcross : ∀ θ₁ θ₂ x, (P.map T) θ₁ {T x} * P θ₂ {x} = (P.map T) θ₂ {T x} * P θ₁ {x})
    (θ : Θ) (x : X) :
    P θ {x} * ((P.map T) ∘ₘ π) {T x} = (P.map T) θ {T x} * (P ∘ₘ π) {x} := by
  have : Fintype Θ := Fintype.ofFinite Θ
  rw [comp_apply_singleton, comp_apply_singleton, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  calc P θ {x} * (π {θ'} * (P.map T) θ' {T x})
      = π {θ'} * ((P.map T) θ' {T x} * P θ {x}) := by ring
    _ = π {θ'} * ((P.map T) θ {T x} * P θ' {x}) := by rw [hcross θ' θ x]
    _ = (P.map T) θ {T x} * (π {θ'} * P θ' {x}) := by ring

private lemma isSufficientStatistic_of_mixture_eq {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsFiniteKernel P] (T : X → S) (π : Measure Θ) [IsFiniteMeasure π]
    (hπ : ∀ θ : Θ, π {θ} ≠ 0)
    (hmix : ∀ θ x, P θ {x} * ((P.map T) ∘ₘ π) {T x} = (P.map T) θ {T x} * (P ∘ₘ π) {x}) :
    IsSufficientStatistic P T := by
  have : Fintype Θ := Fintype.ofFinite Θ
  have : IsFiniteKernel (P.map T) := ⟨⟨P.bound, P.bound_lt_top, fun θ ↦ by
    rw [Kernel.map_apply' P Measurable.of_discrete θ MeasurableSet.univ, Set.preimage_univ]
    exact Kernel.measure_le_bound P θ Set.univ⟩⟩
  rintro s ⟨θ₀, hθ₀⟩
  have hQbar_ne0 : ((P.map T) ∘ₘ π) {s} ≠ 0 := by
    rw [comp_map_apply_singleton,
      Measure.bind_apply (Measurable.of_discrete (measurableSet_singleton s)) P.aemeasurable,
      lintegral_fintype]
    intro h0
    have hterm := (Finset.sum_eq_zero_iff.mp h0) θ₀ (Finset.mem_univ θ₀)
    rw [mul_eq_zero, ← Kernel.map_apply' P Measurable.of_discrete θ₀ (measurableSet_singleton s)]
      at hterm
    exact hterm.elim hθ₀ (hπ θ₀)
  have hQbar_ne_top : ((P.map T) ∘ₘ π) {s} ≠ ∞ :=
    measure_ne_top ((P.map T) ∘ₘ π) {s}
  refine ⟨(((P.map T) ∘ₘ π) {s})⁻¹ • (P ∘ₘ π).restrict (T ⁻¹' {s}), ⟨?_⟩, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ← comp_map_apply_singleton]
    exact ENNReal.inv_mul_cancel hQbar_ne0 hQbar_ne_top
  · intro x hx
    have hinter : ({x} : Set X) ∩ T ⁻¹' {s} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hx
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x), hinter,
      measure_empty, mul_zero]
  · intro θ _ x hx
    have hinter : ({x} : Set X) ∩ T ⁻¹' {s} = {x} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage, and_iff_left_iff_imp]
      rintro rfl
      exact hx
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x), hinter]
    have hmx := hmix θ x
    rw [hx] at hmx
    calc P θ {x}
        = (P θ {x} * ((P.map T) ∘ₘ π) {s}) * (((P.map T) ∘ₘ π) {s})⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hQbar_ne0 hQbar_ne_top, mul_one]
      _ = ((P.map T) θ {s} * (P ∘ₘ π) {x}) * (((P.map T) ∘ₘ π) {s})⁻¹ := by rw [hmx]
      _ = (P.map T) θ {s} * ((((P.map T) ∘ₘ π) {s})⁻¹ * (P ∘ₘ π) {x}) := by ring

/-- **Mixture-conditional characterization of sufficiency**: at any full-support finite prior `π`,
`T` is sufficient for `P` if and only if
`P θ {x} * ((P.map T) ∘ₘ π) {T x} = (P.map T) θ {T x} * (P ∘ₘ π) {x}` for all `θ` and `x`. -/
theorem isSufficientStatistic_iff_mixture_eq {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsFiniteKernel P] (T : X → S) (π : Measure Θ) [IsFiniteMeasure π]
    (hπ : ∀ θ : Θ, π {θ} ≠ 0) :
    IsSufficientStatistic P T ↔
      ∀ θ x, P θ {x} * ((P.map T) ∘ₘ π) {T x} = (P.map T) θ {T x} * (P ∘ₘ π) {x} :=
  ⟨fun hS ↦ mixture_eq_of_cross_mul_eq P T π (cross_mul_eq_of_isSufficientStatistic hS),
   fun hmix ↦ isSufficientStatistic_of_mixture_eq P T π hπ hmix⟩

/-- **Cross-likelihood characterization of sufficiency**: `T` is sufficient for `P` if and only if
`(P.map T) θ₁ {T x} * P θ₂ {x} = (P.map T) θ₂ {T x} * P θ₁ {x}` for all `θ₁, θ₂ : Θ` and `x : X`. -/
theorem isSufficientStatistic_iff_cross_mul_eq {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsFiniteKernel P] (T : X → S) :
    IsSufficientStatistic P T ↔
      ∀ θ₁ θ₂ x, (P.map T) θ₁ {T x} * P θ₂ {x} = (P.map T) θ₂ {T x} * P θ₁ {x} := by
  refine ⟨cross_mul_eq_of_isSufficientStatistic, fun hcross ↦ ?_⟩
  rcases isEmpty_or_nonempty Θ with hΘ | _
  · rintro s ⟨θ, _⟩
    exact hΘ.elim θ
  · have : Fintype Θ := Fintype.ofFinite Θ
    let π : Measure Θ := (Fintype.card Θ : ℝ≥0∞)⁻¹ • ∑ θ : Θ, Measure.dirac θ
    have hπ : ∀ θ : Θ, π {θ} ≠ 0 := by
      intro θ
      classical
      have hsum : (∑ θ' : Θ, Measure.dirac θ') ({θ} : Set Θ) = 1 := by
        simp [Measure.dirac_apply' _ (measurableSet_singleton θ)]
      rw [smul_apply, smul_eq_mul, hsum, mul_one]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card Θ))
    have : IsFiniteMeasure π := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (by simp)
    exact isSufficientStatistic_of_mixture_eq P T π hπ (mixture_eq_of_cross_mul_eq P T π hcross)

end Sufficiency

/-! ### Equivalence of Bayes-risk preservation, Blackwell sufficiency, and sufficiency -/

section EquivalenceTheorem

/-- Coordinate-sum characterization of `P = K ∘ₖ (P.map T)` in terms of singleton real
probabilities. -/
theorem comp_map_eq_iff_real {Θ X S : Type*}
    [MeasurableSpace Θ] [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsFiniteKernel P] (T : X → S) (K : Kernel S X) [IsFiniteKernel K] :
    P = K ∘ₖ (P.map T) ↔
      ∀ θ x, (P θ).real {x} = ∑ s : S, ((P.map T) θ).real {s} * (K s).real {x} := by
  have : Fintype X := Fintype.ofFinite X
  have hcoord : ∀ θ x, ((K ∘ₖ (P.map T)) θ).real {x} =
      ∑ s : S, ((P.map T) θ).real {s} * (K s).real {x} := by
    intro θ x
    rw [Measure.real_def, Kernel.comp_apply' K (P.map T) θ (measurableSet_singleton x),
      lintegral_fintype, ENNReal.toReal_sum
        (fun s _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, ← Measure.real_def, ← Measure.real_def]
  rw [Kernel.ext_iff]
  simp_rw [Measure.ext_iff_singleton]
  refine ⟨fun h θ x ↦ ?_, fun h θ x ↦ ?_⟩
  · rw [Measure.real_def, h θ x, ← Measure.real_def, hcoord θ x]
  · rw [← ofReal_measureReal (μ := P θ), ← ofReal_measureReal (μ := (K ∘ₖ (P.map T)) θ),
      h θ x, hcoord θ x]

/-- Coordinate-sum characterization of `ProbabilityTheory.IsBlackwellSufficient (P.map T) P` on
finite discrete spaces. -/
theorem isBlackwellSufficient_map_iff_real {Θ X S : Type*}
    [MeasurableSpace Θ] [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsFiniteKernel P] (T : X → S) :
    ProbabilityTheory.IsBlackwellSufficient (P.map T) P ↔
      ∃ K : Kernel S X, IsMarkovKernel K ∧
        ∀ θ x, (P θ).real {x} = ∑ s : S, ((P.map T) θ).real {s} * (K s).real {x} := by
  rw [ProbabilityTheory.isBlackwellSufficient_iff]
  refine exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
  exact comp_map_eq_iff_real P T K

private lemma ac_comp_of_fullSupport {Θ X : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace X] (P : Kernel Θ X) (π : Measure Θ) (hπ : ∀ θ : Θ, π {θ} ≠ 0) (θ : Θ) :
    P θ ≪ P ∘ₘ π := by
  have : Fintype Θ := Fintype.ofFinite Θ
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_
  rw [Measure.bind_apply hE P.aemeasurable, lintegral_fintype] at h0
  have hterm := (Finset.sum_eq_zero_iff.mp h0) θ (Finset.mem_univ θ)
  exact (mul_eq_zero.mp hterm).resolve_right (hπ θ)

private lemma toReal_klDiv_of_ac_finite {α : Type*}
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν) :
    (klDiv μ ν).toReal = ∑ a : α, μ.real {a} * Real.log (μ.real {a} / ν.real {a}) := by
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ν {a} = 0
  · have hμa : μ {a} = 0 := hac ha
    simp [Measure.real, hμa]
  · simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν a ha (measure_ne_top ν {a})]

private lemma blackwellSufficient_of_isBayesRiskPreserving {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0)
    (hBRP : IsBayesRiskPreserving P T π) :
    ProbabilityTheory.IsBlackwellSufficient (P.map T) P := by
  have : Fintype X := Fintype.ofFinite X
  have hΘ : Nonempty Θ := nonempty_of_isProbabilityMeasure π
  obtain ⟨θ₀⟩ := hΘ
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (P θ₀)
  have hMT : IsMarkovKernel (P.map T) := Kernel.IsMarkovKernel.map P Measurable.of_discrete
  rw [isBlackwellSufficient_iff_bayesRisk_le_finite (P.map T) P]
  intro ℓ hC ρ hρ
  rcases hC with ⟨C, hℓC⟩
  let L : Θ → X → ℝ≥0 := fun θ x ↦ (ℓ θ x).toNNReal
  have hL : (fun θ x ↦ (L θ x : ℝ≥0∞)) = ℓ := by
    ext θ x
    exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hℓC θ x))
  have heq := hBRP.finiteBayesRisk_eq_of_isFiniteMeasure hπ ρ L
  simp only [finiteBayesRisk, hL] at heq
  exact heq.ge

private lemma isSufficientStatistic_of_blackwellSufficient {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0)
    (hBS : ProbabilityTheory.IsBlackwellSufficient (P.map T) P) :
    IsSufficientStatistic P T := by
  classical
  have : Fintype Θ := Fintype.ofFinite Θ
  have : Fintype X := Fintype.ofFinite X
  have : Fintype S := Fintype.ofFinite S
  rw [ProbabilityTheory.isBlackwellSufficient_iff] at hBS
  rcases hBS with ⟨K, hK, hcomp⟩
  have hMT : IsMarkovKernel (P.map T) := Kernel.IsMarkovKernel.map P Measurable.of_discrete
  rw [isSufficientStatistic_iff_mixture_eq P T π hπ]
  intro θ
  have hacP : P θ ≪ P ∘ₘ π := ac_comp_of_fullSupport P π hπ θ
  have hacQ : (P.map T) θ ≪ (P.map T) ∘ₘ π := ac_comp_of_fullSupport (P.map T) π hπ θ
  have hle₁ : klDiv ((P.map T) θ) ((P.map T) ∘ₘ π) ≤ klDiv (P θ) (P ∘ₘ π) := by
    rw [Kernel.map_apply P Measurable.of_discrete θ, ← Measure.map_comp π P Measurable.of_discrete]
    exact klDiv_map_le (P θ) (P ∘ₘ π) Measurable.of_discrete
  have hle₂ : klDiv (P θ) (P ∘ₘ π) ≤ klDiv ((P.map T) θ) ((P.map T) ∘ₘ π) := by
    nth_rw 1 [hcomp]
    nth_rw 2 [hcomp]
    rw [Kernel.comp_apply K (P.map T) θ, ← Measure.comp_assoc]
    exact klDiv_comp_right_le ((P.map T) θ) ((P.map T) ∘ₘ π) K
  have hkl_real :
      ∑ x : X, (P θ).real {x} * Real.log ((P θ).real {x} / (P ∘ₘ π).real {x}) =
        ∑ s : S, ((P.map T) θ).real {s} *
          Real.log (((P.map T) θ).real {s} / ((P.map T) ∘ₘ π).real {s}) := by
    rw [← toReal_klDiv_of_ac_finite hacP, ← toReal_klDiv_of_ac_finite hacQ,
      le_antisymm hle₂ hle₁]
  let F : S → Finset X := fun s ↦ Finset.univ.filter (fun x : X ↦ T x = s ∧ (P ∘ₘ π) {x} ≠ 0)
  let a : X → ℝ := fun x ↦ (P θ).real {x}
  let b : X → ℝ := fun x ↦ (P ∘ₘ π).real {x}
  have ha_zero : ∀ x : X, (P ∘ₘ π) {x} = 0 → a x = 0 := fun x hx ↦ by
    simp [a, Measure.real, hacP hx]
  have ha_sum : ∀ s : S, ∑ x ∈ F s, a x = ((P.map T) θ).real {s} := by
    intro s
    rw [Finset.sum_filter, Measure.real_def, map_apply_singleton, Finset.sum_filter,
      ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [measure_ne_top])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h0 : (P ∘ₘ π) {x} = 0
    · simp [h0, hacP h0]
    · by_cases hx : T x = s <;> simp [hx, h0, a, Measure.real]
  have hb_sum : ∀ s : S, ∑ x ∈ F s, b x = ((P.map T) ∘ₘ π).real {s} := by
    intro s
    rw [Finset.sum_filter, Measure.real_def, comp_map_apply_singleton]
    have hset : (T ⁻¹' {s} : Set X) =
        ((Finset.univ.filter (fun x : X ↦ T x = s) : Finset X) : Set X) := by
      ext x; simp
    rw [hset, ← Measure.real_def, ← sum_measureReal_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : T x = s <;> by_cases h0 : (P ∘ₘ π) {x} = 0 <;>
      simp [hx, h0, b, Measure.real]
  have hpart : ∑ x : X, a x * Real.log (a x / b x) =
      ∑ s : S, ∑ x ∈ F s, a x * Real.log (a x / b x) := by
    have hfilt : ∑ x : X, a x * Real.log (a x / b x) =
        ∑ x ∈ Finset.univ.filter (fun x : X ↦ (P ∘ₘ π) {x} ≠ 0),
          a x * Real.log (a x / b x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h0 : (P ∘ₘ π) {x} = 0
      · simp [h0, ha_zero x h0]
      · simp [h0]
    have hunion : Finset.univ.biUnion F =
        Finset.univ.filter (fun x : X ↦ (P ∘ₘ π) {x} ≠ 0) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, F, true_and]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨T x, rfl, hx⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset S)) F := by
      intro s₁ _ s₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, F] at hx₁ hx₂
      exact hne (hx₁.2.1.symm.trans hx₂.2.1)
    rw [hfilt, ← hunion, Finset.sum_biUnion hdisj]
  have hfiber_le : ∀ s ∈ (Finset.univ : Finset S),
      ((P.map T) θ).real {s} *
          Real.log (((P.map T) θ).real {s} / ((P.map T) ∘ₘ π).real {s}) ≤
        ∑ x ∈ F s, a x * Real.log (a x / b x) := by
    intro s _
    rcases (F s).eq_empty_or_nonempty with hEmp | hNE
    · have hQ0 : ((P.map T) θ).real {s} = 0 := by rw [← ha_sum s, hEmp, Finset.sum_empty]
      simp [hEmp, hQ0]
    · rw [← ha_sum s, ← hb_sum s]
      refine sum_mul_log_div_le hNE (fun x _ ↦ measureReal_nonneg) fun x hx ↦ ?_
      have hx0 : (P ∘ₘ π) {x} ≠ 0 := (Finset.mem_filter.mp hx).2.2
      exact ENNReal.toReal_pos hx0 (measure_ne_top (P ∘ₘ π) {x})
  have hfiber_eq : ∀ s ∈ (Finset.univ : Finset S),
      ((P.map T) θ).real {s} *
          Real.log (((P.map T) θ).real {s} / ((P.map T) ∘ₘ π).real {s}) =
        ∑ x ∈ F s, a x * Real.log (a x / b x) :=
    (Finset.sum_eq_sum_iff_of_le hfiber_le).mp (hkl_real.symm.trans hpart)
  intro x
  by_cases hx0 : (P ∘ₘ π) {x} = 0
  · rw [hx0, hacP hx0, zero_mul, mul_zero]
  · have hxF : x ∈ F (T x) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl, hx0⟩
    have hEq := hfiber_eq (T x) (Finset.mem_univ (T x))
    rw [← ha_sum (T x), ← hb_sum (T x)] at hEq
    have hprop := (sum_mul_log_div_eq_iff ⟨x, hxF⟩ (fun y _ ↦ measureReal_nonneg)
      (fun y hy ↦ ENNReal.toReal_pos (Finset.mem_filter.mp hy).2.2
        (measure_ne_top (P ∘ₘ π) {y}))).1 hEq x hxF
    change a x * (∑ y ∈ F (T x), b y) = b x * (∑ y ∈ F (T x), a y) at hprop
    rw [ha_sum (T x), hb_sum (T x)] at hprop
    have hofReal := congr_arg ENNReal.ofReal hprop
    rwa [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal,
      mul_comm ((P ∘ₘ π) {x})] at hofReal

private lemma blackwellSufficient_of_isSufficientStatistic {Θ X S : Type*}
    [MeasurableSpace Θ] [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (hX : Nonempty X)
    (hS : IsSufficientStatistic P T) :
    ProbabilityTheory.IsBlackwellSufficient (P.map T) P := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨x₀⟩ := hX
  let K : Kernel S X :=
    { toFun := fun s ↦
        if h : ∃ θ : Θ, (P.map T) θ {s} ≠ 0 then (hS s h).choose else Measure.dirac x₀
      measurable' := Measurable.of_discrete }
  have hK : IsMarkovKernel K := by
    refine ⟨fun s ↦ ?_⟩
    dsimp [K]
    split_ifs with h
    · exact (hS s h).choose_spec.1
    · exact inferInstance
  rw [ProbabilityTheory.isBlackwellSufficient_iff]
  refine ⟨K, hK, ?_⟩
  ext θ : 1
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Kernel.comp_apply' K (P.map T) θ (measurableSet_singleton x), lintegral_fintype]
  have hsum : ∑ s : S, K s {x} * (P.map T) θ {s} = K (T x) {x} * (P.map T) θ {T x} := by
    refine Finset.sum_eq_single (T x) (fun s _ hs ↦ ?_)
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
    by_cases hQ : (P.map T) θ {s} = 0
    · rw [hQ, mul_zero]
    · have hex : ∃ θ' : Θ, (P.map T) θ' {s} ≠ 0 := ⟨θ, hQ⟩
      have hKx : K s {x} = 0 := by
        dsimp [K]
        split_ifs with h'
        · exact (hS s h').choose_spec.2.1 x (Ne.symm hs)
        · exact False.elim (h' hex)
      rw [hKx, zero_mul]
  rw [hsum]
  by_cases hQ : (P.map T) θ {T x} = 0
  · rw [hQ, mul_zero, eq_zero_of_map_singleton_eq_zero P T θ x hQ]
  · have hex : ∃ θ' : Θ, (P.map T) θ' {T x} ≠ 0 := ⟨θ, hQ⟩
    have hfac : P θ {x} = (P.map T) θ {T x} * K (T x) {x} := by
      dsimp [K]
      split_ifs with h'
      · exact (hS (T x) h').choose_spec.2.2 θ hQ x rfl
      · exact False.elim (h' hex)
    rw [hfac, mul_comm]

private lemma isBayesRiskPreserving_of_blackwellSufficient {Θ X S : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace S]
    (P : Kernel Θ X) (T : X → S) (π : Measure Θ)
    (hBS : ProbabilityTheory.IsBlackwellSufficient (P.map T) P) :
    IsBayesRiskPreserving P T π := by
  intro A _ _ _ L
  rw [ProbabilityTheory.isBlackwellSufficient_iff] at hBS
  rcases hBS with ⟨K, hK, hcomp⟩
  refine le_antisymm (finiteBayesRisk_le_map P T π L) ?_
  nth_rw 2 [hcomp]
  exact bayesRisk_le_bayesRisk_comp (fun θ a ↦ (L θ a : ℝ≥0∞)) (P.map T) π K

/-- **Equivalence of Bayes-risk preservation and sufficiency**: for a finite experiment
`P : Kernel Θ X`, a statistic `T : X → S`, and a full-support probability prior `π` on `Θ`, the
following three statements are equivalent:
1. `T` is Bayes-risk preserving at `π`;
2. `P.map T` is Blackwell sufficient for `P`;
3. `T` is sufficient for `P`. -/
theorem equiv_sufficiency_tfae {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0) :
    List.TFAE
      [IsBayesRiskPreserving P T π,
       ProbabilityTheory.IsBlackwellSufficient (P.map T) P,
       IsSufficientStatistic P T] := by
  have hΘ : Nonempty Θ := nonempty_of_isProbabilityMeasure π
  obtain ⟨θ₀⟩ := hΘ
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (P θ₀)
  tfae_have 1 → 2 := blackwellSufficient_of_isBayesRiskPreserving P T π hπ
  tfae_have 2 → 3 := isSufficientStatistic_of_blackwellSufficient P T π hπ
  tfae_have 3 → 1 := fun hS ↦
    isBayesRiskPreserving_of_blackwellSufficient P T π
      (blackwellSufficient_of_isSufficientStatistic P T hX hS)
  tfae_finish

/-- Equivalence between Bayes-risk preservation at a full-support prior `π` and Blackwell
sufficiency of `P.map T` for `P`. -/
theorem isBayesRiskPreserving_iff_blackwellSufficient {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0) :
    IsBayesRiskPreserving P T π ↔ ProbabilityTheory.IsBlackwellSufficient (P.map T) P :=
  (equiv_sufficiency_tfae P T π hπ).out 1 2

/-- Equivalence between Bayes-risk preservation at a full-support prior `π` and classical
sufficiency of `T` for `P`. -/
theorem isBayesRiskPreserving_iff_isSufficientStatistic {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0) :
    IsBayesRiskPreserving P T π ↔ IsSufficientStatistic P T :=
  (equiv_sufficiency_tfae P T π hπ).out 1 3

end EquivalenceTheorem

/-! ### Injectivity on the support under non-proportional likelihoods -/

section NoCompression

/-- **No nontrivial reduction under non-proportional likelihoods**: if `T : X → S` is Bayes-risk
preserving at a full-support prior `π`, and distinct observations in the mixture support
`{x : X | (P ∘ₘ π) {x} ≠ 0}` have non-proportional likelihood vectors `θ ↦ (P θ).real {x}`, then
`T` is injective on `{x : X | (P ∘ₘ π) {x} ≠ 0}`. -/
theorem injOn_support_of_isBayesRiskPreserving {Θ X S : Type*}
    [Finite Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (P : Kernel Θ X) [IsMarkovKernel P] (T : X → S) (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ : Θ, π {θ} ≠ 0)
    (hBRP : IsBayesRiskPreserving P T π)
    (hnonprop : ∀ x ∈ {x : X | (P ∘ₘ π) {x} ≠ 0},
      ∀ x' ∈ {x : X | (P ∘ₘ π) {x} ≠ 0}, x ≠ x' →
        ¬ ∃ c : ℝ, ∀ θ : Θ, (P θ).real {x} = c * (P θ).real {x'}) :
    Set.InjOn T {x : X | (P ∘ₘ π) {x} ≠ 0} := by
  have hS : IsSufficientStatistic P T :=
    (isBayesRiskPreserving_iff_isSufficientStatistic P T π hπ).1 hBRP
  have hmix := (isSufficientStatistic_iff_mixture_eq P T π hπ).1 hS
  intro x hx x' hx' hT
  by_contra hne
  apply hnonprop x hx x' hx' hne
  have hx0 : (P ∘ₘ π) {x} ≠ 0 := hx
  have hx'0 : (P ∘ₘ π) {x'} ≠ 0 := hx'
  have hQbar0 : ((P.map T) ∘ₘ π) {T x} ≠ 0 := by
    rw [comp_map_apply_singleton]
    intro h0
    exact hx0 (le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr rfl)).trans_eq h0))
  have hQbar_top : ((P.map T) ∘ₘ π) {T x} ≠ ∞ := measure_ne_top ((P.map T) ∘ₘ π) {T x}
  have hcross : ∀ θ : Θ, (P θ) {x} * (P ∘ₘ π) {x'} = (P θ) {x'} * (P ∘ₘ π) {x} := by
    intro θ
    have h1 := hmix θ x
    have h2 := hmix θ x'
    rw [← hT] at h2
    have hmul : ((P θ) {x} * (P ∘ₘ π) {x'}) * ((P.map T) ∘ₘ π) {T x} =
        ((P θ) {x'} * (P ∘ₘ π) {x}) * ((P.map T) ∘ₘ π) {T x} := by
      calc ((P θ) {x} * (P ∘ₘ π) {x'}) * ((P.map T) ∘ₘ π) {T x}
          = ((P θ) {x} * ((P.map T) ∘ₘ π) {T x}) * (P ∘ₘ π) {x'} := by ring
        _ = (((P.map T) θ) {T x} * (P ∘ₘ π) {x}) * (P ∘ₘ π) {x'} := by rw [h1]
        _ = (((P.map T) θ) {T x} * (P ∘ₘ π) {x'}) * (P ∘ₘ π) {x} := by ring
        _ = ((P θ) {x'} * ((P.map T) ∘ₘ π) {T x}) * (P ∘ₘ π) {x} := by rw [h2]
        _ = ((P θ) {x'} * (P ∘ₘ π) {x}) * ((P.map T) ∘ₘ π) {T x} := by ring
    exact (ENNReal.mul_left_inj hQbar0 hQbar_top).1 hmul
  refine ⟨(P ∘ₘ π).real {x} / (P ∘ₘ π).real {x'}, fun θ ↦ ?_⟩
  have hreal := congr_arg ENNReal.toReal (hcross θ)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    ← Measure.real_def, ← Measure.real_def] at hreal
  have hx'pos : (P ∘ₘ π).real {x'} ≠ 0 :=
    (ENNReal.toReal_pos hx'0 (measure_ne_top (P ∘ₘ π) {x'})).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hx'pos]
  exact hreal.trans (mul_comm _ _)

end NoCompression

/-! ### Non-vacuity and counterexample witnesses -/

section Witnesses

/-- Uniform probability measure on `Bool`, used for non-vacuity and counterexample witnesses. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `uniformBoolMeasure`. -/
lemma uniformBoolMeasure_def :
    uniformBoolMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true) :=
  rfl

/-- Singleton mass of `uniformBoolMeasure`. -/
@[simp, grind =]
lemma uniformBoolMeasure_apply (b : Bool) :
    uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

instance : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, smul_apply, add_apply, smul_eq_mul, measure_univ]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Witness Markov kernel `Bool ↝ Bool × Bool` whose first coordinate is a noisy binary symmetric
channel of crossover probability `1/4` and whose second coordinate is an independent fair coin. -/
noncomputable def productWitnessKernel : Kernel Bool (Bool × Bool) where
  toFun θ :=
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      (((if b₁ = θ then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) •
        Measure.dirac (b₁, b₂)
  measurable' := Measurable.of_discrete

/-- Singleton mass of `productWitnessKernel`. -/
@[simp, grind =]
lemma productWitnessKernel_apply (θ b₁ b₂ : Bool) :
    productWitnessKernel θ {(b₁, b₂)} =
      (((if b₁ = θ then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  change (∑ x : Bool, ∑ y : Bool,
      (((if x = θ then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)) * (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) •
        Measure.dirac (x, y)) {(b₁, b₂)} = _
  simp only [Fintype.sum_bool, add_apply, smul_apply, smul_eq_mul]
  cases θ <;> cases b₁ <;> cases b₂ <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

instance : IsMarkovKernel productWitnessKernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  have hsum : (productWitnessKernel θ) Set.univ =
      ∑ x : Bool × Bool, productWitnessKernel θ {x} := by
    rw [sum_measure_singleton, Finset.coe_univ]
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, productWitnessKernel_apply]
  cases θ
  · exact mod_cast (by norm_num :
      (1 / 4 : ℝ≥0) * (1 / 2) + (1 / 4) * (1 / 2) +
        ((3 / 4) * (1 / 2) + (3 / 4) * (1 / 2)) = 1)
  · exact mod_cast (by norm_num :
      (3 / 4 : ℝ≥0) * (1 / 2) + (3 / 4) * (1 / 2) +
        ((1 / 4) * (1 / 2) + (1 / 4) * (1 / 2)) = 1)

private lemma productWitnessKernel_map_fst (θ s : Bool) :
    (productWitnessKernel.map Prod.fst) θ {s} =
      ((if s = θ then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [map_apply_singleton]
  have hfilt : Finset.univ.filter (fun x : Bool × Bool ↦ x.1 = s) =
      {(s, false), (s, true)} := by
    ext ⟨b₁, b₂⟩
    cases b₂ <;> simp [eq_comm]
  have hpair : (s, false) ≠ (s, true) := fun h ↦ Bool.false_ne_true (Prod.ext_iff.mp h).2
  rw [hfilt, Finset.sum_pair hpair, productWitnessKernel_apply, productWitnessKernel_apply]
  cases s <;> cases θ
  · exact mod_cast (by norm_num : (3 / 4 : ℝ≥0) * (1 / 2) + (3 / 4) * (1 / 2) = 3 / 4)
  · exact mod_cast (by norm_num : (1 / 4 : ℝ≥0) * (1 / 2) + (1 / 4) * (1 / 2) = 1 / 4)
  · exact mod_cast (by norm_num : (1 / 4 : ℝ≥0) * (1 / 2) + (1 / 4) * (1 / 2) = 1 / 4)
  · exact mod_cast (by norm_num : (3 / 4 : ℝ≥0) * (1 / 2) + (3 / 4) * (1 / 2) = 3 / 4)

/-- **Positive witness on `Bool × Bool`**: on a non-degenerate parameter-dependent experiment
`productWitnessKernel : Kernel Bool (Bool × Bool)`, the non-injective coordinate projection
`Prod.fst : Bool × Bool → Bool` is sufficient and preserves Bayes risk at the uniform prior. -/
theorem productWitness_fst_sufficient_and_bayesRiskPreserving :
    IsSufficientStatistic productWitnessKernel Prod.fst ∧
      ProbabilityTheory.IsBlackwellSufficient
        (productWitnessKernel.map Prod.fst) productWitnessKernel ∧
      IsBayesRiskPreserving productWitnessKernel Prod.fst uniformBoolMeasure := by
  have hS : IsSufficientStatistic productWitnessKernel Prod.fst := by
    intro s _
    refine ⟨((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (s, false) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (s, true), ⟨?_⟩, ?_, ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
    · rintro ⟨b₁, b₂⟩ hb₁
      have hne1 : (b₁, b₂) ≠ (s, false) := fun h ↦ hb₁ (Prod.ext_iff.mp h).1
      have hne2 : (b₁, b₂) ≠ (s, true) := fun h ↦ hb₁ (Prod.ext_iff.mp h).1
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne1, hne2]
    · rintro θ _ ⟨b₁, b₂⟩ rfl
      rw [productWitnessKernel_apply, productWitnessKernel_map_fst, ENNReal.coe_mul]
      cases b₁ <;> cases b₂ <;>
        simp [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hπ : ∀ θ : Bool, uniformBoolMeasure {θ} ≠ 0 := fun θ ↦ by
    rw [uniformBoolMeasure_apply]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  exact ⟨hS,
    (equiv_sufficiency_tfae productWitnessKernel Prod.fst uniformBoolMeasure hπ).out 3 2 |>.1 hS,
    (isBayesRiskPreserving_iff_isSufficientStatistic
      productWitnessKernel Prod.fst uniformBoolMeasure hπ).2 hS⟩

/-- **Injectivity witness on `Bool`**: for the noiseless experiment `Kernel.id : Kernel Bool Bool`
under the uniform prior, every observation lies in the support and distinct observations have
non-proportional likelihoods, so every Bayes-risk preserving statistic `T : Bool → S` is
injective. -/
theorem bool_id_injective_of_isBayesRiskPreserving {S : Type*}
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (T : Bool → S)
    (hBRP : IsBayesRiskPreserving (Kernel.id : Kernel Bool Bool) T uniformBoolMeasure) :
    Function.Injective T := by
  have hπ : ∀ θ : Bool, uniformBoolMeasure {θ} ≠ 0 := fun θ ↦ by
    rw [uniformBoolMeasure_apply]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hsupp : ∀ x : Bool,
      x ∈ {x : Bool | ((Kernel.id : Kernel Bool Bool) ∘ₘ uniformBoolMeasure) {x} ≠ 0} := by
    intro x
    simp only [Set.mem_ofPred_eq, comp_apply_singleton, Kernel.id_apply]
    rw [Finset.sum_eq_single x]
    · simp [uniformBoolMeasure_apply]
    · intro θ _ hθ
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), hθ.symm]
    · simp
  have hinj := injOn_support_of_isBayesRiskPreserving (Kernel.id : Kernel Bool Bool) T
    uniformBoolMeasure hπ hBRP fun x _ x' _ hne ⟨c, hc⟩ ↦ by
      have h0 := hc x
      cases x <;> cases x' <;>
        simp [Measure.real_def, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
          at hne h0
  exact fun x x' hT ↦ hinj (hsupp x) (hsupp x') hT

/-- **Strict Bayes-risk gap and non-preservation witness on `Bool`**: collapsing `Bool` to `Unit`
strictly increases the 0–1 Bayes risk of `Kernel.id` from `0` to `2⁻¹`, and therefore fails
`IsBayesRiskPreserving`. -/
theorem bool_id_const_reduction_strict_gap :
    let L : Bool → Bool → ℝ≥0 := fun θ a ↦ if θ = a then 0 else 1
    finiteBayesRisk (Kernel.id : Kernel Bool Bool) uniformBoolMeasure L <
        finiteBayesRisk ((Kernel.id : Kernel Bool Bool).map (fun _ : Bool ↦ ()))
          uniformBoolMeasure L ∧
      ¬ IsBayesRiskPreserving (Kernel.id : Kernel Bool Bool) (fun _ : Bool ↦ ())
        uniformBoolMeasure := by
  intro L
  have hid : finiteBayesRisk (Kernel.id : Kernel Bool Bool) uniformBoolMeasure L = 0 := by
    rw [finiteBayesRisk_def, ← le_zero_iff]
    refine (bayesRisk_le_avgRisk _ _ Kernel.id uniformBoolMeasure).trans ?_
    rw [avgRisk_coe_eq_sum]
    simp [L, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hmap : finiteBayesRisk ((Kernel.id : Kernel Bool Bool).map (fun _ : Bool ↦ ()))
      uniformBoolMeasure L = (2 : ℝ≥0∞)⁻¹ := by
    rw [finiteBayesRisk_def]
    have hconst : ((Kernel.id : Kernel Bool Bool).map (fun _ : Bool ↦ ())) =
        Kernel.const Bool (Measure.dirac ()) := by
      ext θ : 1
      rw [Kernel.map_apply _ Measurable.of_discrete, Kernel.id_apply, Measure.map_dirac,
        Kernel.const_apply]
    rw [hconst, bayesRisk_const Measurable.of_discrete]
    refine le_antisymm ?_ (le_iInf fun b ↦ ?_)
    · refine (iInf_le _ false).trans ?_
      simp [L, uniformBoolMeasure_apply, lintegral_fintype]
    · cases b <;> simp [L, uniformBoolMeasure_apply, lintegral_fintype]
  have hgap : finiteBayesRisk (Kernel.id : Kernel Bool Bool) uniformBoolMeasure L <
      finiteBayesRisk ((Kernel.id : Kernel Bool Bool).map (fun _ : Bool ↦ ()))
        uniformBoolMeasure L := by
    rw [hid, hmap]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  refine ⟨hgap, fun hBRP ↦ ?_⟩
  have hinj := bool_id_injective_of_isBayesRiskPreserving (fun _ : Bool ↦ ()) hBRP
  exact Bool.false_ne_true (hinj rfl)

end Witnesses

end Papers.arxiv_2609_05286
