module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.MomentDuality.RichterRogosinski
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_04123.ConicDuality

/-!
# Almost Sure Distributionally Robust Optimization (AS-DRO)

Lean 4 formalization of Section 4 (`\label{sec:AS_DRO}`) of Yiqi Tian and Bo Zeng, *A Primal
Perspective on Distributionally Robust Optimization: An Investigation on Modeling and Solution
Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- `jointMarginalAmbiguitySet`, `measure_pi_mem_jointMarginalAmbiguitySet`.
- `violationSlack`, `asDroFeasible`, `asDroOptVal`, `mem_asDroFeasible_iff_ae`,
  `mem_asDroFeasible_iff_prob_one`, `mem_asDroFeasible_iff_dro_violationSlack`,
  `asDro_eq_dro_violationSlack`, `asDroJointFeasible`, `mem_asDroJointFeasible_iff_prob_one`,
  `asDroJointFeasible_iff_rowwise`, `asDroJointFeasible_eq_asDroFeasible`.
- `violationSet`, `ro_subset_asDro`, `asDro_subset_dro`, `ro_subset_asDro_subset_dro`,
  `droOptVal_le_asDroOptVal_le_roOptVal`, `rem_strict_ro_ssubset_asDro_iff`,
  `rem_strict_asDro_ssubset_dro_iff`.
- `discreteExampleAmbiguitySet`, `table_discrete_example_ro`, `table_discrete_example_P1`,
  `table_discrete_example_P2`, `continuousWassersteinAmbiguitySet`, `table_continuous_example_ro`,
  `table_continuous_example_asDro`, `table_continuous_example_dro`,
  `table_continuous_example_strict_inclusions`.
- `asDroDualFeasible`, `as_dro_dual_row_iff_of_integrable`, `as_dro_dual_row_iff`,
  `as_dro_dual_iff`, `as_dro_dual_optVal_eq`, `as_dro_dual_witness_finTwo`.
- `mpAsDroFeasible`, `asDroFeasible_subset_mpAsDroFeasible`, `spO1AsDroFeasible`,
  `spO1AsDro_iSup_eq_worstCase`, `spO1AsDro_eq_worstCase`, `asDro_row_iff_spO1AsDro_le_zero`.

## Source correspondence

- `\label{def:Marginal-ambiguity}`: `jointMarginalAmbiguitySet`,
  `measure_pi_mem_jointMarginalAmbiguitySet`.
- `\eqref{as_dro-c}`, `\eqref{eq:ASDRO-sup}`: `violationSlack`, `asDroFeasible`, `asDroOptVal`,
  `mem_asDroFeasible_iff_ae`, `mem_asDroFeasible_iff_prob_one`, `asDro_eq_dro_violationSlack`,
  `asDroJointFeasible`, `asDroJointFeasible_eq_asDroFeasible`.
- `\label{RO_DRO_Inclusion}`, `\label{rem:strict}`: `violationSet`, `ro_subset_asDro`,
  `asDro_subset_dro`, `ro_subset_asDro_subset_dro`, `rem_strict_ro_ssubset_asDro_iff`,
  `rem_strict_asDro_ssubset_dro_iff`.
- `\label{tab:discrete_example}`, `\label{tab:continuous_example}`: `discreteExampleAmbiguitySet`,
  `table_discrete_example_ro`, `table_discrete_example_P1`, `table_discrete_example_P2`,
  `continuousWassersteinAmbiguitySet`, `table_continuous_example_ro`,
  `table_continuous_example_asDro`, `table_continuous_example_dro`,
  `table_continuous_example_strict_inclusions`.
- `\label{AS-dro-dual}`: `asDroDualFeasible`, `as_dro_dual_row_iff_of_integrable`,
  `as_dro_dual_row_iff`, `as_dro_dual_iff`, `as_dro_dual_optVal_eq`, `as_dro_dual_witness_finTwo`.
- `\label{sec:ASDRO-BiCS}`, `\eqref{eq:ASDRO-master-refined}`, `\eqref{SP-bilinear-ASDRO-all}`:
  `mpAsDroFeasible`, `asDroFeasible_subset_mpAsDroFeasible`, `spO1AsDroFeasible`,
  `spO1AsDro_iSup_eq_worstCase`, `spO1AsDro_eq_worstCase`, `asDro_row_iff_spO1AsDro_le_zero`.

## Scope notes

- The conic AS-DRO dual reformulation (`\label{AS-dro-dual}`) carries the standing integrability /
  controlled-growth hypothesis of Assumption 1(ii), matching `ConicDuality.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 1. Joint Marginal Ambiguity Sets -/

section JointMarginalAmbiguity
variable {𝔪 : Type*} {Ξ : 𝔪 → Type*} [∀ m, MeasurableSpace (Ξ m)]

/-- Joint ambiguity set induced by marginal ambiguity sets `P m` on `Ξ m`
(`\label{def:Marginal-ambiguity}`): probability measures on `∀ m, Ξ m` whose `m`-th coordinate
pushforward belongs to `P m`. -/
def jointMarginalAmbiguitySet (P : ∀ m, Set (Measure (Ξ m))) : Set (Measure (∀ m, Ξ m)) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ m, μ.map (Function.eval m) ∈ P m}

/-- Definitional set equality for `jointMarginalAmbiguitySet`. -/
lemma jointMarginalAmbiguitySet_def (P : ∀ m, Set (Measure (Ξ m))) :
    jointMarginalAmbiguitySet P =
      {μ | IsProbabilityMeasure μ ∧ ∀ m, μ.map (Function.eval m) ∈ P m} := rfl

@[simp, grind =] lemma mem_jointMarginalAmbiguitySet_iff {P : ∀ m, Set (Measure (Ξ m))}
    {μ : Measure (∀ m, Ξ m)} :
    μ ∈ jointMarginalAmbiguitySet P ↔
      IsProbabilityMeasure μ ∧ ∀ m, μ.map (Function.eval m) ∈ P m := .rfl

/-- On a finite index type, any family of probability measures `Q m ∈ P m` induces a product
measure `Measure.pi Q` in `jointMarginalAmbiguitySet P` with exact marginals `Q m`. -/
theorem measure_pi_mem_jointMarginalAmbiguitySet [Fintype 𝔪] {P : ∀ m, Set (Measure (Ξ m))}
    {Q : ∀ m, Measure (Ξ m)} (hQ_prob : ∀ m, IsProbabilityMeasure (Q m))
    (hQ_mem : ∀ m, Q m ∈ P m) : Measure.pi Q ∈ jointMarginalAmbiguitySet P := by
  have : ∀ m, IsProbabilityMeasure (Q m) := hQ_prob
  refine mem_jointMarginalAmbiguitySet_iff.mpr ⟨inferInstance, fun m ↦ ?_⟩
  rw [(MeasureTheory.measurePreserving_eval (μ := Q) m).map_eq]
  exact hQ_mem m
end JointMarginalAmbiguity

/-! ### 2. AS-DRO Formulation, Violation Slack, and Joint/Individual Equivalence -/

section ViolationSlack
variable {X Ξ : Type*}

/-- Nonnegative constraint violation slack `max (f a x - b) 0` (`\eqref{eq:ASDRO-sup}`). -/
def violationSlack (f : Ξ → X → ℝ) (b : ℝ) (a : Ξ) (x : X) : ℝ := max (f a x - b) 0

/-- Definitional equality for `violationSlack`. -/
lemma violationSlack_def (f : Ξ → X → ℝ) (b : ℝ) :
    violationSlack f b = fun a x ↦ max (f a x - b) 0 := rfl

@[simp, grind =] lemma violationSlack_apply (f : Ξ → X → ℝ) (b : ℝ) (a : Ξ) (x : X) :
    violationSlack f b a x = max (f a x - b) 0 := rfl

/-- The violation slack is always nonnegative. -/
theorem violationSlack_nonneg (f : Ξ → X → ℝ) (b : ℝ) (a : Ξ) (x : X) :
    0 ≤ violationSlack f b a x := le_max_right _ _

/-- The violation slack vanishes if and only if `f a x ≤ b`. -/
theorem violationSlack_eq_zero_iff (f : Ξ → X → ℝ) (b : ℝ) (a : Ξ) (x : X) :
    violationSlack f b a x = 0 ↔ f a x ≤ b := by
  rw [violationSlack_apply, max_eq_right_iff, sub_nonpos]

/-- Under a finite measure, integrability of `a ↦ f a x` implies integrability of its violation
slack `a ↦ violationSlack f b a x`. -/
theorem integrable_violationSlack [MeasurableSpace Ξ] {μ : Measure Ξ} [IsFiniteMeasure μ]
    {f : Ξ → X → ℝ} {b : ℝ} {x : X} (hf : Integrable (fun a ↦ f a x) μ) :
    Integrable (fun a ↦ violationSlack f b a x) μ :=
  (hf.sub (integrable_const b)).sup (integrable_const 0)
end ViolationSlack

section ASDRORowwise
variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

/-- Almost-sure DRO feasible set (`\eqref{as_dro-c}`): decisions `x ∈ 𝒳` whose violation event
`{a | b m < f m a x}` is null under every admissible distribution `μ ∈ P m` and row `m`. -/
def asDroFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    Set X := {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, μ {a | b m < f m a x} = 0}

/-- Definitional set equality for `asDroFeasible`. -/
lemma asDroFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    asDroFeasible 𝒳 P f b = {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, μ {a | b m < f m a x} = 0} := rfl

@[simp, grind =] lemma mem_asDroFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ asDroFeasible 𝒳 P f b ↔ x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, μ {a | b m < f m a x} = 0 := .rfl

/-- Almost-everywhere characterization of `asDroFeasible` (`\eqref{as_dro-c}`). -/
theorem mem_asDroFeasible_iff_ae {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ}
    {b : 𝔪 → ℝ} {x : X} :
    x ∈ asDroFeasible 𝒳 P f b ↔ x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, ∀ᵐ a ∂μ, f m a x ≤ b m := by
  rw [mem_asDroFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall₂_congr fun μ _ ↦ ?_)
  rw [ae_iff]; simp only [not_le]

/-- Probability-one characterization of `asDroFeasible` for probability ambiguity sets and
measurable satisfaction events (`\eqref{as_dro-c}`). -/
theorem mem_asDroFeasible_iff_prob_one {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X}
    (hmeas : ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    x ∈ asDroFeasible 𝒳 P f b ↔ x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, μ {a | f m a x ≤ b m} = 1 := by
  rw [mem_asDroFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall₂_congr fun μ hμ ↦ ?_)
  have : IsProbabilityMeasure μ := hprob m μ hμ
  rw [show {a : Ξ | b m < f m a x} = {a : Ξ | f m a x ≤ b m}ᶜ by ext a; simp [not_le],
    prob_compl_eq_zero_iff (hmeas m)]

private lemma row_asDro_iff_integral_violationSlack_le_zero {μ : Measure Ξ} [IsFiniteMeasure μ]
    {f : Ξ → X → ℝ} {b : ℝ} {x : X} (hf : Integrable (fun a ↦ f a x) μ) :
    μ {a | b < f a x} = 0 ↔
      Integrable (fun a ↦ violationSlack f b a x) μ ∧ ∫ a, violationSlack f b a x ∂μ ≤ 0 := by
  have hv_int : Integrable (fun a ↦ violationSlack f b a x) μ := integrable_violationSlack hf
  constructor
  · intro hnull
    have hae_le : ∀ᵐ a ∂μ, f a x ≤ b := ae_iff.mpr (by simpa [not_le] using hnull)
    refine ⟨hv_int, ?_⟩
    rw [integral_congr_ae (hae_le.mono fun a ha ↦ (violationSlack_eq_zero_iff f b a x).mpr ha),
      integral_zero]
  · rintro ⟨_, hle⟩
    have hzero : ∫ a, violationSlack f b a x ∂μ = 0 :=
      le_antisymm hle (integral_nonneg fun a ↦ violationSlack_nonneg f b a x)
    have hae_le : ∀ᵐ a ∂μ, f a x ≤ b :=
      ((integral_eq_zero_iff_of_nonneg (fun a ↦ violationSlack_nonneg f b a x) hv_int).mp
        hzero).mono fun a ha ↦ (violationSlack_eq_zero_iff f b a x).mp ha
    simpa [not_le] using ae_iff.mp hae_le

/-- Pointwise worst-case expected violation-slack equivalence (`\eqref{eq:ASDRO-sup}`): under
integrability of `a ↦ f m a x`, AS-DRO feasibility at `x` coincides with standard DRO feasibility
for `violationSlack (f m) (b m)` against target `0`. -/
theorem mem_asDroFeasible_iff_dro_violationSlack {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X}
    (hint : ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) :
    x ∈ asDroFeasible 𝒳 P f b ↔
      x ∈ droFeasible 𝒳 P (fun m a x ↦ violationSlack (f m) (b m) a x) (fun _ ↦ 0) := by
  rw [mem_asDroFeasible_iff, mem_droFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ forall₂_congr fun μ hμ ↦ ?_)
  have : IsProbabilityMeasure μ := hprob m μ hμ
  exact row_asDro_iff_integral_violationSlack_le_zero (hint m μ hμ)

/-- Set-level worst-case expected violation-slack reformulation (`\eqref{eq:ASDRO-sup}`): under
standing integrability on `𝒳`, `asDroFeasible 𝒳 P f b` equals the standard DRO feasible set for
the nonnegative violation slack against target `0`. -/
theorem asDro_eq_dro_violationSlack {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ}
    (hint : ∀ x ∈ 𝒳, ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) {b : 𝔪 → ℝ} :
    asDroFeasible 𝒳 P f b =
      droFeasible 𝒳 P (fun m a x ↦ violationSlack (f m) (b m) a x) (fun _ ↦ 0) := by
  ext x; by_cases hx : x ∈ 𝒳
  · exact mem_asDroFeasible_iff_dro_violationSlack hprob (hint x hx)
  · simp [hx]
end ASDRORowwise

section ASDROOptVal
variable {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ]

/-- Optimal objective value of the AS-DRO problem (`\eqref{eq:ASDRO-sup}`) in `EReal`. -/
noncomputable def asDroOptVal (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → E → ℝ)
    (b : 𝔪 → ℝ) (c : E) : EReal :=
  sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' asDroFeasible 𝒳 P f b)

/-- Definitional `sInf` formula for `asDroOptVal`. -/
lemma asDroOptVal_def (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ)
    (c : E) :
    asDroOptVal 𝒳 P f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' asDroFeasible 𝒳 P f b) :=
  rfl

@[simp, grind =] lemma asDroOptVal_apply (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ))
    (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    asDroOptVal 𝒳 P f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' asDroFeasible 𝒳 P f b) :=
  rfl
end ASDROOptVal

section ASDROJoint
variable {X 𝔪 : Type*} {Ξ : 𝔪 → Type*} [∀ m, MeasurableSpace (Ξ m)]

/-- Joint AS-DRO feasible set over the product space `∀ m, Ξ m` under `jointMarginalAmbiguitySet`:
all rows hold simultaneously almost surely under every joint measure with marginals in `P m`. -/
def asDroJointFeasible (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (f : ∀ m, Ξ m → X → ℝ)
    (b : 𝔪 → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ μ ∈ jointMarginalAmbiguitySet P, μ {a : ∀ m, Ξ m | ∃ m, b m < f m (a m) x} = 0}

/-- Definitional set equality for `asDroJointFeasible`. -/
lemma asDroJointFeasible_def (𝒳 : Set X) (P : ∀ m, Set (Measure (Ξ m))) (f : ∀ m, Ξ m → X → ℝ)
    (b : 𝔪 → ℝ) :
    asDroJointFeasible 𝒳 P f b =
      {x ∈ 𝒳 | ∀ μ ∈ jointMarginalAmbiguitySet P, μ {a : ∀ m, Ξ m | ∃ m, b m < f m (a m) x} = 0} :=
  rfl

@[simp, grind =] lemma mem_asDroJointFeasible_iff {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    {f : ∀ m, Ξ m → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ asDroJointFeasible 𝒳 P f b ↔
      x ∈ 𝒳 ∧ ∀ μ ∈ jointMarginalAmbiguitySet P,
        μ {a : ∀ m, Ξ m | ∃ m, b m < f m (a m) x} = 0 := .rfl

/-- Probability-one characterization of `asDroJointFeasible` on countable row indices with
measurable rowwise satisfaction sets. -/
theorem mem_asDroJointFeasible_iff_prob_one [Countable 𝔪] {𝒳 : Set X}
    {P : ∀ m, Set (Measure (Ξ m))} {f : ∀ m, Ξ m → X → ℝ} {b : 𝔪 → ℝ} {x : X}
    (hmeas : ∀ m, MeasurableSet {a : Ξ m | f m a x ≤ b m}) :
    x ∈ asDroJointFeasible 𝒳 P f b ↔
      x ∈ 𝒳 ∧ ∀ μ ∈ jointMarginalAmbiguitySet P,
        μ {a : ∀ m, Ξ m | ∀ m, f m (a m) x ≤ b m} = 1 := by
  rw [mem_asDroJointFeasible_iff]
  refine and_congr_right' (forall₂_congr fun μ hμ ↦ ?_)
  have : IsProbabilityMeasure μ := (mem_jointMarginalAmbiguitySet_iff.mp hμ).1
  have hsat_meas : MeasurableSet {a : ∀ m, Ξ m | ∀ m, f m (a m) x ≤ b m} := by
    rw [show {a : ∀ m, Ξ m | ∀ m, f m (a m) x ≤ b m} =
        ⋂ m : 𝔪, (Function.eval m) ⁻¹' {y : Ξ m | f m y x ≤ b m} by ext a; simp]
    exact MeasurableSet.iInter fun m ↦ (measurable_pi_apply m) (hmeas m)
  rw [show {a : ∀ m, Ξ m | ∃ m, b m < f m (a m) x} =
      {a : ∀ m, Ξ m | ∀ m, f m (a m) x ≤ b m}ᶜ by ext a; simp [not_le],
    prob_compl_eq_zero_iff hsat_meas]

/-- Joint vs. individual AS-DRO equivalence for heterogeneous row sample spaces `Ξ m` under
the joint marginal ambiguity set (`\label{def:Marginal-ambiguity}`). -/
theorem asDroJointFeasible_iff_rowwise [Finite 𝔪] {𝒳 : Set X} {P : ∀ m, Set (Measure (Ξ m))}
    (hP_ne : ∀ m, (P m).Nonempty) (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : ∀ m, Ξ m → X → ℝ} {b : 𝔪 → ℝ} {x : X}
    (hmeas : ∀ m, MeasurableSet {a : Ξ m | f m a x ≤ b m}) :
    x ∈ asDroJointFeasible 𝒳 P f b ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, μ {a : Ξ m | b m < f m a x} = 0 := by
  classical
  have : Fintype 𝔪 := Fintype.ofFinite 𝔪
  have hviol_meas (m : 𝔪) : MeasurableSet {a : Ξ m | b m < f m a x} := by
    rw [show {a : Ξ m | b m < f m a x} = {a : Ξ m | f m a x ≤ b m}ᶜ by ext a; simp [not_le]]
    exact (hmeas m).compl
  rw [mem_asDroJointFeasible_iff]
  refine and_congr_right' ⟨fun hjoint m Q₀ hQ₀ ↦ ?_, fun hrow μ hμ ↦ ?_⟩
  · choose R hR using hP_ne
    let Q : ∀ j, Measure (Ξ j) := fun j ↦ if h : j = m then h ▸ Q₀ else R j
    have hQ_mem : ∀ j, Q j ∈ P j := fun j ↦ by
      dsimp only [Q]; split_ifs with h
      · subst h; exact hQ₀
      · exact hR j
    have hQ_prob : ∀ j, IsProbabilityMeasure (Q j) := fun j ↦ hP_prob j (Q j) (hQ_mem j)
    have : ∀ j, IsProbabilityMeasure (Q j) := hQ_prob
    have hsub : (Function.eval m) ⁻¹' {a : Ξ m | b m < f m a x} ⊆
        {a : ∀ j, Ξ j | ∃ j, b j < f j (a j) x} := fun a ha ↦ ⟨m, ha⟩
    have hzero := measure_mono_null hsub
      (hjoint (Measure.pi Q) (measure_pi_mem_jointMarginalAmbiguitySet hQ_prob hQ_mem))
    have hQm : Q m = Q₀ := by simp [Q]
    rw [← hQm, ← (MeasureTheory.measurePreserving_eval (μ := Q) m).map_eq,
      Measure.map_apply (measurable_pi_apply m) (hviol_meas m)]
    exact hzero
  · rw [show {a : ∀ m, Ξ m | ∃ m, b m < f m (a m) x} =
        ⋃ m : 𝔪, (Function.eval m) ⁻¹' {y : Ξ m | b m < f m y x} by ext a; simp,
      measure_iUnion_null_iff]
    intro m
    rw [← Measure.map_apply (measurable_pi_apply m) (hviol_meas m)]
    exact hrow m _ ((mem_jointMarginalAmbiguitySet_iff.mp hμ).2 m)
end ASDROJoint

/-- Joint vs. individual AS-DRO feasible-set equality on a shared row sample space `Ξ`:
under `jointMarginalAmbiguitySet P`, joint almost-sure satisfaction coincides with `asDroFeasible`.
-/
theorem asDroJointFeasible_eq_asDroFeasible {X Ξ 𝔪 : Type*} [Finite 𝔪] [MeasurableSpace Ξ]
    {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)} (hP_ne : ∀ m, (P m).Nonempty)
    (hP_prob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ}
    (hmeas : ∀ x ∈ 𝒳, ∀ m, MeasurableSet {a : Ξ | f m a x ≤ b m}) :
    asDroJointFeasible (Ξ := fun _ : 𝔪 ↦ Ξ) 𝒳 P f b = asDroFeasible 𝒳 P f b := by
  ext x; by_cases hx : x ∈ 𝒳
  · exact (asDroJointFeasible_iff_rowwise hP_ne hP_prob (hmeas x hx)).trans
      mem_asDroFeasible_iff.symm
  · simp [hx]

/-! ### 3. Nested Feasibility Inclusions and Strictness Characterizations -/

section ViolationSet
variable {X Ξ : Type*}

/-- Violation event `V_m(x) = {a ∈ 𝒜 | b < f a x}` restricted to the sample space `𝒜`
(`\label{rem:strict}`). -/
def violationSet (𝒜 : Set Ξ) (f : Ξ → X → ℝ) (b : ℝ) (x : X) : Set Ξ := {a ∈ 𝒜 | b < f a x}

/-- Definitional set equality for `violationSet`. -/
lemma violationSet_def (𝒜 : Set Ξ) (f : Ξ → X → ℝ) (b : ℝ) (x : X) :
    violationSet 𝒜 f b x = {a ∈ 𝒜 | b < f a x} := rfl

@[simp, grind =] lemma mem_violationSet_iff {𝒜 : Set Ξ} {f : Ξ → X → ℝ} {b : ℝ} {x : X} {a : Ξ} :
    a ∈ violationSet 𝒜 f b x ↔ a ∈ 𝒜 ∧ b < f a x := .rfl
end ViolationSet

section InclusionsAndStrictness
variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

private lemma measure_violationSet_eq {𝒜 : Set Ξ} {μ : Measure Ξ} (hsupp : μ 𝒜ᶜ = 0)
    (f : Ξ → X → ℝ) (b : ℝ) (x : X) : μ (violationSet 𝒜 f b x) = μ {a | b < f a x} := by
  refine le_antisymm (measure_mono fun _ ha ↦ ha.2) ?_
  have hsub : {a | b < f a x} ⊆ violationSet 𝒜 f b x ∪ 𝒜ᶜ := fun a ha ↦ by
    by_cases hA : a ∈ 𝒜; exacts [Or.inl ⟨hA, ha⟩, Or.inr hA]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hsupp, add_zero]))

/-- First inclusion (`\label{RO_DRO_Inclusion}`): `roFeasible ⊆ asDroFeasible` whenever every
admissible distribution `μ ∈ P m` is supported on `𝒜 m`. -/
theorem ro_subset_asDro {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} :
    roFeasible 𝒳 𝒜 f b ⊆ asDroFeasible 𝒳 P f b := by
  intro x hx; obtain ⟨hx𝒳, hro⟩ := mem_roFeasible_iff.mp hx
  refine mem_asDroFeasible_iff.mpr ⟨hx𝒳, fun m μ hμ ↦ ?_⟩
  have hsub : {a | b m < f m a x} ⊆ (𝒜 m)ᶜ := fun a ha hA ↦ not_lt_of_ge (hro m a hA) ha
  exact measure_mono_null hsub (hsupp m μ hμ)

/-- Second inclusion (`\label{RO_DRO_Inclusion}`): `asDroFeasible ⊆ droFeasible` for probability
ambiguity sets under standing integrability of `a ↦ f m a x`. -/
theorem asDro_subset_dro {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ) {f : 𝔪 → Ξ → X → ℝ}
    (hint : ∀ x ∈ 𝒳, ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) {b : 𝔪 → ℝ} :
    asDroFeasible 𝒳 P f b ⊆ droFeasible 𝒳 P f b := by
  intro x hx; obtain ⟨hx𝒳, hae⟩ := mem_asDroFeasible_iff_ae.mp hx
  refine mem_droFeasible_iff.mpr ⟨hx𝒳, fun m μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hprob m μ hμ
  have hf : Integrable (fun a ↦ f m a x) μ := hint x hx𝒳 m μ hμ
  refine ⟨hf, ?_⟩
  calc ∫ a, f m a x ∂μ ≤ ∫ _, b m ∂μ := integral_mono_ae hf (integrable_const (b m)) (hae m μ hμ)
    _ = b m := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Nested feasibility chain** (`\label{RO_DRO_Inclusion}`):
`roFeasible 𝒳 𝒜 f b ⊆ asDroFeasible 𝒳 P f b ⊆ droFeasible 𝒳 P f b`. -/
theorem ro_subset_asDro_subset_dro {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → X → ℝ} (hint : ∀ x ∈ 𝒳, ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ)
    {b : 𝔪 → ℝ} :
    roFeasible 𝒳 𝒜 f b ⊆ asDroFeasible 𝒳 P f b ∧ asDroFeasible 𝒳 P f b ⊆ droFeasible 𝒳 P f b :=
  ⟨ro_subset_asDro hsupp, asDro_subset_dro hprob hint⟩

/-- Optimal-value ordering induced by `ro_subset_asDro_subset_dro`:
`droOptVal ≤ asDroOptVal ≤ roOptVal` in `EReal`. -/
theorem droOptVal_le_asDroOptVal_le_roOptVal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {𝒳 : Set E} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → E → ℝ} (hint : ∀ x ∈ 𝒳, ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ)
    {b : 𝔪 → ℝ} (c : E) :
    droOptVal 𝒳 P f b c ≤ asDroOptVal 𝒳 P f b c ∧ asDroOptVal 𝒳 P f b c ≤ roOptVal 𝒳 𝒜 f b c :=
  ⟨sInf_le_sInf (Set.image_mono (asDro_subset_dro hprob hint)),
    sInf_le_sInf (Set.image_mono (ro_subset_asDro hsupp))⟩

/-- Strictness characterization of the first inclusion (`\label{rem:strict}`):
`roFeasible ⊂ asDroFeasible` iff some `x ∈ 𝒳` has every `violationSet (𝒜 m) (f m) (b m) x`
null under every `μ ∈ P m`, while at least one row `m₀` has a nonempty violation set. -/
theorem rem_strict_ro_ssubset_asDro_iff {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} :
    roFeasible 𝒳 𝒜 f b ⊂ asDroFeasible 𝒳 P f b ↔
      ∃ x ∈ 𝒳, (∀ m, ∀ μ ∈ P m, μ (violationSet (𝒜 m) (f m) (b m) x) = 0) ∧
        ∃ m₀, (violationSet (𝒜 m₀) (f m₀) (b m₀) x).Nonempty := by
  rw [Set.ssubset_iff_of_subset (ro_subset_asDro hsupp)]
  refine exists_congr fun x ↦ ?_; simp only [mem_asDroFeasible_iff, mem_roFeasible_iff]
  constructor
  · rintro ⟨⟨hx𝒳, hnull⟩, hnot_ro⟩
    refine ⟨hx𝒳, fun m μ hμ ↦ (measure_violationSet_eq (hsupp m μ hμ) _ _ _).trans (hnull m μ hμ),
      ?_⟩
    have hnot : ¬ ∀ m, ∀ a ∈ 𝒜 m, f m a x ≤ b m := fun h ↦ hnot_ro ⟨hx𝒳, h⟩
    push Not at hnot; obtain ⟨m₀, a₀, ha₀, hlt⟩ := hnot; exact ⟨m₀, a₀, ha₀, hlt⟩
  · rintro ⟨hx𝒳, hnull, m₀, a₀, ha₀, hlt⟩
    exact ⟨⟨hx𝒳, fun m μ hμ ↦
      (measure_violationSet_eq (hsupp m μ hμ) _ _ _).symm.trans (hnull m μ hμ)⟩,
      fun ⟨_, hro⟩ ↦ not_lt_of_ge (hro m₀ a₀ ha₀) hlt⟩

/-- Strictness characterization of the second inclusion (`\label{rem:strict}`):
`asDroFeasible ⊂ droFeasible` iff some `x ∈ droFeasible` has strictly positive violation
probability `0 < μ₀ (violationSet (𝒜 m₀) (f m₀) (b m₀) x)` for some row `m₀` and `μ₀ ∈ P m₀`. -/
theorem rem_strict_asDro_ssubset_dro_iff {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    (hsupp : ∀ m, ∀ μ ∈ P m, μ (𝒜 m)ᶜ = 0) (hprob : ∀ m, ∀ μ ∈ P m, IsProbabilityMeasure μ)
    {f : 𝔪 → Ξ → X → ℝ} (hint : ∀ x ∈ 𝒳, ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ)
    {b : 𝔪 → ℝ} :
    asDroFeasible 𝒳 P f b ⊂ droFeasible 𝒳 P f b ↔
      ∃ x ∈ droFeasible 𝒳 P f b, ∃ m₀, ∃ μ₀ ∈ P m₀,
        0 < μ₀ (violationSet (𝒜 m₀) (f m₀) (b m₀) x) := by
  rw [Set.ssubset_iff_of_subset (asDro_subset_dro hprob hint)]
  refine exists_congr fun x ↦ and_congr_right fun hx_dro ↦ ?_
  have hx𝒳 : x ∈ 𝒳 := (mem_droFeasible_iff.mp hx_dro).1
  rw [mem_asDroFeasible_iff]; push Not
  exact ⟨fun h ↦ let ⟨m₀, μ₀, hμ₀, hne⟩ := h hx𝒳
      ⟨m₀, μ₀, hμ₀, (measure_violationSet_eq (hsupp m₀ μ₀ hμ₀) _ _ _).symm ▸
        pos_iff_ne_zero.mpr hne⟩,
    fun ⟨m₀, μ₀, hμ₀, hpos⟩ _ ↦
      ⟨m₀, μ₀, hμ₀, (measure_violationSet_eq (hsupp m₀ μ₀ hμ₀) _ _ _).symm ▸ hpos.ne'⟩⟩
end InclusionsAndStrictness

/-! ### 4. Discrete and Continuous Wasserstein Separation Examples -/

section SeparationExamples

private lemma isWeightVec_half : MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  (MeasureTheory.isWeightVec_iff _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩

private lemma not_finiteProbMeasure_two_zero_of_mem {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {a₀ a₁ : Ξ} {s : Set Ξ} (ha₁ : a₁ ∈ s)
    (hzero : MeasureTheory.finiteProbMeasure (![a₀, a₁] : Fin 2 → Ξ) ![1 / 2, 1 / 2] s = 0) :
    False := by
  have hle : ENNReal.ofReal (1 / 2) ≤
      MeasureTheory.finiteProbMeasure (![a₀, a₁] : Fin 2 → Ξ) ![1 / 2, 1 / 2] s := by
    calc ENNReal.ofReal (1 / 2)
        ≤ ∑ i : Fin 2, ENNReal.ofReal ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i) *
            ({a₁} : Set Ξ).indicator 1 (![a₀, a₁] i) := by rw [Fin.sum_univ_two]; simp
      _ = MeasureTheory.finiteProbMeasure (![a₀, a₁] : Fin 2 → Ξ) ![1 / 2, 1 / 2] {a₁} :=
          (MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass _ _ {a₁}).symm
      _ ≤ MeasureTheory.finiteProbMeasure (![a₀, a₁] : Fin 2 → Ξ) ![1 / 2, 1 / 2] s :=
          measure_mono (Set.singleton_subset_iff.mpr ha₁)
  rw [hzero] at hle; exact (ENNReal.ofReal_pos.mpr (by norm_num)).not_ge hle

/-- Moment ambiguity set on the two-point space `{1, 3}` with upper mean bound `u`
(`\label{tab:discrete_example}`). -/
def discreteExampleAmbiguitySet (u : ℝ) : Set (Measure ℝ) :=
  Optimization.momentAmbiguitySet ({1, 3} : Set ℝ) (fun (_ : Unit) a ↦ a) (fun _ ↦ u)

/-- Definitional equality for `discreteExampleAmbiguitySet`. -/
lemma discreteExampleAmbiguitySet_def (u : ℝ) :
    discreteExampleAmbiguitySet u =
      Optimization.momentAmbiguitySet ({1, 3} : Set ℝ) (fun (_ : Unit) a ↦ a) (fun _ ↦ u) := rfl

@[simp, grind =] lemma mem_discreteExampleAmbiguitySet_iff {u : ℝ} {μ : Measure ℝ} :
    μ ∈ discreteExampleAmbiguitySet u ↔
      IsProbabilityMeasure μ ∧ μ ({1, 3} : Set ℝ)ᶜ = 0 ∧ ∫ a, a ∂μ ≤ u := by
  rw [discreteExampleAmbiguitySet_def, Optimization.mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨hp, hs, _, hle⟩ ↦ ⟨hp, hs, hle ()⟩, fun ⟨hp, hs, hle⟩ ↦ ⟨hp, hs, ?_, fun _ ↦ hle⟩⟩
  have : IsProbabilityMeasure μ := hp
  exact fun _ ↦ Optimization.integrable_of_boundedOn_support hs continuous_id.aestronglyMeasurable
    (C := 3) fun a ha ↦ by rcases ha with rfl | rfl <;> norm_num

private lemma integral_id_eq_one_add_two_mul_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ ({1, 3} : Set ℝ)ᶜ = 0) : ∫ a, a ∂μ = 1 + 2 * μ.real {3} := by
  have hae : (fun a : ℝ ↦ a) =ᵐ[μ] fun a ↦ 1 + 2 * ({3} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) a :=
    (ae_iff.mpr hsupp).mono fun a ha ↦ by rcases ha with rfl | rfl <;> norm_num [Set.indicator]
  have hind_int : Integrable (({3} : Set ℝ).indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 3)
  rw [integral_congr_ae hae, integral_add (integrable_const 1) (hind_int.const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_indicator (measurableSet_singleton 3), setIntegral_const, smul_eq_mul, mul_one]

/-- Discrete example RO feasible set (`\label{tab:discrete_example}`): `[0, 1/3]`. -/
theorem table_discrete_example_ro :
    roFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ ({1, 3} : Set ℝ)) (fun _ a x ↦ a * x)
      (fun _ ↦ 1) = Set.Icc (0 : ℝ) (1 / 3) := by
  ext x; simp only [mem_roFeasible_iff, Set.mem_Ici, Set.mem_Icc]
  refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, by linarith [h () 3 (by simp)]⟩,
    fun ⟨hx0, hx13⟩ ↦ ⟨hx0, fun _ a ha ↦ by rcases ha with rfl | rfl <;> linarith⟩⟩

/-- Discrete example under `P₁` (`\label{tab:discrete_example}`): `AS-DRO = DRO = [0, 1]` and
`RO ⊂ AS-DRO` strictly. -/
theorem table_discrete_example_P1 :
    let P₁ : Unit → Set (Measure ℝ) := fun _ ↦ discreteExampleAmbiguitySet 1
    asDroFeasible (Set.Ici (0 : ℝ)) P₁ (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc 0 1 ∧
      droFeasible (Set.Ici (0 : ℝ)) P₁ (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc 0 1 ∧
      roFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ ({1, 3} : Set ℝ)) (fun _ a x ↦ a * x)
        (fun _ ↦ 1) ⊂ asDroFeasible (Set.Ici (0 : ℝ)) P₁ (fun _ a x ↦ a * x) (fun _ ↦ 1) := by
  intro P₁
  have hdirac1 : Measure.dirac (1 : ℝ) ∈ discreteExampleAmbiguitySet 1 :=
    Optimization.dirac_mem_momentAmbiguitySet_iff.mpr ⟨by simp, fun _ ↦ le_rfl⟩
  have hP1_ae1 : ∀ μ ∈ discreteExampleAmbiguitySet 1, ∀ᵐ a ∂μ, a = 1 := fun μ hμ ↦ by
    obtain ⟨hprob, hsupp, hle⟩ := mem_discreteExampleAmbiguitySet_iff.mp hμ
    have : IsProbabilityMeasure μ := hprob
    rw [integral_id_eq_one_add_two_mul_three hsupp] at hle
    have hreal0 : μ.real {3} = 0 := le_antisymm (by linarith) measureReal_nonneg
    have hmeas0 : μ {3} = 0 := by
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ {3})] at hreal0
    have hne3_ae : ∀ᵐ a ∂μ, a ≠ 3 := ae_iff.mpr (by simpa using hmeas0)
    filter_upwards [ae_iff.mpr hsupp, hne3_ae] with a ha hne3
    rcases ha with rfl | rfl; exacts [rfl, absurd rfl hne3]
  have hasdro : asDroFeasible (Set.Ici (0 : ℝ)) P₁ (fun _ a x ↦ a * x) (fun _ ↦ 1) =
      Set.Icc 0 1 := by
    ext x; rw [mem_asDroFeasible_iff_ae]; simp only [Set.mem_Ici, Set.mem_Icc]
    refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, fun _ μ hμ ↦ ?_⟩⟩
    · have h1 := h () _ hdirac1
      rw [ae_dirac_iff (measurableSet_le (measurable_mul_const x) measurable_const)] at h1; linarith
    · filter_upwards [hP1_ae1 μ hμ] with a ha; rw [ha, one_mul]; exact hx1
  have hdro : droFeasible (Set.Ici (0 : ℝ)) P₁ (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc 0 1 := by
    ext x; rw [mem_droFeasible_iff]; simp only [Set.mem_Ici, Set.mem_Icc]
    refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, fun _ μ hμ ↦
        ⟨((Optimization.mem_momentAmbiguitySet_iff.mp hμ).2.2.1 ()).mul_const x,
          by rw [integral_mul_const]; nlinarith [(mem_discreteExampleAmbiguitySet_iff.mp hμ).2.2]⟩⟩⟩
    have h1 := (h () _ hdirac1).2; rw [integral_dirac] at h1; linarith
  refine ⟨hasdro, hdro, ?_⟩
  rw [table_discrete_example_ro, hasdro, Set.ssubset_iff_subset_ne]
  refine ⟨Set.Icc_subset_Icc_right (by norm_num), fun heq ↦ ?_⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := heq.symm ▸ ⟨zero_le_one, le_rfl⟩
  norm_num at h1

/-- Discrete example under `P₂` (`\label{tab:discrete_example}`): `RO = AS-DRO = [0, 1/3]`,
`DRO = [0, 1/2]`, and `AS-DRO ⊂ DRO` strictly. -/
theorem table_discrete_example_P2 :
    let P₂ : Unit → Set (Measure ℝ) := fun _ ↦ discreteExampleAmbiguitySet 2
    asDroFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc 0 (1 / 3) ∧
      droFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc 0 (1 / 2) ∧
      asDroFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) ⊂
        droFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) := by
  intro P₂
  let μhalf : Measure ℝ := MeasureTheory.finiteProbMeasure (![1, 3] : Fin 2 → ℝ) ![1 / 2, 1 / 2]
  have hμhalf_mem : μhalf ∈ discreteExampleAmbiguitySet 2 := by
    rw [discreteExampleAmbiguitySet_def, Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff
      (fun i ↦ by fin_cases i <;> simp) isWeightVec_half]
    intro _; simp [Fin.sum_univ_two]; norm_num
  have hasdro : asDroFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) =
      Set.Icc 0 (1 / 3) := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨hx0, hnull⟩ := mem_asDroFeasible_iff.mp hx; refine ⟨hx0, ?_⟩
      by_contra hgt; push Not at hgt
      exact not_finiteProbMeasure_two_zero_of_mem (a₀ := (1 : ℝ)) (a₁ := (3 : ℝ))
        (by change 1 < 3 * x; linarith) (hnull () μhalf hμhalf_mem)
    · rw [← table_discrete_example_ro]
      exact ro_subset_asDro fun _ μ hμ ↦ (mem_discreteExampleAmbiguitySet_iff.mp hμ).2.1
  have hdro : droFeasible (Set.Ici (0 : ℝ)) P₂ (fun _ a x ↦ a * x) (fun _ ↦ 1) =
      Set.Icc 0 (1 / 2) := by
    ext x; rw [mem_droFeasible_iff]; simp only [Set.mem_Ici, Set.mem_Icc]
    refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx12⟩ ↦ ⟨hx0, fun _ μ hμ ↦
      ⟨((Optimization.mem_momentAmbiguitySet_iff.mp hμ).2.2.1 ()).mul_const x,
        by rw [integral_mul_const]; nlinarith [(mem_discreteExampleAmbiguitySet_iff.mp hμ).2.2]⟩⟩⟩
    have h1 := (h () μhalf hμhalf_mem).2
    rw [MeasureTheory.integral_finiteProbMeasure _ isWeightVec_half.nonneg] at h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h1
    linarith
  refine ⟨hasdro, hdro, ?_⟩
  rw [hasdro, hdro, Set.ssubset_iff_subset_ne]
  refine ⟨Set.Icc_subset_Icc_right (by norm_num), fun heq ↦ ?_⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := heq.symm ▸ ⟨by norm_num, le_rfl⟩
  norm_num at h12

/-- Continuous Wasserstein ambiguity set with tail mass exclusion on `[2.8, 3]`
(`\label{tab:continuous_example}`): `1`-Wasserstein ball of radius `1 / 2` around `δ₂` on `[1, 3]`
intersected with `μ [14 / 5, 3] = 0`. -/
def continuousWassersteinAmbiguitySet : Set (Measure ℝ) :=
  {μ ∈ wassersteinBallAmbiguitySet (Set.Icc (1 : ℝ) 3) (Measure.dirac 2) (1 / 2) |
    μ (Set.Icc (14 / 5) 3) = 0}

/-- Definitional set equality for `continuousWassersteinAmbiguitySet`. -/
lemma continuousWassersteinAmbiguitySet_def :
    continuousWassersteinAmbiguitySet =
      {μ ∈ wassersteinBallAmbiguitySet (Set.Icc (1 : ℝ) 3) (Measure.dirac 2) (1 / 2) |
        μ (Set.Icc (14 / 5) 3) = 0} := rfl

@[simp, grind =] lemma mem_continuousWassersteinAmbiguitySet_iff {μ : Measure ℝ} :
    μ ∈ continuousWassersteinAmbiguitySet ↔
      IsProbabilityMeasure μ ∧ μ (Set.Icc (1 : ℝ) 3)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 μ (Measure.dirac 2) ≤ ENNReal.ofReal (1 / 2) ∧
        μ (Set.Icc (14 / 5) 3) = 0 := by
  rw [continuousWassersteinAmbiguitySet_def, Set.mem_ofPred_eq, mem_wassersteinBallAmbiguitySet_iff,
    and_assoc, and_assoc]

private lemma wasserstein_dirac_two_eq_ofReal_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (1 : ℝ) 3)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ (Measure.dirac 2) = ENNReal.ofReal (∫ a, |a - 2| ∂μ) := by
  have hint : Integrable (fun a : ℝ ↦ |a - 2|) μ :=
    Optimization.integrable_of_boundedOn_support hsupp
      (continuous_id.sub continuous_const).abs.aestronglyMeasurable (C := 1) fun a ha ↦ by
        rw [abs_abs]; exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hed : AEStronglyMeasurable (fun x : ℝ ↦ edist x 2) μ :=
    ((continuous_id.edist continuous_const : Continuous fun x : ℝ ↦ edist x 2)).aestronglyMeasurable
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 1 μ 2,
    eLpNorm_one_eq_lintegral_eNorm hed,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun a ↦ by simp [edist_dist, Real.dist_eq]

/-- Continuous example RO feasible set (`\label{tab:continuous_example}`): `[0, 1/3]`. -/
theorem table_continuous_example_ro :
    roFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ Set.Icc (1 : ℝ) 3) (fun _ a x ↦ a * x)
      (fun _ ↦ 1) = Set.Icc (0 : ℝ) (1 / 3) := by
  ext x; simp only [mem_roFeasible_iff, Set.mem_Ici, Set.mem_Icc]
  refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, by linarith [h () 3 ⟨by norm_num, le_rfl⟩]⟩,
    fun ⟨hx0, hx13⟩ ↦ ⟨hx0, fun _ a ha ↦ by nlinarith [ha.1, ha.2]⟩⟩

/-- Continuous Wasserstein example AS-DRO feasible set (`\label{tab:continuous_example}`):
`[0, 5 / 14] = [0, 1 / 2.8]`. -/
theorem table_continuous_example_asDro :
    asDroFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ continuousWassersteinAmbiguitySet)
      (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc (0 : ℝ) (5 / 14) := by
  ext x; rw [mem_asDroFeasible_iff]; simp only [Set.mem_Ici, Set.mem_Icc]
  refine ⟨fun ⟨hx0, hnull⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx514⟩ ↦ ⟨hx0, fun _ μ hμ ↦ ?_⟩⟩
  · by_contra hgt; push Not at hgt
    have hx_pos : 0 < x := lt_trans (by norm_num) hgt
    have hinv_lt : 1 / x < 14 / 5 := by rw [div_lt_div_iff₀ hx_pos (by norm_num)]; linarith
    have hmax_lt : max (2 : ℝ) (1 / x) < 14 / 5 := max_lt (by norm_num) hinv_lt
    let a₀ : ℝ := (max 2 (1 / x) + 14 / 5) / 2
    have ha₀_gt2 : 2 < a₀ := by dsimp [a₀]; linarith [le_max_left (2 : ℝ) (1 / x)]
    have ha₀_gt_inv : 1 / x < a₀ := by dsimp [a₀]; linarith [le_max_right (2 : ℝ) (1 / x)]
    have ha₀_lt28 : a₀ < 14 / 5 := by dsimp [a₀]; linarith
    have ha₀_viol : 1 < a₀ * x := by
      have := mul_lt_mul_of_pos_right ha₀_gt_inv hx_pos
      rwa [one_div_mul_cancel hx_pos.ne'] at this
    let μ₀ : Measure ℝ := MeasureTheory.finiteProbMeasure (![2, a₀] : Fin 2 → ℝ) ![1 / 2, 1 / 2]
    have hprob₀ : IsProbabilityMeasure μ₀ :=
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ isWeightVec_half
    have hsupp₀ : μ₀ (Set.Icc (1 : ℝ) 3)ᶜ = 0 :=
      MeasureTheory.finiteProbMeasure_compl_eq_zero (fun i ↦ by
        fin_cases i
        · norm_num
        · exact ⟨by simp; linarith, by simp; linarith⟩) _
    have hμ₀_mem : μ₀ ∈ continuousWassersteinAmbiguitySet := by
      rw [mem_continuousWassersteinAmbiguitySet_iff]; refine ⟨hprob₀, hsupp₀, ?_, ?_⟩
      · rw [wasserstein_dirac_two_eq_ofReal_integral hsupp₀]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [MeasureTheory.integral_finiteProbMeasure _ isWeightVec_half.nonneg]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          sub_self, abs_zero, mul_zero, zero_add]
        rw [abs_of_pos (sub_pos.mpr ha₀_gt2)]; linarith
      · rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Set.indicator_of_notMem (by intro h; linarith [h.1]),
          Set.indicator_of_notMem (by intro h; linarith [h.1])]
        simp
    exact not_finiteProbMeasure_two_zero_of_mem ha₀_viol (hnull () μ₀ hμ₀_mem)
  · obtain ⟨_, hsupp, _, hzero⟩ := mem_continuousWassersteinAmbiguitySet_iff.mp hμ
    have hsub : {a : ℝ | 1 < a * x} ⊆ (Set.Icc (1 : ℝ) 3)ᶜ ∪ Set.Icc (14 / 5) 3 := fun a ha ↦ by
      by_cases h13 : a ∈ Set.Icc (1 : ℝ) 3
      · refine Or.inr ⟨?_, h13.2⟩; change 1 < a * x at ha
        by_contra hlt; push Not at hlt; nlinarith [h13.1]
      · exact Or.inl h13
    exact measure_mono_null hsub (measure_union_null hsupp hzero)

/-- Continuous Wasserstein example DRO feasible set (`\label{tab:continuous_example}`):
`[0, 2 / 5] = [0, 1 / 2.5]`. -/
theorem table_continuous_example_dro :
    droFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ continuousWassersteinAmbiguitySet)
      (fun _ a x ↦ a * x) (fun _ ↦ 1) = Set.Icc (0 : ℝ) (2 / 5) := by
  ext x; rw [mem_droFeasible_iff]; simp only [Set.mem_Ici, Set.mem_Icc]
  refine ⟨fun ⟨hx0, h⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx25⟩ ↦ ⟨hx0, fun _ μ hμ ↦ ?_⟩⟩
  · have hdirac : Measure.dirac (5 / 2 : ℝ) ∈ continuousWassersteinAmbiguitySet := by
      rw [mem_continuousWassersteinAmbiguitySet_iff]
      refine ⟨inferInstance,
        by rw [Measure.dirac_apply, Set.indicator_of_notMem (by norm_num)],
        by rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
           norm_num,
        by rw [Measure.dirac_apply, Set.indicator_of_notMem (by norm_num)]⟩
    have h1 := (h () _ hdirac).2; rw [integral_dirac] at h1; linarith
  · obtain ⟨hprob, hsupp, hw_le, _⟩ := mem_continuousWassersteinAmbiguitySet_iff.mp hμ
    have : IsProbabilityMeasure μ := hprob
    have hid : Integrable (fun a : ℝ ↦ a) μ :=
      Optimization.integrable_of_boundedOn_support hsupp continuous_id.aestronglyMeasurable
        (C := 3) fun a ha ↦ abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
    rw [wasserstein_dirac_two_eq_ofReal_integral hsupp,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hw_le
    have h1 : ∫ a, (a - 2) ∂μ ≤ ∫ a, |a - 2| ∂μ :=
      integral_mono (hid.sub (integrable_const 2)) (hid.sub (integrable_const 2)).abs
        fun a ↦ le_abs_self (a - 2)
    rw [integral_sub hid (integrable_const 2), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h1
    exact ⟨hid.mul_const x, by rw [integral_mul_const]; nlinarith⟩

/-- Simultaneous strict inclusions (`\label{tab:continuous_example}`): `RO ⊂ AS-DRO ⊂ DRO`. -/
theorem table_continuous_example_strict_inclusions :
    let P : Unit → Set (Measure ℝ) := fun _ ↦ continuousWassersteinAmbiguitySet
    roFeasible (Set.Ici (0 : ℝ)) (fun _ : Unit ↦ Set.Icc (1 : ℝ) 3) (fun _ a x ↦ a * x)
        (fun _ ↦ 1) ⊂ asDroFeasible (Set.Ici (0 : ℝ)) P (fun _ a x ↦ a * x) (fun _ ↦ 1) ∧
      asDroFeasible (Set.Ici (0 : ℝ)) P (fun _ a x ↦ a * x) (fun _ ↦ 1) ⊂
        droFeasible (Set.Ici (0 : ℝ)) P (fun _ a x ↦ a * x) (fun _ ↦ 1) := by
  intro P
  rw [table_continuous_example_ro, table_continuous_example_asDro, table_continuous_example_dro,
    Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne]
  refine ⟨⟨Set.Icc_subset_Icc_right (by norm_num), fun h ↦ ?_⟩,
    ⟨Set.Icc_subset_Icc_right (by norm_num), fun h ↦ ?_⟩⟩
  · have hmem : (5 / 14 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := h.symm ▸ ⟨by norm_num, le_rfl⟩
    norm_num at hmem
  · have hmem : (2 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) (5 / 14) := h.symm ▸ ⟨by norm_num, le_rfl⟩
    norm_num at hmem

end SeparationExamples

/-! ### 5. Conic Dual Reformulation for Linear AS-DRO -/

section ASDROConicDual

section DualDef
variable {E 𝔪 : Type*} {F ι : 𝔪 → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]
  [∀ m, CompleteSpace (F m)] [∀ m, Fintype (ι m)]

/-- Feasible set of the conic AS-DRO dual reformulation (`\label{AS-dro-dual}`) in
`(x, α, β, p₁, p₂)`. -/
def asDroDualFeasible (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m)) (D : ∀ m, E →L[ℝ] F m)
    (d : ∀ m, F m) (e : ∀ m, ι m → E) (γ : ∀ m, ι m → ℝ) (b : 𝔪 → ℝ) :
    Set (E × (𝔪 → ℝ) × (∀ m, ι m → ℝ) × (∀ m, F m) × (∀ m, F m)) :=
  {z | z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2.1 m t) ∧
    z.2.2.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
    z.2.2.2.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
    (∑ t, z.2.2.1 m t * γ m t) + z.2.1 m ≤ 0 ∧ inner ℝ (z.2.2.2.1 m) (d m) - b m ≤ z.2.1 m ∧
    (D m).adjoint (z.2.2.2.1 m) = z.1 - ∑ t, z.2.2.1 m t • e m t ∧
    inner ℝ (z.2.2.2.2 m) (d m) ≤ z.2.1 m ∧
    (D m).adjoint (z.2.2.2.2 m) = -(∑ t, z.2.2.1 m t • e m t)}

/-- Definitional set equality for `asDroDualFeasible`. -/
lemma asDroDualFeasible_def (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m)) (D : ∀ m, E →L[ℝ] F m)
    (d : ∀ m, F m) (e : ∀ m, ι m → E) (γ : ∀ m, ι m → ℝ) (b : 𝔪 → ℝ) :
    asDroDualFeasible 𝒳 K D d e γ b =
      {z | z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2.1 m t) ∧
        z.2.2.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        z.2.2.2.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (∑ t, z.2.2.1 m t * γ m t) + z.2.1 m ≤ 0 ∧ inner ℝ (z.2.2.2.1 m) (d m) - b m ≤ z.2.1 m ∧
        (D m).adjoint (z.2.2.2.1 m) = z.1 - ∑ t, z.2.2.1 m t • e m t ∧
        inner ℝ (z.2.2.2.2 m) (d m) ≤ z.2.1 m ∧
        (D m).adjoint (z.2.2.2.2 m) = -(∑ t, z.2.2.1 m t • e m t)} := rfl

@[simp, grind =] lemma mem_asDroDualFeasible_iff {𝒳 : Set E} {K : ∀ m, ProperCone ℝ (F m)}
    {D : ∀ m, E →L[ℝ] F m} {d : ∀ m, F m} {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ} {b : 𝔪 → ℝ}
    {z : E × (𝔪 → ℝ) × (∀ m, ι m → ℝ) × (∀ m, F m) × (∀ m, F m)} :
    z ∈ asDroDualFeasible 𝒳 K D d e γ b ↔
      z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2.1 m t) ∧
        z.2.2.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        z.2.2.2.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (∑ t, z.2.2.1 m t * γ m t) + z.2.1 m ≤ 0 ∧ inner ℝ (z.2.2.2.1 m) (d m) - b m ≤ z.2.1 m ∧
        (D m).adjoint (z.2.2.2.1 m) = z.1 - ∑ t, z.2.2.1 m t • e m t ∧
        inner ℝ (z.2.2.2.2 m) (d m) ≤ z.2.1 m ∧
        (D m).adjoint (z.2.2.2.2 m) = -(∑ t, z.2.2.1 m t • e m t) := .rfl
end DualDef

private lemma inner_sub_sum_smul_as {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (a x : E) (β : ι → ℝ) (e : ι → E) :
    inner ℝ a (x - ∑ t, β t • e t) = inner ℝ a x - ∑ t, β t * inner ℝ (e t) a := by
  rw [inner_sub_right, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, real_inner_comm a (e t)]

private lemma inner_neg_sum_smul_as {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (a : E) (β : ι → ℝ) (e : ι → E) :
    inner ℝ a (-(∑ t, β t • e t)) = -(∑ t, β t * inner ℝ (e t) a) := by
  rw [inner_neg_right, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, real_inner_comm a (e t)]

section DualRow
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype ι]

/-- **Rowwise conic AS-DRO dual equivalence under integrability** (`\label{AS-dro-dual}`):
under conic Slater, moment Slater, and integrability of `a ↦ inner ℝ a x`, almost-sure feasibility
over the conic moment ambiguity set is equivalent to existence of dual certificates
`(α, β, p₁, p₂)` splitting `[inner ℝ a x - b]_+` across both branches. -/
theorem as_dro_dual_row_iff_of_integrable [MeasurableSingletonClass E] {K : ProperCone ℝ F}
    {D : E →L[ℝ] F} {d : F} {e : ι → E} {γ : ι → ℝ}
    (hConicSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F))
    (hMomSlater : ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ μ₀)
    {x : E} (hf : ∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
      (fun t a ↦ inner ℝ (e t) a) γ, Integrable (fun a ↦ inner ℝ a x) μ) (b : ℝ) :
    (∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
        (fun t a ↦ inner ℝ (e t) a) γ, μ {a | b < inner ℝ a x} = 0) ↔
      ∃ (α : ℝ) (β : ι → ℝ) (p₁ p₂ : F), (∀ t, 0 ≤ β t) ∧
        p₁ ∈ ProperCone.innerDual (K : Set F) ∧ p₂ ∈ ProperCone.innerDual (K : Set F) ∧
        (∑ t, β t * γ t) + α ≤ 0 ∧ inner ℝ p₁ d - b ≤ α ∧
        D.adjoint p₁ = x - ∑ t, β t • e t ∧ inner ℝ p₂ d ≤ α ∧
        D.adjoint p₂ = -(∑ t, β t • e t) := by
  let 𝒜 : Set E := conicUncertaintySet K D d
  let g : ι → E → ℝ := fun t a ↦ inner ℝ (e t) a
  let P : Set (Measure E) := Optimization.momentAmbiguitySet 𝒜 g γ
  let tfn : E → ℝ := fun a ↦ violationSlack (fun a x ↦ inner ℝ a x) b a x
  have ht_int : ∀ μ ∈ P, Integrable tfn μ := fun μ hμ ↦ by
    have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
    exact integrable_violationSlack (hf μ hμ)
  have hrow_iff : (∀ μ ∈ P, μ {a | b < inner ℝ a x} = 0) ↔ ∀ μ ∈ P, ∫ a, tfn a ∂μ ≤ 0 :=
    forall₂_congr fun μ hμ ↦ by
      have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
      exact (row_asDro_iff_integral_violationSlack_le_zero (hf μ hμ)).trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨ht_int μ hμ, h⟩⟩
  rw [hrow_iff]; obtain ⟨μ₀, hμ₀⟩ := hMomSlater
  refine ⟨fun hrow ↦ ?_, fun ⟨α, β, p₁, p₂, hβ, hp₁K, hp₂K, hsum, hp₁d, hp₁adj, hp₂d, hp₂adj⟩
      μ hμ ↦ ?_⟩
  · have hbdd_P : BddAbove ((fun μ ↦ ∫ a, tfn a ∂μ) '' P) := ⟨0, forall_mem_image.mpr hrow⟩
    have hsSup_le : sSup ((fun μ ↦ ∫ a, tfn a ∂μ) '' P) ≤ 0 :=
      csSup_le ⟨_, ⟨μ₀, hμ₀.mem_momentAmbiguitySet, rfl⟩⟩ (forall_mem_image.mpr hrow)
    obtain ⟨β, hβ, hbdd_S, hdual_eq⟩ :=
      Optimization.exists_momentDualObj_eq_sSup_integral_of_slater hμ₀ ht_int hbdd_P
    let α : ℝ := sSup ((fun a ↦ tfn a - ∑ t, β t * g t a) '' 𝒜)
    have hsum_α_le : (∑ t, β t * γ t) + α ≤ 0 := by
      have h1 := hdual_eq.trans_le hsSup_le; rwa [Optimization.momentDualObj_apply] at h1
    obtain ⟨p₁, hp₁K, hp₁adj, hp₁d⟩ :=
      (linear_robust_row_iff hConicSlater (x - ∑ t, β t • e t) (α + b)).mp fun a ha ↦ by
        have hle : max (inner ℝ a x - b) 0 - ∑ t, β t * inner ℝ (e t) a ≤ α :=
          le_csSup hbdd_S ⟨a, ha, rfl⟩
        rw [inner_sub_sum_smul_as]; linarith [le_max_left (inner ℝ a x - b) (0 : ℝ)]
    obtain ⟨p₂, hp₂K, hp₂adj, hp₂d⟩ :=
      (linear_robust_row_iff hConicSlater (-(∑ t, β t • e t)) α).mp fun a ha ↦ by
        have hle : max (inner ℝ a x - b) 0 - ∑ t, β t * inner ℝ (e t) a ≤ α :=
          le_csSup hbdd_S ⟨a, ha, rfl⟩
        rw [inner_neg_sum_smul_as]; linarith [le_max_right (inner ℝ a x - b) (0 : ℝ)]
    exact ⟨α, β, p₁, p₂, hβ, hp₁K, hp₂K, hsum_α_le, by linarith, hp₁adj, hp₂d, hp₂adj⟩
  · obtain ⟨a₀, ha₀⟩ := hConicSlater
    have h1 := (linear_robust_row_iff ⟨a₀, ha₀⟩ (x - ∑ t, β t • e t) (α + b)).mpr
      ⟨p₁, hp₁K, hp₁adj, by linarith⟩
    have h2 := (linear_robust_row_iff ⟨a₀, ha₀⟩ (-(∑ t, β t • e t)) α).mpr
      ⟨p₂, hp₂K, hp₂adj, hp₂d⟩
    have hpoint : ∀ a ∈ 𝒜, tfn a - ∑ t, β t * g t a ≤ α := fun a ha ↦ by
      have ha1 := h1 a ha; rw [inner_sub_sum_smul_as] at ha1
      have ha2 := h2 a ha; rw [inner_neg_sum_smul_as] at ha2
      have hmax : max (inner ℝ a x - b) 0 ≤ α + ∑ t, β t * inner ℝ (e t) a :=
        max_le (by linarith) (by linarith)
      dsimp only [tfn, violationSlack, g]; linarith
    have hbdd_S : BddAbove ((fun a ↦ tfn a - ∑ t, β t * g t a) '' 𝒜) :=
      ⟨α, forall_mem_image.mpr hpoint⟩
    have hsSup_le : sSup ((fun a ↦ tfn a - ∑ t, β t * g t a) '' 𝒜) ≤ α :=
      csSup_le ⟨_, ⟨a₀, mem_conicUncertaintySet_iff.mpr (interior_subset ha₀), rfl⟩⟩
        (forall_mem_image.mpr hpoint)
    exact (Optimization.integral_le_momentDualObj hμ (ht_int μ hμ) hβ hbdd_S).trans
      ((Optimization.momentDualObj_apply _ _ _ _ _).trans_le (by linarith))

/-- **Rowwise conic AS-DRO dual equivalence under controlled growth** (`\label{AS-dro-dual}`). -/
theorem as_dro_dual_row_iff [BorelSpace E] {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F}
    {e : ι → E} {γ : ι → ℝ} (hConicSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F))
    (hMomSlater : ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ μ₀)
    {x : E} (hGrowth : ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet K D d,
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e t) a|) (b : ℝ) :
    (∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
        (fun t a ↦ inner ℝ (e t) a) γ, μ {a | b < inner ℝ a x} = 0) ↔
      ∃ (α : ℝ) (β : ι → ℝ) (p₁ p₂ : F), (∀ t, 0 ≤ β t) ∧
        p₁ ∈ ProperCone.innerDual (K : Set F) ∧ p₂ ∈ ProperCone.innerDual (K : Set F) ∧
        (∑ t, β t * γ t) + α ≤ 0 ∧ inner ℝ p₁ d - b ≤ α ∧
        D.adjoint p₁ = x - ∑ t, β t • e t ∧ inner ℝ p₂ d ≤ α ∧
        D.adjoint p₂ = -(∑ t, β t • e t) := by
  obtain ⟨_, _, _, hbound⟩ := hGrowth
  exact as_dro_dual_row_iff_of_integrable hConicSlater hMomSlater
    (fun _ hμ ↦ Optimization.integrable_of_abs_le_add_sum (isClosed_conicUncertaintySet K D d)
      (continuous_id.inner continuous_const).continuousOn.upperSemicontinuousOn hbound hμ) b
end DualRow

section DualFull
variable {E 𝔪 : Type*} {F ι : 𝔪 → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [∀ m, NormedAddCommGroup (F m)]
  [∀ m, InnerProductSpace ℝ (F m)] [∀ m, FiniteDimensional ℝ (F m)] [∀ m, Fintype (ι m)]

/-- **Conic AS-DRO dual feasibility equivalence** (`\label{AS-dro-dual}`): under conic Slater,
strict moment feasibility, and controlled growth, primal AS-DRO feasibility equals existence of
a conic dual certificate `(α, β, p₁, p₂)` in `asDroDualFeasible`. -/
theorem as_dro_dual_iff {𝒳 : Set E} {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m}
    {d : ∀ m, F m} {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ}
    (hConicSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m)))
    (hMomSlater : ∀ m, ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m) μ₀)
    (hGrowth : ∀ m, ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι m → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e m t) a|) (b : 𝔪 → ℝ) (x : E) :
    x ∈ asDroFeasible 𝒳 (fun m ↦ Optimization.momentAmbiguitySet
          (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
        (fun _ a x ↦ inner ℝ a x) b ↔
      ∃ (α : 𝔪 → ℝ) (β : ∀ m, ι m → ℝ) (p₁ p₂ : ∀ m, F m),
        (x, α, β, p₁, p₂) ∈ asDroDualFeasible 𝒳 K D d e γ b := by
  rw [mem_asDroFeasible_iff]
  refine ⟨fun ⟨hx, hrows⟩ ↦ ?_, fun ⟨α, β, p₁, p₂, hfeas⟩ ↦ ?_⟩
  · choose α β p₁ p₂ hcert using fun m ↦
      (as_dro_dual_row_iff (hConicSlater m) (hMomSlater m) (hGrowth m x hx) (b m)).mp (hrows m)
    exact ⟨α, β, p₁, p₂, mem_asDroDualFeasible_iff.mpr ⟨hx, hcert⟩⟩
  · obtain ⟨hx, hcert⟩ := mem_asDroDualFeasible_iff.mp hfeas
    exact ⟨hx, fun m ↦ (as_dro_dual_row_iff (hConicSlater m) (hMomSlater m)
      (hGrowth m x hx) (b m)).mpr ⟨α m, β m, p₁ m, p₂ m, hcert m⟩⟩

/-- **Conic AS-DRO optimal value equality** (`\label{AS-dro-dual}`): the primal `asDroOptVal` in
`EReal` coincides with the infimum over `asDroDualFeasible`. -/
theorem as_dro_dual_optVal_eq (𝒳 : Set E) {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m}
    {d : ∀ m, F m} {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ}
    (hConicSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m)))
    (hMomSlater : ∀ m, ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m) μ₀)
    (hGrowth : ∀ m, ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι m → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e m t) a|) (b : 𝔪 → ℝ) (c : E) :
    asDroOptVal 𝒳 (fun m ↦ Optimization.momentAmbiguitySet
          (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
        (fun _ a x ↦ inner ℝ a x) b c =
      sInf ((fun z : E × (𝔪 → ℝ) × (∀ m, ι m → ℝ) × (∀ m, F m) × (∀ m, F m) ↦
        (inner ℝ c z.1 : EReal)) '' asDroDualFeasible 𝒳 K D d e γ b) := by
  rw [asDroOptVal_apply]; congr 1; ext v; simp only [Set.mem_image, Prod.exists]
  exact ⟨fun ⟨x, hx, hv⟩ ↦
      let ⟨α, β, p₁, p₂, hf⟩ := (as_dro_dual_iff hConicSlater hMomSlater hGrowth b x).mp hx
      ⟨x, α, β, p₁, p₂, hf, hv⟩,
    fun ⟨x, α, β, p₁, p₂, hf, hv⟩ ↦
      ⟨x, (as_dro_dual_iff hConicSlater hMomSlater hGrowth b x).mpr ⟨α, β, p₁, p₂, hf⟩, hv⟩⟩
end DualFull

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating
`as_dro_dual_iff` on `[0, 2]²` with `𝔼[a₁ + a₂] ≤ 3`: `x = (2, 1)` is AS-DRO feasible at `b = 6`
via dual certificate `(α, β, p₁, p₂)` and AS-DRO infeasible at `b = 5` (contrasting with DRO
feasibility at `b = 5` in `linear_dro_coupled_witness_finTwo`). -/
theorem as_dro_dual_witness_finTwo :
    let K : Fin 1 → ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) :=
      fun _ ↦ ProperCone.nonnegOrthant (Fin 4)
    let D : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun _ ↦ planarBoxMap
    let d : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 2, 2]
    let e : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 1]
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let α : Fin 1 → ℝ := fun _ ↦ 0
    let β : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let p₁ : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 2, 1]
    let p₂ : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 0, 0]
    (d 0 - D 0 !₂[1, 1] ∈ interior (K 0 : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      Optimization.IsMomentSlaterPoint (conicUncertaintySet (K 0) (D 0) (d 0))
        (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) (Measure.dirac !₂[1, 1]) ∧
      (x, α, β, p₁, p₂) ∈ asDroDualFeasible Set.univ K D d e γ (fun _ ↦ 6) ∧
      x ∈ asDroFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
            (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
          (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 6) ∧
      x ∉ asDroFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
            (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
          (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 5) := by
  intro K D d e γ x α β p₁ p₂
  obtain ⟨hslater_conic, hslater_mom, hreg, _, _, _⟩ := linear_dro_coupled_witness_finTwo
  have ha11_mem : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ conicUncertaintySet (K 0) (D 0) (d 0) :=
    mem_conicUncertaintySet_iff.mpr (interior_subset hslater_conic)
  have hgrowth : ∀ m : Fin 1, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ (β₀ : ℝ) (βg : Fin 1 → ℝ), (∀ t, 0 ≤ βg t) ∧
        ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
          |inner ℝ a y| ≤ β₀ + ∑ t, βg t * |inner ℝ (e m t) a| := fun m y hy ↦ by
    fin_cases m; exact (isMomentRegular_iff.mp hreg).2.2.2.2.2 y hy
  have hdual_mem : (x, α, β, p₁, p₂) ∈ asDroDualFeasible Set.univ K D d e γ (fun _ ↦ 6) := by
    rw [mem_asDroDualFeasible_iff]; refine ⟨trivial, fun m ↦ ?_⟩; fin_cases m
    refine ⟨fun _ ↦ le_rfl, ?_, ?_, by simp [β, α], ?_, ?_, ?_, ?_⟩
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 4)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [p₁]
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 4)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [p₂]
    · rw [PiLp.inner_apply, Fin.sum_univ_four]; norm_num [p₁, d, α]
    · refine ext_inner_left ℝ fun a ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_four,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [D, p₁, x, β]
    · rw [PiLp.inner_apply, Fin.sum_univ_four]; norm_num [p₂, d, α]
    · refine ext_inner_left ℝ fun a ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_four]
      simp [D, p₂, β]
  have hx_feas := (as_dro_dual_iff (fun m ↦ by fin_cases m; exact ⟨!₂[1, 1], hslater_conic⟩)
    (fun m ↦ by fin_cases m; exact ⟨Measure.dirac !₂[1, 1], hslater_mom⟩)
    hgrowth (fun _ ↦ 6) x).mpr ⟨α, β, p₁, p₂, hdual_mem⟩
  have hx_not_5 : x ∉ asDroFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
        (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
      (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 5) := by
    intro h5
    have ha22 : (!₂[2, 2] : EuclideanSpace ℝ (Fin 2)) ∈ conicUncertaintySet (K 0) (D 0) (d 0) := by
      rw [mem_conicUncertaintySet_iff, ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [d, D]
    have hμ_mem : MeasureTheory.finiteProbMeasure
        (![!₂[1, 1], !₂[2, 2]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ![1 / 2, 1 / 2] ∈
        Optimization.momentAmbiguitySet (conicUncertaintySet (K 0) (D 0) (d 0))
          (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) := by
      rw [Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff
        (fun i ↦ by fin_cases i; exacts [ha11_mem, ha22]) isWeightVec_half]
      intro t; fin_cases t; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [e, γ]
    have hviol : (5 : ℝ) < inner ℝ (!₂[2, 2] : EuclideanSpace ℝ (Fin 2)) x := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x]
    exact not_finiteProbMeasure_two_zero_of_mem hviol ((mem_asDroFeasible_iff.mp h5).2 0 _ hμ_mem)
  exact ⟨hslater_conic, hslater_mom, hdual_mem, hx_feas, hx_not_5⟩

end ASDROConicDual

/-! ### 6. BiCS Primal Decomposition for AS-DRO -/

section ASDROBiCS

section MasterProblem
variable {X Ξ 𝔪 : Type*} {κ : 𝔪 → Type*} [MeasurableSpace Ξ] [∀ m, Fintype (κ m)]

/-- Master-problem feasible set for AS-DRO (`MP-ASDRO`, `\eqref{eq:ASDRO-master-refined}`):
decisions `x ∈ 𝒳` satisfying `∑ k, w k * violationSlack (f m) (b m) (aHat m k) x ≤ 0` for every
admissible probability weight vector `w` supported on the finite scenario collection `aHat m`. -/
def mpAsDroFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (aHat : ∀ m, κ m → Ξ)
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ m, ∀ w : κ m → ℝ, MeasureTheory.IsWeightVec w →
    MeasureTheory.finiteProbMeasure (aHat m) w ∈ P m →
      ∑ k, w k * violationSlack (f m) (b m) (aHat m k) x ≤ 0}

/-- Definitional set equality for `mpAsDroFeasible`. -/
lemma mpAsDroFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (aHat : ∀ m, κ m → Ξ)
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    mpAsDroFeasible 𝒳 P aHat f b =
      {x ∈ 𝒳 | ∀ m, ∀ w : κ m → ℝ, MeasureTheory.IsWeightVec w →
        MeasureTheory.finiteProbMeasure (aHat m) w ∈ P m →
          ∑ k, w k * violationSlack (f m) (b m) (aHat m k) x ≤ 0} := rfl

@[simp, grind =] lemma mem_mpAsDroFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {aHat : ∀ m, κ m → Ξ} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ mpAsDroFeasible 𝒳 P aHat f b ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ w : κ m → ℝ, MeasureTheory.IsWeightVec w →
        MeasureTheory.finiteProbMeasure (aHat m) w ∈ P m →
          ∑ k, w k * violationSlack (f m) (b m) (aHat m k) x ≤ 0 := .rfl

/-- `MP-ASDRO` is a valid relaxation of AS-DRO (`\eqref{eq:ASDRO-master-refined}`): every AS-DRO
feasible decision is feasible for `mpAsDroFeasible` for any finite scenario family `aHat`. -/
theorem asDroFeasible_subset_mpAsDroFeasible [MeasurableSingletonClass Ξ] {𝒳 : Set X}
    {P : 𝔪 → Set (Measure Ξ)} (aHat : ∀ m, κ m → Ξ) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} :
    asDroFeasible 𝒳 P f b ⊆ mpAsDroFeasible 𝒳 P aHat f b := by
  intro x hx; obtain ⟨hx𝒳, hnull⟩ := mem_asDroFeasible_iff.mp hx
  refine mem_mpAsDroFeasible_iff.mpr ⟨hx𝒳, fun m w hw hmem ↦ (Finset.sum_eq_zero fun k _ ↦ ?_).le⟩
  by_cases hviol : b m < f m (aHat m k) x
  · have hle0 : ENNReal.ofReal (w k) ≤
        MeasureTheory.finiteProbMeasure (aHat m) w {a | b m < f m a x} := by
      rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      calc ENNReal.ofReal (w k)
          = ENNReal.ofReal (w k) * ({a | b m < f m a x} : Set Ξ).indicator 1 (aHat m k) := by
            rw [Set.indicator_of_mem hviol, Pi.one_apply, mul_one]
        _ ≤ ∑ j, ENNReal.ofReal (w j) * ({a | b m < f m a x} : Set Ξ).indicator 1 (aHat m j) :=
            Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (w j) *
              ({a | b m < f m a x} : Set Ξ).indicator 1 (aHat m j))
              (fun _ _ ↦ bot_le) (Finset.mem_univ k)
    rw [hnull m _ hmem] at hle0
    have hwk0 : w k = 0 := by
      have h0 := le_antisymm hle0 bot_le
      rwa [ENNReal.ofReal_eq_zero, le_iff_lt_or_eq, or_iff_right (not_lt.mpr (hw.nonneg k))] at h0
    rw [hwk0, zero_mul]
  · push Not at hviol
    rw [(violationSlack_eq_zero_iff (f m) (b m) (aHat m k) x).mpr hviol, mul_zero]
end MasterProblem

section SubproblemO1
variable {Ξ ι : Type*} [Fintype ι]

/-- Feasible set of the finite-support AS-DRO subproblem `SP-O1-ASDRO`
(`\eqref{SP-bilinear-ASDRO-all}`) on `Fintype.card ι + 1` support slots. -/
def spO1AsDroFeasible (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) :
    Set ((Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ)) :=
  {p | (∀ k, p.1 k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec p.2 ∧ ∀ t, ∑ k, p.2 k * g t (p.1 k) ≤ γ t}

/-- Definitional set equality for `spO1AsDroFeasible`. -/
lemma spO1AsDroFeasible_def (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) :
    spO1AsDroFeasible 𝒜 g γ =
      {p | (∀ k, p.1 k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec p.2 ∧
        ∀ t, ∑ k, p.2 k * g t (p.1 k) ≤ γ t} := rfl

@[simp, grind =] lemma mem_spO1AsDroFeasible_iff {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {p : (Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ)} :
    p ∈ spO1AsDroFeasible 𝒜 g γ ↔
      (∀ k, p.1 k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec p.2 ∧ ∀ t, ∑ k, p.2 k * g t (p.1 k) ≤ γ t := .rfl

variable {X : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

/-- **Finite-support `EReal` subproblem identity for `SP-O1-ASDRO`**
(`\eqref{SP-bilinear-ASDRO-all}`): the worst-case expected violation slack over the full moment
ambiguity set equals the supremum over `Fintype.card ι + 1`-point distributions. -/
theorem spO1AsDro_iSup_eq_worstCase {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ}
    {b : ℝ} {x : X}
    (hf : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun a ↦ f a x) μ) :
    (⨆ p : spO1AsDroFeasible 𝒜 g γ,
        ((∑ k, p.1.2 k * violationSlack f b (p.1.1 k) x : ℝ) : EReal)) =
      ⨆ μ : Optimization.momentAmbiguitySet 𝒜 g γ,
        ((∫ a, violationSlack f b a x ∂μ.1 : ℝ) : EReal) := by
  have h := Optimization.finiteSupport_iSup_eq_momentAmbiguitySet
    (f := fun a ↦ violationSlack f b a x) fun μ hμ ↦ by
      have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
      exact integrable_violationSlack (hf μ hμ)
  rw [← h]
  exact le_antisymm
    (iSup_le fun p ↦ le_iSup (fun q : {p : (Fin (Fintype.card ι + 1) → Ξ) ×
      (Fin (Fintype.card ι + 1) → ℝ) // (∀ k, p.1 k ∈ 𝒜) ∧ MeasureTheory.IsWeightVec p.2 ∧
      ∀ t, ∑ k, p.2 k * g t (p.1 k) ≤ γ t} ↦
      ((∑ k, q.1.2 k * violationSlack f b (q.1.1 k) x : ℝ) : EReal))
      ⟨p.1, mem_spO1AsDroFeasible_iff.mp p.2⟩)
    (iSup_le fun p ↦ le_iSup (fun q : spO1AsDroFeasible 𝒜 g γ ↦
      ((∑ k, q.1.2 k * violationSlack f b (q.1.1 k) x : ℝ) : EReal))
      ⟨p.1, mem_spO1AsDroFeasible_iff.mpr p.2⟩)

/-- **Finite-support real subproblem identity for `SP-O1-ASDRO`**
(`\eqref{SP-bilinear-ASDRO-all}`): when the expected violation slack is bounded above on the moment
ambiguity set, its worst-case supremum equals the `Fintype.card ι + 1`-point supremum. -/
theorem spO1AsDro_eq_worstCase {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ} {b : ℝ}
    {x : X} (hf : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun a ↦ f a x) μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, violationSlack f b a x ∂μ) ''
      Optimization.momentAmbiguitySet 𝒜 g γ)) :
    sSup ((fun μ ↦ ∫ a, violationSlack f b a x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) =
      sSup ((fun p : (Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ) ↦
        ∑ k, p.2 k * violationSlack f b (p.1 k) x) '' spO1AsDroFeasible 𝒜 g γ) :=
  Optimization.sSup_integral_momentAmbiguitySet_eq_finiteSupport (fun μ hμ ↦ by
    have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
    exact integrable_violationSlack (hf μ hμ)) hbdd

/-- **Exact zero-target Oracle 1 characterization for AS-DRO** (`\eqref{SP-bilinear-ASDRO-all}`):
a candidate decision `x` satisfies the rowwise AS-DRO constraint over `momentAmbiguitySet 𝒜 g γ`
if and only if every `Fintype.card ι + 1`-point `SP-O1-ASDRO` solution has expected violation
slack at most `0`. -/
theorem asDro_row_iff_spO1AsDro_le_zero {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ}
    {b : ℝ} {x : X}
    (hf : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun a ↦ f a x) μ) :
    (∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, μ {a | b < f a x} = 0) ↔
      ∀ p ∈ spO1AsDroFeasible 𝒜 g γ, ∑ k, p.2 k * violationSlack f b (p.1 k) x ≤ 0 := by
  constructor
  · rintro hrow ⟨a, w⟩ ⟨ha, hw, hmom⟩
    have hμ : MeasureTheory.finiteProbMeasure a w ∈ Optimization.momentAmbiguitySet 𝒜 g γ :=
      (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mpr hmom
    have : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure a w) :=
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure a hw
    have hle := ((row_asDro_iff_integral_violationSlack_le_zero (hf _ hμ)).mp (hrow _ hμ)).2
    rw [MeasureTheory.integral_finiteProbMeasure a hw.nonneg] at hle
    simpa [smul_eq_mul] using hle
  · intro hsp μ hμ
    have : IsProbabilityMeasure μ := (Optimization.mem_momentAmbiguitySet_iff.mp hμ).1
    have hv_int : Integrable (fun a ↦ violationSlack f b a x) μ :=
      integrable_violationSlack (hf μ hμ)
    obtain ⟨a, w, ha, hw, hmem, hle⟩ :=
      Optimization.exists_finiteSupport_momentAmbiguitySet_le hμ hv_int
    have hmom := (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hw).mp hmem
    exact (row_asDro_iff_integral_violationSlack_le_zero (hf μ hμ)).mpr
      ⟨hv_int, hle.trans (hsp (a, w) ⟨ha, hw, hmom⟩)⟩
end SubproblemO1

end ASDROBiCS

end Papers.arxiv_2608_04123
