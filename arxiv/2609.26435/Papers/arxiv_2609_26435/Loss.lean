module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2609_26435.Defs

import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Drifting Loss Formulations and Block-Triangular Conditional Reduction

Vanilla drifting updates and losses for marginal distributions, together with the projected joint
drifting loss, its reduction to the conditional drift loss under the block-triangular
parametrization, and the time-averaged projected drifting loss for `arXiv:2609.26435v1`.

## Main declarations

- `Papers.arxiv_2609_26435.vanillaDriftUpdate`,
  `Papers.arxiv_2609_26435.vanillaDriftUpdate_zero_eq_id`,
  `Papers.arxiv_2609_26435.map_vanillaDriftUpdate_eq_self`,
  `Papers.arxiv_2609_26435.map_map_vanillaDriftUpdate`: discrete drifting transport map
  `T_{h, V}(x) = x + h • V(x)`, fixed-point invariance when `V = 0`, and pushforward
  composition law.
- `Papers.arxiv_2609_26435.vanillaDriftLoss`,
  `Papers.arxiv_2609_26435.vanillaDriftLoss_nonneg`,
  `Papers.arxiv_2609_26435.vanillaDriftLoss_eq_zero_of_eq`,
  `Papers.arxiv_2609_26435.vanillaDriftLoss_eq_zero_iff`: vanilla drifting least-squares
  objective and its nonnegativity and zero-loss characterization.
- `Papers.arxiv_2609_26435.projectedJointLoss`,
  `Papers.arxiv_2609_26435.conditionalDriftLoss`,
  `Papers.arxiv_2609_26435.transportedTarget_blockTriangular`,
  `Papers.arxiv_2609_26435.norm_blockTriangularMap_sub_transportedTarget_sq`,
  `Papers.arxiv_2609_26435.projectedJointLoss_eq_conditionalDriftLoss`,
  `Papers.arxiv_2609_26435.projectedJointLoss_eq_vanillaDriftLoss`: per-step projected joint
  loss, pointwise block-triangular target decomposition, and exact reduction to the conditional
  drift loss.
- `Papers.arxiv_2609_26435.timeAveragedProjectedLoss`,
  `Papers.arxiv_2609_26435.timeAveragedProjectedLoss_eq_sum`,
  `Papers.arxiv_2609_26435.timeAveragedProjectedLoss_eq_conditional`,
  `Papers.arxiv_2609_26435.timeAveragedProjectedLoss_nonneg`,
  `Papers.arxiv_2609_26435.timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero`: time-averaged
  projected drifting objective over `{0, ..., T - 1}`, finite-sum formula, conditional form,
  nonnegativity, and zero loss when the projected drifting field vanishes.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`):
  - Section 2.3: `vanillaDriftUpdate`, `vanillaDriftLoss`,
    `vanillaDriftUpdate_zero_eq_id`, `map_vanillaDriftUpdate_eq_self`, `map_map_vanillaDriftUpdate`,
    `vanillaDriftLoss_nonneg`, `vanillaDriftLoss_eq_zero_of_eq`, `vanillaDriftLoss_eq_zero_iff`.
  - Section 3.4: `projectedJointLoss`,
    `conditionalDriftLoss`, `transportedTarget_blockTriangular`,
    `norm_blockTriangularMap_sub_transportedTarget_sq`,
    `projectedJointLoss_eq_conditionalDriftLoss`, `projectedJointLoss_eq_vanillaDriftLoss`,
    `timeAveragedProjectedLoss`, `timeAveragedProjectedLoss_eq_sum`,
    `timeAveragedProjectedLoss_eq_conditional`, `timeAveragedProjectedLoss_nonneg`,
    `timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal

namespace Papers.arxiv_2609_26435

/-! ### Vanilla drifting updates and losses -/

/-- Discrete drifting transport map `T_{h, V}(x) = x + h • V(x)` with step size `h`. -/
def vanillaDriftUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (V : E → E) (x : E) : E :=
  x + h • V x

/-- Definitional characterization of `vanillaDriftUpdate`. -/
theorem vanillaDriftUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (V : E → E) :
    vanillaDriftUpdate h V = fun x ↦ x + h • V x := (rfl)

@[simp]
theorem vanillaDriftUpdate_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (V : E → E) (x : E) :
    vanillaDriftUpdate h V x = x + h • V x := (rfl)

@[simp]
theorem vanillaDriftUpdate_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : E → E) :
    vanillaDriftUpdate (0 : ℝ) V = id := by
  ext x
  simp

/-- A vanishing drift field leaves the drifting transport map equal to the identity. -/
theorem vanillaDriftUpdate_zero_eq_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) {V : E → E} (hV : ∀ x, V x = 0) :
    vanillaDriftUpdate h V = id := by
  ext x
  simp [hV x]

/-- Continuity of `vanillaDriftUpdate h V` when `V` is continuous. -/
theorem continuous_vanillaDriftUpdate {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] {h : ℝ} {V : E → E}
    (hV : Continuous V) :
    Continuous (vanillaDriftUpdate h V) := by
  rw [vanillaDriftUpdate_def]
  exact continuous_id.add (hV.const_smul h)

/-- Measurability of `vanillaDriftUpdate h V` when `V` is measurable. -/
theorem measurable_vanillaDriftUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] {h : ℝ} {V : E → E}
    (hV : Measurable V) :
    Measurable (vanillaDriftUpdate h V) := by
  rw [vanillaDriftUpdate_def]
  exact measurable_id.add (hV.const_smul h)

/-- Pushing forward a distribution `q` by `vanillaDriftUpdate h V` leaves `q` fixed whenever `V`
vanishes everywhere. -/
theorem map_vanillaDriftUpdate_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (q : Measure E) (h : ℝ) {V : E → E} (hV : ∀ x, V x = 0) :
    q.map (vanillaDriftUpdate h V) = q := by
  rw [vanillaDriftUpdate_zero_eq_id h hV, Measure.map_id]

/-- Pushing forward `q` by `vanillaDriftUpdate h V` leaves `q` fixed whenever `V = 0` `q`-a.e. -/
theorem map_vanillaDriftUpdate_eq_self_ae {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {q : Measure E} (h : ℝ) {V : E → E} (hV : ∀ᵐ x ∂q, V x = 0) :
    q.map (vanillaDriftUpdate h V) = q := by
  have hae : vanillaDriftUpdate h V =ᵐ[q] id := by
    filter_upwards [hV] with x hx
    simp [hx]
  rw [Measure.map_congr hae, Measure.map_id]

/-- Pushing forward a model distribution `π.map f` along `vanillaDriftUpdate h V` equals pushing
`π` forward along the transported generator `vanillaDriftUpdate h V ∘ f`. -/
theorem map_map_vanillaDriftUpdate {Z E : Type*} [MeasurableSpace Z] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] {π : Measure Z} {h : ℝ} {V : E → E} {f : Z → E}
    (hf : AEMeasurable f π) (hV : Measurable (vanillaDriftUpdate h V)) :
    (π.map f).map (vanillaDriftUpdate h V) = π.map (vanillaDriftUpdate h V ∘ f) :=
  AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hf

/-- Vanilla drifting loss `𝔼_{z ∼ π} ‖f_θ(z) - (f_j(z) + h V(f_j(z)))‖²`. -/
def vanillaDriftLoss {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [Module ℝ E]
    (π : Measure Z) (h : ℝ) (V : E → E) (f_θ f_j : Z → E) : ℝ :=
  ∫ z, ‖f_θ z - (f_j z + h • V (f_j z))‖ ^ 2 ∂π

/-- Definitional characterization of `vanillaDriftLoss`. -/
theorem vanillaDriftLoss_def {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E) (f_θ f_j : Z → E) :
    vanillaDriftLoss π h V f_θ f_j = ∫ z, ‖f_θ z - (f_j z + h • V (f_j z))‖ ^ 2 ∂π := (rfl)

/-- Formulation of `vanillaDriftLoss` in terms of `vanillaDriftUpdate`. -/
theorem vanillaDriftLoss_eq_integral_vanillaDriftUpdate {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E)
    (f_θ f_j : Z → E) :
    vanillaDriftLoss π h V f_θ f_j = ∫ z, ‖f_θ z - vanillaDriftUpdate h V (f_j z)‖ ^ 2 ∂π := by
  simp only [vanillaDriftLoss_def, vanillaDriftUpdate_apply]

@[simp]
theorem vanillaDriftLoss_zero_measure {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (h : ℝ) (V : E → E) (f_θ f_j : Z → E) :
    vanillaDriftLoss (0 : Measure Z) h V f_θ f_j = 0 := by
  rw [vanillaDriftLoss_def, integral_zero_measure]

@[simp]
theorem vanillaDriftLoss_target {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E) (f_j : Z → E) :
    vanillaDriftLoss π h V (fun z ↦ f_j z + h • V (f_j z)) f_j = 0 := by
  simp [vanillaDriftLoss_def]

@[simp]
theorem vanillaDriftLoss_self_zero_step {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (V : E → E) (f : Z → E) :
    vanillaDriftLoss π 0 V f f = 0 := by
  simp [vanillaDriftLoss_def]

/-- Nonnegativity of `vanillaDriftLoss`. -/
theorem vanillaDriftLoss_nonneg {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E) (f_θ f_j : Z → E) :
    0 ≤ vanillaDriftLoss π h V f_θ f_j := by
  rw [vanillaDriftLoss_def]
  exact integral_nonneg fun z ↦ sq_nonneg _

/-- Exact pointwise alignment with `vanillaDriftUpdate h V ∘ f_j` yields zero vanilla drift
loss. -/
theorem vanillaDriftLoss_eq_zero_of_eq {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E) {f_θ f_j : Z → E}
    (hf : ∀ z, f_θ z = vanillaDriftUpdate h V (f_j z)) :
    vanillaDriftLoss π h V f_θ f_j = 0 := by
  rw [vanillaDriftLoss_def]
  simp_rw [vanillaDriftUpdate_apply] at hf
  simp [hf]

/-- `π`-almost-everywhere alignment with `vanillaDriftUpdate h V ∘ f_j` yields zero vanilla drift
loss. -/
theorem vanillaDriftLoss_eq_zero_of_ae_eq {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] (π : Measure Z) (h : ℝ) (V : E → E) {f_θ f_j : Z → E}
    (hf : ∀ᵐ z ∂π, f_θ z = vanillaDriftUpdate h V (f_j z)) :
    vanillaDriftLoss π h V f_θ f_j = 0 := by
  rw [vanillaDriftLoss_def]
  have hzero : (fun z ↦ ‖f_θ z - (f_j z + h • V (f_j z))‖ ^ 2) =ᵐ[π] 0 := by
    filter_upwards [hf] with z hz
    simp [hz]
  simp [integral_congr_ae hzero]

/-- Characterization of zero vanilla drifting loss under integrability: `vanillaDriftLoss` vanishes
if and only if `f_θ` matches `vanillaDriftUpdate h V ∘ f_j` `π`-almost everywhere. -/
theorem vanillaDriftLoss_eq_zero_iff {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [Module ℝ E] {π : Measure Z} {h : ℝ} {V : E → E} {f_θ f_j : Z → E}
    (hint : Integrable (fun z ↦ ‖f_θ z - (f_j z + h • V (f_j z))‖ ^ 2) π) :
    vanillaDriftLoss π h V f_θ f_j = 0 ↔ ∀ᵐ z ∂π, f_θ z = vanillaDriftUpdate h V (f_j z) := by
  rw [vanillaDriftLoss_def, integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hint]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · filter_upwards [h0] with z hz
    have hnorm : ‖f_θ z - (f_j z + h • V (f_j z))‖ = 0 := sq_eq_zero_iff.1 hz
    rw [vanillaDriftUpdate_apply, ← sub_eq_zero]
    exact norm_eq_zero.1 hnorm
  · filter_upwards [h0] with z hz
    simp [hz]

/-- If the drifting field vanishes everywhere, keeping `f_θ = f_j` achieves zero vanilla drift
loss. -/
theorem vanillaDriftLoss_eq_zero_of_drift_zero {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [Module ℝ E] (π : Measure Z) (h : ℝ) {V : E → E}
    (hV : ∀ x, V x = 0) {f_θ f_j : Z → E} (hf : ∀ z, f_θ z = f_j z) :
    vanillaDriftLoss π h V f_θ f_j = 0 := by
  refine vanillaDriftLoss_eq_zero_of_eq π h V fun z ↦ ?_
  simp [hf z, hV (f_j z)]

/-! ### Projected joint loss and conditional drift loss -/

/-- Per-time-step projected joint drifting loss
`𝔼_{x ∼ μ, z ∼ π} ‖f_θ(x, z, t) - (f_j(x, z, t) + h P V(f_j(x, z, t)))‖²`. -/
def projectedJointLoss {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) : ℝ :=
  ∫ q : State n × Z,
    ‖f_θ q.1 q.2 t - (f_j q.1 q.2 t + h • blockSecondProj n (V (f_j q.1 q.2 t)))‖ ^ 2
    ∂(μ.prod π)

/-- Definitional characterization of `projectedJointLoss`. -/
theorem projectedJointLoss_def {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ π h V f_θ f_j t =
      ∫ q : State n × Z,
        ‖f_θ q.1 q.2 t - (f_j q.1 q.2 t + h • blockSecondProj n (V (f_j q.1 q.2 t)))‖ ^ 2
        ∂(μ.prod π) := (rfl)

@[simp]
theorem projectedJointLoss_zero_left {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss (0 : Measure (State n)) π h V f_θ f_j t = 0 := by
  rw [projectedJointLoss_def, Measure.zero_prod, integral_zero_measure]

@[simp]
theorem projectedJointLoss_zero_right {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ (0 : Measure Z) h V f_θ f_j t = 0 := by
  rw [projectedJointLoss_def, Measure.prod_zero, integral_zero_measure]

@[simp]
theorem projectedJointLoss_target {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ π h V
      (fun x z s ↦ f_j x z s + h • blockSecondProj n (V (f_j x z s))) f_j t = 0 := by
  simp [projectedJointLoss_def]

@[simp]
theorem projectedJointLoss_self_zero_step {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (V : Joint n → Joint n)
    (f : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ π 0 V f f t = 0 := by
  simp [projectedJointLoss_def]

/-- Nonnegativity of `projectedJointLoss`. -/
theorem projectedJointLoss_nonneg {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    0 ≤ projectedJointLoss μ π h V f_θ f_j t := by
  rw [projectedJointLoss_def]
  exact integral_nonneg fun q ↦ sq_nonneg _

/-- `projectedJointLoss` equals `vanillaDriftLoss` over `μ.prod π` with projected field
`y ↦ blockSecondProj n (V y)`. -/
theorem projectedJointLoss_eq_vanillaDriftLoss {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ π h V f_θ f_j t =
      vanillaDriftLoss (μ.prod π) h (fun y ↦ blockSecondProj n (V y))
        (fun q ↦ f_θ q.1 q.2 t) (fun q ↦ f_j q.1 q.2 t) := by
  rw [projectedJointLoss_def, vanillaDriftLoss_def]

/-- Supplying `projectedDriftField ε p_t q_j` or `driftField ε p_t q_j` yields the exact same
`projectedJointLoss` since `blockSecondProj n` is idempotent. -/
theorem projectedJointLoss_projectedDriftField {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : TauCeti.WassersteinSpace 2 (Joint n))
    (f_θ f_j : State n → Z → ℕ → Joint n) (t : ℕ) :
    projectedJointLoss μ π h (projectedDriftField ε p_t q_j) f_θ f_j t =
      projectedJointLoss μ π h (driftField ε p_t q_j) f_θ f_j t := by
  simp only [projectedJointLoss_def, projectedDriftField_def, blockSecondProj_idem]

/-- Characterization of zero projected joint loss under integrability. -/
theorem projectedJointLoss_eq_zero_iff {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {μ : Measure (State n)} {π : Measure Z} {h : ℝ} {V : Joint n → Joint n}
    {f_θ f_j : State n → Z → ℕ → Joint n} {t : ℕ}
    (hint : Integrable (fun q : State n × Z ↦
      ‖f_θ q.1 q.2 t -
        (f_j q.1 q.2 t + h • blockSecondProj n (V (f_j q.1 q.2 t)))‖ ^ 2) (μ.prod π)) :
    projectedJointLoss μ π h V f_θ f_j t = 0 ↔
      ∀ᵐ q ∂(μ.prod π),
        f_θ q.1 q.2 t =
          vanillaDriftUpdate h (fun y ↦ blockSecondProj n (V y)) (f_j q.1 q.2 t) := by
  rw [projectedJointLoss_eq_vanillaDriftLoss]
  exact vanillaDriftLoss_eq_zero_iff hint

/-- Reduced conditional drifting loss
`𝔼_{x ∼ μ, z ∼ π} ‖g_θ(x, z, t) - (g_j(x, z, t) + h V₂(x, g_j(x, z, t)))‖²`. -/
def conditionalDriftLoss {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V₂ : Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) : ℝ :=
  ∫ q : State n × Z,
    ‖g_θ q.1 q.2 t - (g_j q.1 q.2 t + h • V₂ (blockTriangularMap g_j q.1 q.2 t))‖ ^ 2
    ∂(μ.prod π)

/-- Definitional characterization of `conditionalDriftLoss`. -/
theorem conditionalDriftLoss_def {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V₂ : Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    conditionalDriftLoss μ π h V₂ g_θ g_j t =
      ∫ q : State n × Z,
        ‖g_θ q.1 q.2 t - (g_j q.1 q.2 t + h • V₂ (blockTriangularMap g_j q.1 q.2 t))‖ ^ 2
        ∂(μ.prod π) := (rfl)

@[simp]
theorem conditionalDriftLoss_zero_left {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) (h : ℝ) (V₂ : Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    conditionalDriftLoss (0 : Measure (State n)) π h V₂ g_θ g_j t = 0 := by
  rw [conditionalDriftLoss_def, Measure.zero_prod, integral_zero_measure]

@[simp]
theorem conditionalDriftLoss_zero_right {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (h : ℝ) (V₂ : Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    conditionalDriftLoss μ (0 : Measure Z) h V₂ g_θ g_j t = 0 := by
  rw [conditionalDriftLoss_def, Measure.prod_zero, integral_zero_measure]

@[simp]
theorem conditionalDriftLoss_target {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V₂ : Joint n → State n)
    (g_j : State n → Z → ℕ → State n) (t : ℕ) :
    conditionalDriftLoss μ π h V₂
      (fun x z s ↦ g_j x z s + h • V₂ (blockTriangularMap g_j x z s)) g_j t = 0 := by
  simp [conditionalDriftLoss_def]

@[simp]
theorem conditionalDriftLoss_self_zero_step {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (V₂ : Joint n → State n)
    (g : State n → Z → ℕ → State n) (t : ℕ) :
    conditionalDriftLoss μ π 0 V₂ g g t = 0 := by
  simp [conditionalDriftLoss_def]

/-- Nonnegativity of `conditionalDriftLoss`. -/
theorem conditionalDriftLoss_nonneg {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V₂ : Joint n → State n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    0 ≤ conditionalDriftLoss μ π h V₂ g_θ g_j t := by
  rw [conditionalDriftLoss_def]
  exact integral_nonneg fun q ↦ sq_nonneg _

/-- Characterization of zero conditional drifting loss under integrability. -/
theorem conditionalDriftLoss_eq_zero_iff {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {μ : Measure (State n)} {π : Measure Z} {h : ℝ} {V₂ : Joint n → State n}
    {g_θ g_j : State n → Z → ℕ → State n} {t : ℕ}
    (hint : Integrable (fun q : State n × Z ↦
      ‖g_θ q.1 q.2 t - (g_j q.1 q.2 t + h • V₂ (blockTriangularMap g_j q.1 q.2 t))‖ ^ 2)
      (μ.prod π)) :
    conditionalDriftLoss μ π h V₂ g_θ g_j t = 0 ↔
      ∀ᵐ q ∂(μ.prod π),
        g_θ q.1 q.2 t = g_j q.1 q.2 t + h • V₂ (blockTriangularMap g_j q.1 q.2 t) := by
  rw [conditionalDriftLoss_def, integral_eq_zero_iff_of_nonneg (fun q ↦ sq_nonneg _) hint]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · filter_upwards [h0] with q hq
    have hnorm : ‖g_θ q.1 q.2 t -
        (g_j q.1 q.2 t + h • V₂ (blockTriangularMap g_j q.1 q.2 t))‖ = 0 :=
      sq_eq_zero_iff.1 hq
    rw [← sub_eq_zero]
    exact norm_eq_zero.1 hnorm
  · filter_upwards [h0] with q hq
    simp [hq]

/-- Pointwise decomposition of the transported block-triangular target: adding a step of the
second-block projected field preserves the conditioning first block `x`. -/
theorem transportedTarget_blockTriangular {Z : Type*} {n : ℕ}
    (g_j : State n → Z → ℕ → State n) (h : ℝ) (V : Joint n → Joint n)
    (x : State n) (z : Z) (t : ℕ) :
    blockTriangularMap g_j x z t +
        h • blockSecondProj n (V (blockTriangularMap g_j x z t)) =
      WithLp.toLp 2
        (x, g_j x z t + h • secondBlockProj n (V (blockTriangularMap g_j x z t))) := by
  apply (WithLp.equiv 2 (State n × State n)).injective
  change WithLp.ofLp (blockTriangularMap g_j x z t +
      h • blockSecondProj n (V (blockTriangularMap g_j x z t))) =
    (x, g_j x z t + h • secondBlockProj n (V (blockTriangularMap g_j x z t)))
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_blockTriangularMap, ofLp_blockSecondProj,
    ← secondBlockProj_apply]
  simp

/-- Pointwise decomposition of the transported block-triangular target specialized to
`projectedDriftField ε p_t q_j`. -/
theorem transportedTarget_blockTriangular_projectedDriftField {Z : Type*} {n : ℕ}
    (g_j : State n → Z → ℕ → State n) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : TauCeti.WassersteinSpace 2 (Joint n)) (x : State n) (z : Z) (t : ℕ) :
    blockTriangularMap g_j x z t +
        h • projectedDriftField ε p_t q_j (blockTriangularMap g_j x z t) =
      WithLp.toLp 2
        (x, g_j x z t +
          h • secondBlockProj n (driftField ε p_t q_j (blockTriangularMap g_j x z t))) := by
  rw [projectedDriftField_def, ← blockSecondProj_idem n
    (driftField ε p_t q_j (blockTriangularMap g_j x z t))]
  simpa [projectedDriftField_def, secondBlockProj_blockSecondProj] using
    transportedTarget_blockTriangular g_j h (projectedDriftField ε p_t q_j) x z t

/-- Pointwise squared-norm residual reduction: the first-block residual vanishes identically for
block-triangular generators, leaving only the conditional second-block residual norm squared. -/
theorem norm_blockTriangularMap_sub_transportedTarget_sq {Z : Type*} {n : ℕ}
    (g_θ g_j : State n → Z → ℕ → State n) (h : ℝ) (V : Joint n → Joint n)
    (x : State n) (z : Z) (t : ℕ) :
    ‖blockTriangularMap g_θ x z t -
        (blockTriangularMap g_j x z t +
          h • blockSecondProj n (V (blockTriangularMap g_j x z t)))‖ ^ 2 =
      ‖g_θ x z t -
        (g_j x z t + h • secondBlockProj n (V (blockTriangularMap g_j x z t)))‖ ^ 2 := by
  rw [transportedTarget_blockTriangular, blockTriangularMap_def]
  have hsub :
      WithLp.toLp 2 (x, g_θ x z t) -
          WithLp.toLp 2
            (x, g_j x z t + h • secondBlockProj n (V (blockTriangularMap g_j x z t))) =
        WithLp.toLp 2
          (0, g_θ x z t -
            (g_j x z t + h • secondBlockProj n (V (blockTriangularMap g_j x z t)))) := by
    apply (WithLp.equiv 2 (State n × State n)).injective
    simp
  rw [hsub, norm_toLp_joint_sq]
  simp

/-- Pointwise squared-norm residual reduction specialized to `projectedDriftField ε p_t q_j`. -/
theorem norm_blockTriangularMap_sub_transportedTarget_sq_projectedDriftField {Z : Type*} {n : ℕ}
    (g_θ g_j : State n → Z → ℕ → State n) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : TauCeti.WassersteinSpace 2 (Joint n)) (x : State n) (z : Z) (t : ℕ) :
    ‖blockTriangularMap g_θ x z t -
        (blockTriangularMap g_j x z t +
          h • projectedDriftField ε p_t q_j (blockTriangularMap g_j x z t))‖ ^ 2 =
      ‖g_θ x z t -
        (g_j x z t +
          h • secondBlockProj n (driftField ε p_t q_j (blockTriangularMap g_j x z t)))‖ ^ 2 := by
  rw [projectedDriftField_def, ← blockSecondProj_idem n
    (driftField ε p_t q_j (blockTriangularMap g_j x z t))]
  simpa [projectedDriftField_def, secondBlockProj_blockSecondProj] using
    norm_blockTriangularMap_sub_transportedTarget_sq g_θ g_j h (projectedDriftField ε p_t q_j) x z t

/-- Under the block-triangular parametrization, the projected joint loss reduces identically to the
conditional drifting loss. -/
theorem projectedJointLoss_eq_conditionalDriftLoss {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (V : Joint n → Joint n)
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    projectedJointLoss μ π h V (blockTriangularMap g_θ) (blockTriangularMap g_j) t =
      conditionalDriftLoss μ π h (fun y ↦ secondBlockProj n (V y)) g_θ g_j t := by
  rw [projectedJointLoss_def, conditionalDriftLoss_def]
  simp_rw [norm_blockTriangularMap_sub_transportedTarget_sq]

/-- Specialization of `projectedJointLoss_eq_conditionalDriftLoss` to the joint drifting field
`driftField ε p_t q_j`. -/
theorem projectedJointLoss_eq_conditionalDriftLoss_driftField {Z : Type*} [MeasurableSpace Z]
    {n : ℕ} (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : TauCeti.WassersteinSpace 2 (Joint n))
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    projectedJointLoss μ π h (driftField ε p_t q_j)
        (blockTriangularMap g_θ) (blockTriangularMap g_j) t =
      conditionalDriftLoss μ π h
        (fun y ↦ secondBlockProj n (driftField ε p_t q_j y)) g_θ g_j t :=
  projectedJointLoss_eq_conditionalDriftLoss μ π h (driftField ε p_t q_j) g_θ g_j t

/-- Specialization of `projectedJointLoss_eq_conditionalDriftLoss` to `projectedDriftField`. -/
theorem projectedJointLoss_eq_conditionalDriftLoss_projectedDriftField {Z : Type*}
    [MeasurableSpace Z] {n : ℕ} (μ : Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : TauCeti.WassersteinSpace 2 (Joint n))
    (g_θ g_j : State n → Z → ℕ → State n) (t : ℕ) :
    projectedJointLoss μ π h (projectedDriftField ε p_t q_j)
        (blockTriangularMap g_θ) (blockTriangularMap g_j) t =
      conditionalDriftLoss μ π h
        (fun y ↦ secondBlockProj n (driftField ε p_t q_j y)) g_θ g_j t := by
  rw [projectedJointLoss_projectedDriftField]
  exact projectedJointLoss_eq_conditionalDriftLoss_driftField μ π h ε p_t q_j g_θ g_j t

/-! ### Time-averaged projected drifting loss -/

/-- Time-averaged projected joint loss `𝔼_{t ∼ U({0, ..., T - 1})} ℒ_t(θ; θ_j)`. -/
def timeAveragedProjectedLoss {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) : ℝ :=
  ∫ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1
    ∂(MeasureTheory.uniformProbMeasure (id : Fin T → Fin T))

/-- Definitional characterization of `timeAveragedProjectedLoss`. -/
theorem timeAveragedProjectedLoss_def {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π h V f_θ f_j =
      ∫ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1
        ∂(MeasureTheory.uniformProbMeasure (id : Fin T → Fin T)) := (rfl)

@[simp]
theorem timeAveragedProjectedLoss_zero {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss 0 μ π h V f_θ f_j = 0 := by
  rw [timeAveragedProjectedLoss_def, integral_uniformProbMeasure]
  simp

@[simp]
theorem timeAveragedProjectedLoss_zero_measure_right {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ (0 : Measure Z) h V f_θ f_j = 0 := by
  simp [timeAveragedProjectedLoss_def]

@[simp]
theorem timeAveragedProjectedLoss_self_zero_step {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (π : Measure Z)
    (V : ℕ → Joint n → Joint n) (f : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π 0 V f f = 0 := by
  simp [timeAveragedProjectedLoss_def]

@[simp]
theorem timeAveragedProjectedLoss_target {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π h V
      (fun x z t ↦ f_j x z t + h • blockSecondProj n (V t (f_j x z t))) f_j = 0 := by
  simp [timeAveragedProjectedLoss_def, projectedJointLoss_def]

/-- Nonnegativity of `timeAveragedProjectedLoss`. -/
theorem timeAveragedProjectedLoss_nonneg {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (T : ℕ) (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    0 ≤ timeAveragedProjectedLoss T μ π h V f_θ f_j := by
  rw [timeAveragedProjectedLoss_def]
  exact integral_nonneg fun t ↦ projectedJointLoss_nonneg (μ t.1) π h (V t.1) f_θ f_j t.1

/-- Finite-sum representation of `timeAveragedProjectedLoss` over `Fin T` for `T ≠ 0`. -/
theorem timeAveragedProjectedLoss_eq_sum {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    [NeZero T] (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π h V f_θ f_j =
      (T : ℝ)⁻¹ * ∑ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1 := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have hmul : (T : ℝ) * timeAveragedProjectedLoss T μ π h V f_θ f_j =
      ∑ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1 := by
    rw [timeAveragedProjectedLoss_def, integral_uniformProbMeasure]
    simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT]
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]

/-- Finite-sum representation of `timeAveragedProjectedLoss` guarded by `0 < T`. -/
theorem timeAveragedProjectedLoss_eq_sum_of_pos {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (hT : 0 < T) (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π h V f_θ f_j =
      (T : ℝ)⁻¹ * ∑ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1 := by
  have hne : NeZero T := ⟨hT.ne'⟩
  exact timeAveragedProjectedLoss_eq_sum μ π h V f_θ f_j

/-- Conditional reduction of the time-averaged projected loss for block-triangular generators. -/
theorem timeAveragedProjectedLoss_eq_conditional {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (g_θ g_j : State n → Z → ℕ → State n) :
    timeAveragedProjectedLoss T μ π h V
        (blockTriangularMap g_θ) (blockTriangularMap g_j) =
      ∫ t : Fin T,
        conditionalDriftLoss (μ t.1) π h (fun y ↦ secondBlockProj n (V t.1 y)) g_θ g_j t.1
        ∂(MeasureTheory.uniformProbMeasure (id : Fin T → Fin T)) := by
  rw [timeAveragedProjectedLoss_def]
  simp_rw [projectedJointLoss_eq_conditionalDriftLoss]

/-- Finite-sum conditional reduction of `timeAveragedProjectedLoss` for `T ≠ 0`. -/
theorem timeAveragedProjectedLoss_eq_conditional_sum {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    [NeZero T] (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (g_θ g_j : State n → Z → ℕ → State n) :
    timeAveragedProjectedLoss T μ π h V
        (blockTriangularMap g_θ) (blockTriangularMap g_j) =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        conditionalDriftLoss (μ t.1) π h (fun y ↦ secondBlockProj n (V t.1 y)) g_θ g_j t.1 := by
  rw [timeAveragedProjectedLoss_eq_sum]
  simp_rw [projectedJointLoss_eq_conditionalDriftLoss]

/-- Specialization of `timeAveragedProjectedLoss_eq_conditional` to `driftField`. -/
theorem timeAveragedProjectedLoss_eq_conditional_driftField {Z : Type*} [MeasurableSpace Z]
    {n T : ℕ} (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : ℕ → TauCeti.WassersteinSpace 2 (Joint n))
    (g_θ g_j : State n → Z → ℕ → State n) :
    timeAveragedProjectedLoss T μ π h (fun t ↦ driftField ε (p_t t) (q_j t))
        (blockTriangularMap g_θ) (blockTriangularMap g_j) =
      ∫ t : Fin T,
        conditionalDriftLoss (μ t.1) π h
          (fun y ↦ secondBlockProj n (driftField ε (p_t t.1) (q_j t.1) y)) g_θ g_j t.1
        ∂(MeasureTheory.uniformProbMeasure (id : Fin T → Fin T)) :=
  timeAveragedProjectedLoss_eq_conditional μ π h (fun t ↦ driftField ε (p_t t) (q_j t)) g_θ g_j

/-- For `T ≠ 0`, `timeAveragedProjectedLoss` vanishes if and only if each step loss
`projectedJointLoss` vanishes for every `t : Fin T`. -/
theorem timeAveragedProjectedLoss_eq_zero_iff {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    [NeZero T] (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ)
    (V : ℕ → Joint n → Joint n) (f_θ f_j : State n → Z → ℕ → Joint n) :
    timeAveragedProjectedLoss T μ π h V f_θ f_j = 0 ↔
      ∀ t : Fin T, projectedJointLoss (μ t.1) π h (V t.1) f_θ f_j t.1 = 0 := by
  rw [timeAveragedProjectedLoss_eq_sum]
  have hTpos : (0 : ℝ) < (T : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos T))
  rw [mul_eq_zero, or_iff_right hTpos.ne', Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · intro t _
    exact projectedJointLoss_nonneg (μ t.1) π h (V t.1) f_θ f_j t.1

/-- If the projected drifting field vanishes at every step `t < T`, then keeping `g_θ = g_j`
achieves zero `timeAveragedProjectedLoss`. -/
theorem timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero
    {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : ℕ → TauCeti.WassersteinSpace 2 (Joint n))
    {g_θ g_j : State n → Z → ℕ → State n}
    (hg : g_θ = g_j)
    (hV : ∀ t < T, projectedDriftField ε (p_t t) (q_j t) = 0) :
    timeAveragedProjectedLoss T μ π h (fun t ↦ driftField ε (p_t t) (q_j t))
      (blockTriangularMap g_θ) (blockTriangularMap g_j) = 0 := by
  subst hg
  rw [timeAveragedProjectedLoss_def]
  have hzero : ∀ t : Fin T,
      projectedJointLoss (μ t.1) π h (driftField ε (p_t t.1) (q_j t.1))
        (blockTriangularMap g_θ) (blockTriangularMap g_θ) t.1 = 0 := by
    intro t
    have hproj : projectedDriftField ε (p_t t.1) (q_j t.1) = 0 := hV t.1 t.isLt
    rw [projectedJointLoss_def]
    have hpt : ∀ y, blockSecondProj n (driftField ε (p_t t.1) (q_j t.1) y) = 0 := by
      intro y
      rw [← projectedDriftField_def, hproj, Pi.zero_apply]
    simp [hpt]
  simp [hzero]

/-- Variant of `timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero` taking `projectedDriftField`
directly as the drift field argument. -/
theorem timeAveragedProjectedLoss_eq_zero_of_eq_projectedDrift_zero
    {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : ℕ → TauCeti.WassersteinSpace 2 (Joint n))
    {g_θ g_j : State n → Z → ℕ → State n}
    (hg : g_θ = g_j)
    (hV : ∀ t < T, projectedDriftField ε (p_t t) (q_j t) = 0) :
    timeAveragedProjectedLoss T μ π h (fun t ↦ projectedDriftField ε (p_t t) (q_j t))
      (blockTriangularMap g_θ) (blockTriangularMap g_j) = 0 := by
  rw [timeAveragedProjectedLoss_def]
  have hcongr : ∀ t : Fin T,
      projectedJointLoss (μ t.1) π h (projectedDriftField ε (p_t t.1) (q_j t.1))
        (blockTriangularMap g_θ) (blockTriangularMap g_j) t.1 =
      projectedJointLoss (μ t.1) π h (driftField ε (p_t t.1) (q_j t.1))
        (blockTriangularMap g_θ) (blockTriangularMap g_j) t.1 :=
    fun t ↦ projectedJointLoss_projectedDriftField (μ t.1) π h ε (p_t t.1) (q_j t.1)
      (blockTriangularMap g_θ) (blockTriangularMap g_j) t.1
  simp_rw [hcongr]
  exact timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero μ π h ε p_t q_j hg hV

end Papers.arxiv_2609_26435

end
