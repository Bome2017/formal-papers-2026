module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chun Zhang, Siu-Ming Tam, Luis
   Sanguiao-Sande, Wesley Yung, Anders Holmberg, "On design-unbiased algorithmic Machine
   Learning", arXiv:2606.28795 (v1), https://arxiv.org/abs/2606.28795v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Design-Unbiased Algorithmic Machine Learning

This module defines the two-stage finite-population `pq`-sampling design, conditional
expectations over sample and out-of-bag splits, representative training, subsampling
Rao-Blackwell (SRB) and OOB-tuned predictors, classification accuracy estimators, and sample-mean
or tuning transformations.

## Main declarations

- `Papers.arxiv_2606_28795.PQDesign`: Two-stage finite-population `pq`-sampling design `(p, q)`
  on `Finset U` with positive first-order inclusion probabilities `0 < π_i < 1` and positive
  out-of-bag inclusion probabilities `0 < Pr(i ∈ s \ s₁)`.
- `Papers.arxiv_2606_28795.IsRepresentativeTraining`: Representative training condition
  `\eqref{RT}`.
- `Papers.arxiv_2606_28795.SatisfiesRTAll`: Universal inclusion criterion `\eqref{RT:all}`.
- `Papers.arxiv_2606_28795.IsPQUnbiased`: Out-of-sample `pq`-unbiasedness `\eqref{unbias-pq}`.
- `Papers.arxiv_2606_28795.srbPredictor`: Subsampling Rao-Blackwell predictor `\eqref{SRB}`.
- `Papers.arxiv_2606_28795.oobTunedPredictor`: OOB-tuned SRB predictor `\eqref{OOB-tuned}`.
- `Papers.arxiv_2606_28795.mcSRBPredictor`: Monte Carlo SRB probability `\eqref{OOB-SRB}`.
- `Papers.arxiv_2606_28795.oobAccuracyEstimator`: OOB classification accuracy estimator
  `\eqref{cls-est}`.

## Source correspondence

- `designUnbiasML.tex` (`arXiv:2606.28795v1`), Sections 2–5 and
  Appendices B–D.

## Formalization Notes

None in this core definitions module.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2606_28795

/-! ### 1. Two-stage `pq`-sampling design -/

/-- A well-defined two-stage finite-population `pq`-sampling design on a finite universe `U`,
consisting of a first-stage sample design `p(s)` and a conditional training-set design
`q(s₁ | s)` supported on subsets `s₁ ⊆ s`, with `0 < π_i < 1` and positive out-of-bag
probability `Pr(i ∈ s \ s₁) > 0` for every unit `i ∈ U`. -/
@[ext]
structure PQDesign (U : Type*) [Fintype U] [DecidableEq U] where
  /-- First-stage sampling design `p(s)`. -/
  p : Finset U → ℝ
  /-- Second-stage conditional training-set design `q(s₁ | s)`. -/
  q : Finset U → Finset U → ℝ
  /-- Nonnegativity of `p(s)`. -/
  p_nonneg : ∀ s, 0 ≤ p s
  /-- Total probability mass of `p` equals `1`. -/
  sum_p_eq_one : ∑ s : Finset U, p s = 1
  /-- Nonnegativity of `q(s₁ | s)`. -/
  q_nonneg : ∀ s s₁, 0 ≤ q s s₁
  /-- Training set `s₁` must be a subset of sample `s`. -/
  q_eq_zero_of_not_subset : ∀ s s₁, ¬ s₁ ⊆ s → q s s₁ = 0
  /-- Conditional probability mass of `q(· | s)` equals `1` whenever `p(s) > 0`. -/
  sum_q_eq_one : ∀ s, 0 < p s → ∑ s₁ ∈ s.powerset, q s s₁ = 1
  /-- Every population unit has strictly positive first-order inclusion probability `π_i > 0`. -/
  pi_pos : ∀ i : U, 0 < ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s
  /-- Every population unit has strictly positive out-of-sample probability `1 - π_i > 0`. -/
  pi_lt_one : ∀ i : U, (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s) < 1
  /-- Every population unit has strictly positive out-of-bag probability `Pr(i ∈ s \ s₁) > 0`. -/
  probOOB_pos : ∀ i : U,
    0 < ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then q s s₁ * p s else 0

namespace PQDesign

variable {U : Type*} [Fintype U] [DecidableEq U] (d : PQDesign U)

/-- Joint probability `q(s₁ | s) * p(s)` of training set `s₁` and sample `s`. -/
def jointProb (s₁ s : Finset U) : ℝ :=
  d.q s s₁ * d.p s

/-- Definitional unfolding of `PQDesign.jointProb`. -/
theorem jointProb_def (s₁ s : Finset U) :
    d.jointProb s₁ s = d.q s s₁ * d.p s := rfl

/-- Nonnegativity of `PQDesign.jointProb`. -/
theorem jointProb_nonneg (s₁ s : Finset U) : 0 ≤ d.jointProb s₁ s :=
  mul_nonneg (d.q_nonneg s s₁) (d.p_nonneg s)

/-- `PQDesign.jointProb` vanishes when `¬ s₁ ⊆ s`. -/
theorem jointProb_eq_zero_of_not_subset {s₁ s : Finset U} (h : ¬ s₁ ⊆ s) :
    d.jointProb s₁ s = 0 := by
  rw [jointProb_def, d.q_eq_zero_of_not_subset s s₁ h, zero_mul]

/-- Marginal probability `f(s₁) = ∑ s, q(s₁ | s) * p(s)` of training set `s₁`. -/
def marginalF (s₁ : Finset U) : ℝ :=
  ∑ s : Finset U, d.jointProb s₁ s

/-- Definitional unfolding of `PQDesign.marginalF`. -/
theorem marginalF_def (s₁ : Finset U) :
    d.marginalF s₁ = ∑ s : Finset U, d.jointProb s₁ s := rfl

/-- Nonnegativity of `PQDesign.marginalF`. -/
theorem marginalF_nonneg (s₁ : Finset U) : 0 ≤ d.marginalF s₁ :=
  Finset.sum_nonneg fun s _ ↦ d.jointProb_nonneg s₁ s

/-- Conditional sample distribution `f(s | s₁) = q(s₁ | s) * p(s) / f(s₁)` given `s₁`. -/
noncomputable def condF (s s₁ : Finset U) : ℝ :=
  if d.marginalF s₁ = 0 then 0 else d.jointProb s₁ s / d.marginalF s₁

/-- Definitional unfolding of `PQDesign.condF`. -/
theorem condF_def (s s₁ : Finset U) :
    d.condF s s₁ = if d.marginalF s₁ = 0 then 0 else d.jointProb s₁ s / d.marginalF s₁ := rfl

/-- First-order inclusion probability `π_i = Pr(i ∈ s)`. -/
def inclusionProbP (i : U) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), d.p s

/-- Definitional unfolding of `PQDesign.inclusionProbP`. -/
theorem inclusionProbP_def (i : U) :
    d.inclusionProbP i = ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), d.p s := rfl

/-- Out-of-sample probability `Pr(i ∉ s)`. -/
def probNotS (i : U) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s), d.p s

/-- Definitional unfolding of `PQDesign.probNotS`. -/
theorem probNotS_def (i : U) :
    d.probNotS i = ∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s), d.p s := rfl

/-- First-stage inclusion probability is strictly positive. -/
theorem inclusionProbP_pos (i : U) : 0 < d.inclusionProbP i := d.pi_pos i

/-- First-stage inclusion probability is strictly less than `1`. -/
theorem inclusionProbP_lt_one (i : U) : d.inclusionProbP i < 1 := d.pi_lt_one i

/-- Out-of-sample probability `Pr(i ∉ s)` equals `1 - π_i`. -/
theorem probNotS_eq_one_sub (i : U) : d.probNotS i = 1 - d.inclusionProbP i := by
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset U))
    (fun s ↦ i ∈ s) d.p
  rw [d.sum_p_eq_one, ← inclusionProbP_def, ← probNotS_def] at hsum
  linarith

/-- Out-of-sample probability `Pr(i ∉ s)` is strictly positive. -/
theorem probNotS_pos (i : U) : 0 < d.probNotS i := by
  rw [probNotS_eq_one_sub]
  linarith [d.inclusionProbP_lt_one i]

/-- Training-set inclusion probability `Pr(i ∈ s₁)`. -/
def inclusionProbS1 (i : U) : ℝ :=
  ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∈ s₁), d.marginalF s₁

/-- Definitional unfolding of `PQDesign.inclusionProbS1`. -/
theorem inclusionProbS1_def (i : U) :
    d.inclusionProbS1 i = ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∈ s₁), d.marginalF s₁ := rfl

/-- Probability `Pr(i ∉ s₁)` that unit `i` is outside the training set. -/
def probNotS1 (i : U) : ℝ :=
  ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁), d.marginalF s₁

/-- Definitional unfolding of `PQDesign.probNotS1`. -/
theorem probNotS1_def (i : U) :
    d.probNotS1 i = ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁), d.marginalF s₁ := rfl

/-- Out-of-bag probability `Pr(i ∈ s₂) = Pr(i ∈ s \ s₁)`. -/
def probOOB (i : U) : ℝ :=
  ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s else 0

/-- Definitional unfolding of `PQDesign.probOOB`. -/
theorem probOOB_def (i : U) :
    d.probOOB i =
      ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s else 0 := rfl

/-- Out-of-bag probability `Pr(i ∈ s₂)` is strictly positive. -/
theorem probOOB_pos' (i : U) : 0 < d.probOOB i := d.probOOB_pos i

/-- Conditional OOB inclusion probability `π_{2i}(s₁) = Pr(i ∈ s₂ | s₁)`. -/
noncomputable def condInclusionOOB (i : U) (s₁ : Finset U) : ℝ :=
  if d.marginalF s₁ = 0 then 0
  else (∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) / d.marginalF s₁

/-- Definitional unfolding of `PQDesign.condInclusionOOB`. -/
theorem condInclusionOOB_def (i : U) (s₁ : Finset U) :
    d.condInclusionOOB i s₁ =
      if d.marginalF s₁ = 0 then 0
      else (∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) / d.marginalF s₁ := rfl

/-- Conditional OOB probability given sample `s`, `q_{2i}(s) = Pr(i ∈ s₂ | s)`. -/
def condInclusionOOBGivenS (i : U) (s : Finset U) : ℝ :=
  ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ else 0

/-- Definitional unfolding of `PQDesign.condInclusionOOBGivenS`. -/
theorem condInclusionOOBGivenS_def (i : U) (s : Finset U) :
    d.condInclusionOOBGivenS i s = ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ else 0 := rfl

/-- Expectation `E_p[g(s)]` under the first-stage `p`-design. -/
def expectP (g : Finset U → ℝ) : ℝ :=
  ∑ s : Finset U, d.p s * g s

/-- Definitional unfolding of `PQDesign.expectP`. -/
theorem expectP_def (g : Finset U → ℝ) :
    d.expectP g = ∑ s : Finset U, d.p s * g s := rfl

/-- Joint expectation `E_{pq}[g(s₁, s)]` under the `pq`-design. -/
def expectPQ (g : Finset U → Finset U → ℝ) : ℝ :=
  ∑ s : Finset U, ∑ s₁ ∈ s.powerset, d.jointProb s₁ s * g s₁ s

/-- Definitional unfolding of `PQDesign.expectPQ`. -/
theorem expectPQ_def (g : Finset U → Finset U → ℝ) :
    d.expectPQ g = ∑ s : Finset U, ∑ s₁ ∈ s.powerset, d.jointProb s₁ s * g s₁ s := rfl

/-- Conditional expectation `E_{pq}[g(s₁, s) | i ∈ s₂]`. -/
noncomputable def condExpectPQGivenOOB (i : U) (g : Finset U → Finset U → ℝ) : ℝ :=
  (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * g s₁ s else 0) /
    d.probOOB i

/-- Definitional unfolding of `PQDesign.condExpectPQGivenOOB`. -/
theorem condExpectPQGivenOOB_def (i : U) (g : Finset U → Finset U → ℝ) :
    d.condExpectPQGivenOOB i g =
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * g s₁ s else 0) /
        d.probOOB i := rfl

/-- Conditional expectation `E_{pq}[g(s₁, s) | i ∉ s]`. -/
noncomputable def condExpectPQGivenOut (i : U) (g : Finset U → Finset U → ℝ) : ℝ :=
  (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s then d.jointProb s₁ s * g s₁ s else 0) /
    d.probNotS i

/-- Definitional unfolding of `PQDesign.condExpectPQGivenOut`. -/
theorem condExpectPQGivenOut_def (i : U) (g : Finset U → Finset U → ℝ) :
    d.condExpectPQGivenOut i g =
      (∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∉ s then d.jointProb s₁ s * g s₁ s else 0) /
        d.probNotS i := rfl

/-- Conditional expectation `E_{s₁}[h(s₁) | i ∉ s₁]` under the marginal training distribution
`f(s₁)`. -/
noncomputable def condExpectS1GivenNotS1 (i : U) (h : Finset U → ℝ) : ℝ :=
  (∑ s₁ : Finset U, if i ∉ s₁ then d.marginalF s₁ * h s₁ else 0) / d.probNotS1 i

/-- Definitional unfolding of `PQDesign.condExpectS1GivenNotS1`. -/
theorem condExpectS1GivenNotS1_def (i : U) (h : Finset U → ℝ) :
    d.condExpectS1GivenNotS1 i h =
      (∑ s₁ : Finset U, if i ∉ s₁ then d.marginalF s₁ * h s₁ else 0) / d.probNotS1 i := rfl

/-- Conditional expectation `E_q[h(s₁) | s]` given sample `s`. -/
def condExpectQGivenS (s : Finset U) (h : Finset U → ℝ) : ℝ :=
  ∑ s₁ ∈ s.powerset, d.q s s₁ * h s₁

/-- Definitional unfolding of `PQDesign.condExpectQGivenS`. -/
theorem condExpectQGivenS_def (s : Finset U) (h : Finset U → ℝ) :
    d.condExpectQGivenS s h = ∑ s₁ ∈ s.powerset, d.q s s₁ * h s₁ := rfl

/-- Conditional expectation `E_q[h(s₁) | i ∈ s₂, s]` given sample `s` and `i ∈ s₂`. -/
noncomputable def condExpectQGivenOOB (s : Finset U) (i : U) (h : Finset U → ℝ) : ℝ :=
  if d.condInclusionOOBGivenS i s = 0 then 0
  else (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * h s₁ else 0) /
    d.condInclusionOOBGivenS i s

/-- Definitional unfolding of `PQDesign.condExpectQGivenOOB`. -/
theorem condExpectQGivenOOB_def (s : Finset U) (i : U) (h : Finset U → ℝ) :
    d.condExpectQGivenOOB s i h =
      if d.condInclusionOOBGivenS i s = 0 then 0
      else (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * h s₁ else 0) /
        d.condInclusionOOBGivenS i s := rfl

end PQDesign

/-! ### 2. Representative training, unbiasedness, and predictors -/

section DesignPredictors

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- Representative training condition `\eqref{RT}`: for every unit `i ∈ U`,
`E_{pq}[μ(x_i, s₁) | i ∈ s₂] = E_{pq}[μ(x_i, s₁) | i ∉ s]`. -/
def IsRepresentativeTraining (d : PQDesign U) (x : U → X) (μ : X → Finset U → ℝ) : Prop :=
  ∀ i : U,
    d.condExpectPQGivenOOB i (fun s₁ _ ↦ μ (x i) s₁) =
      d.condExpectPQGivenOut i (fun s₁ _ ↦ μ (x i) s₁)

/-- Definitional unfolding of `IsRepresentativeTraining`. -/
theorem isRepresentativeTraining_def (d : PQDesign U) (x : U → X) (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining d x μ =
      (∀ i : U,
        d.condExpectPQGivenOOB i (fun s₁ _ ↦ μ (x i) s₁) =
          d.condExpectPQGivenOut i (fun s₁ _ ↦ μ (x i) s₁)) := rfl

/-- Universal inclusion criterion `\eqref{RT:all}` guaranteeing representative training for all
predictors `μ`: `π_{2i}(s₁) = ((π_i - Pr(i ∈ s₁)) / (1 - Pr(i ∈ s₁))) * 1_{i ∉ s₁}` whenever
`f(s₁) ≠ 0`. -/
def SatisfiesRTAll (d : PQDesign U) : Prop :=
  ∀ (i : U) (s₁ : Finset U), d.marginalF s₁ ≠ 0 →
    d.condInclusionOOB i s₁ =
      if i ∉ s₁ then (d.inclusionProbP i - d.inclusionProbS1 i) / (1 - d.inclusionProbS1 i)
      else 0

/-- Definitional unfolding of `SatisfiesRTAll`. -/
theorem satisfiesRTAll_def (d : PQDesign U) :
    SatisfiesRTAll d =
      (∀ (i : U) (s₁ : Finset U), d.marginalF s₁ ≠ 0 →
        d.condInclusionOOB i s₁ =
          if i ∉ s₁ then (d.inclusionProbP i - d.inclusionProbS1 i) / (1 - d.inclusionProbS1 i)
          else 0) := rfl

/-- Out-of-sample `pq`-unbiasedness `\eqref{unbias-pq}` of a training-set predictor `μ(x, s₁)`. -/
def IsPQUnbiased (d : PQDesign U) (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ) : Prop :=
  d.expectPQ (fun s₁ s ↦ ∑ i ∈ Finset.univ \ s, μ (x i) s₁) =
    d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, y i)

/-- Definitional unfolding of `IsPQUnbiased`. -/
theorem isPQUnbiased_def (d : PQDesign U) (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ) :
    IsPQUnbiased d x y μ =
      (d.expectPQ (fun s₁ s ↦ ∑ i ∈ Finset.univ \ s, μ (x i) s₁) =
        d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, y i)) := rfl

/-- Out-of-sample `p`-unbiasedness of a sample-level predictor `μ̂(x, s)`. -/
def IsPUnbiased (d : PQDesign U) (x : U → X) (y : U → ℝ) (μHat : X → Finset U → ℝ) : Prop :=
  d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, μHat (x i) s) =
    d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, y i)

/-- Definitional unfolding of `IsPUnbiased`. -/
theorem isPUnbiased_def (d : PQDesign U) (x : U → X) (y : U → ℝ) (μHat : X → Finset U → ℝ) :
    IsPUnbiased d x y μHat =
      (d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, μHat (x i) s) =
        d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, y i)) := rfl

/-- Subsampling Rao-Blackwell (SRB) predictor `\eqref{SRB}`, `μ̄(x, s) = E_q[μ(x, s₁) | s]`. -/
def srbPredictor (d : PQDesign U) (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) : ℝ :=
  d.condExpectQGivenS s (fun s₁ ↦ μ x₀ s₁)

/-- Definitional unfolding of `srbPredictor`. -/
theorem srbPredictor_def (d : PQDesign U) (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) :
    srbPredictor d μ x₀ s = d.condExpectQGivenS s (fun s₁ ↦ μ x₀ s₁) := rfl

/-- OOB-tuning bias correction `τ_μ(s)` in `\eqref{OOB-tuned}`. -/
noncomputable def oobTunedShift (d : PQDesign U) (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ)
    (s : Finset U) : ℝ :=
  (1 / (#(Finset.univ \ s) : ℝ)) *
    (d.condExpectQGivenS s (fun s₁ ↦
        ∑ i ∈ s \ s₁, ((1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) *
          μ (x i) s₁)) -
      ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i)

/-- Definitional unfolding of `oobTunedShift`. -/
theorem oobTunedShift_def (d : PQDesign U) (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ)
    (s : Finset U) :
    oobTunedShift d x y μ s =
      (1 / (#(Finset.univ \ s) : ℝ)) *
        (d.condExpectQGivenS s (fun s₁ ↦
            ∑ i ∈ s \ s₁, ((1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) *
              μ (x i) s₁)) -
          ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i) := rfl

/-- OOB-tuned SRB predictor `\eqref{OOB-tuned}`, `μ̃(x, s) = μ̄(x, s) - τ_μ(s)`. -/
noncomputable def oobTunedPredictor (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) : ℝ :=
  srbPredictor d μ x₀ s - oobTunedShift d x y μ s

/-- Definitional unfolding of `oobTunedPredictor`. -/
theorem oobTunedPredictor_def (d : PQDesign U) (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ)
    (x₀ : X) (s : Finset U) :
    oobTunedPredictor d x y μ x₀ s = srbPredictor d μ x₀ s - oobTunedShift d x y μ s := rfl

/-- Horvitz-Thompson-type OOB classification accuracy estimator `\eqref{cls-est}`,
`Φ̊_w(s) = ∑_{i ∈ s} (π_i⁻¹ - 1) 1(y_i = ŷ_i)`. -/
noncomputable def oobAccuracyEstimator (d : PQDesign U) (y : U → Bool) (yHat : U → Bool)
    (s : Finset U) : ℝ :=
  ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * (if y i = yHat i then (1 : ℝ) else 0)

/-- Definitional unfolding of `oobAccuracyEstimator`. -/
theorem oobAccuracyEstimator_def (d : PQDesign U) (y : U → Bool) (yHat : U → Bool)
    (s : Finset U) :
    oobAccuracyEstimator d y yHat s =
      ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * (if y i = yHat i then (1 : ℝ) else 0) := rfl

/-- Out-of-sample total classification hits `Φ̊(R) = ∑_{i ∈ U \ s} 1(y_i = ŷ_i)`. -/
def outOfSampleAccuracyCount (y : U → Bool) (yHat : U → Bool) (s : Finset U) : ℝ :=
  ∑ i ∈ Finset.univ \ s, if y i = yHat i then (1 : ℝ) else 0

/-- Definitional unfolding of `outOfSampleAccuracyCount`. -/
theorem outOfSampleAccuracyCount_def (y : U → Bool) (yHat : U → Bool) (s : Finset U) :
    outOfSampleAccuracyCount y yHat s =
      ∑ i ∈ Finset.univ \ s, if y i = yHat i then (1 : ℝ) else 0 := rfl

/-- Out-of-sample classification accuracy `ϕ̊(R) = n_R⁻¹ Φ̊(R)`. -/
noncomputable def outOfSampleAccuracy (y : U → Bool) (yHat : U → Bool) (s : Finset U) : ℝ :=
  (1 / (#(Finset.univ \ s) : ℝ)) * outOfSampleAccuracyCount y yHat s

/-- Definitional unfolding of `outOfSampleAccuracy`. -/
theorem outOfSampleAccuracy_def (y : U → Bool) (yHat : U → Bool) (s : Finset U) :
    outOfSampleAccuracy y yHat s =
      (1 / (#(Finset.univ \ s) : ℝ)) * outOfSampleAccuracyCount y yHat s := rfl

end DesignPredictors

section SampleMean

/-- Sample mean `ȳ_s = (#s)⁻¹ ∑_{i ∈ s} y_i`. -/
noncomputable def sampleMean {U : Type*} (y : U → ℝ) (s : Finset U) : ℝ :=
  (1 / (#s : ℝ)) * ∑ i ∈ s, y i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {U : Type*} (y : U → ℝ) (s : Finset U) :
    sampleMean y s = (1 / (#s : ℝ)) * ∑ i ∈ s, y i := rfl

end SampleMean

section DesignPredictors

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- Residual-tuned SRB predictor (`designUnbiasML.tex:245`),
`μ̄(x, s) - ((#s)⁻¹ ∑_{k ∈ s} μ̄(x_k, s) - ȳ_s)`. -/
noncomputable def residTunedSRBPredictor (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) : ℝ :=
  srbPredictor d μ x₀ s -
    ((1 / (#s : ℝ)) * (∑ k ∈ s, srbPredictor d μ (x k) s) - sampleMean y s)

/-- Definitional unfolding of `residTunedSRBPredictor`. -/
theorem residTunedSRBPredictor_def (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) :
    residTunedSRBPredictor d x y μ x₀ s =
      srbPredictor d μ x₀ s -
        ((1 / (#s : ℝ)) * (∑ k ∈ s, srbPredictor d μ (x k) s) - sampleMean y s) := rfl

/-- OOB-tuned SRB predictor in the equal-probability SRS form (`designUnbiasML.tex:246`),
`μ̄(x, s) - ((#s)⁻¹ ∑_{k ∈ s} E_q[μ(x_k, s₁) | k ∈ s₂, s] - ȳ_s)`. -/
noncomputable def srsOOBTunedSRBPredictor (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) : ℝ :=
  srbPredictor d μ x₀ s -
    ((1 / (#s : ℝ)) * (∑ k ∈ s, d.condExpectQGivenOOB s k (fun s₁ ↦ μ (x k) s₁)) -
      sampleMean y s)

/-- Definitional unfolding of `srsOOBTunedSRBPredictor`. -/
theorem srsOOBTunedSRBPredictor_def (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (x₀ : X) (s : Finset U) :
    srsOOBTunedSRBPredictor d x y μ x₀ s =
      srbPredictor d μ x₀ s -
        ((1 / (#s : ℝ)) * (∑ k ∈ s, d.condExpectQGivenOOB s k (fun s₁ ↦ μ (x k) s₁)) -
          sampleMean y s) := rfl

end DesignPredictors

section MonteCarloPredictor

variable {U X : Type*} [DecidableEq U]

/-- Monte Carlo SRB probability `\eqref{OOB-SRB}` across `T` random training splits `splits`. -/
noncomputable def mcSRBPredictor {T : ℕ} (splits : Fin T → Finset U) (μ : X → Finset U → ℝ)
    (i : U) (x₀ : X) : ℝ :=
  (1 / ((Finset.univ.filter (fun t : Fin T ↦ i ∉ splits t)).card : ℝ)) *
    ∑ t : Fin T, if i ∉ splits t then μ x₀ (splits t) else 0

/-- Definitional unfolding of `mcSRBPredictor`. -/
theorem mcSRBPredictor_def {T : ℕ} (splits : Fin T → Finset U) (μ : X → Finset U → ℝ)
    (i : U) (x₀ : X) :
    mcSRBPredictor splits μ i x₀ =
      (1 / ((Finset.univ.filter (fun t : Fin T ↦ i ∉ splits t)).card : ℝ)) *
        ∑ t : Fin T, if i ∉ splits t then μ x₀ (splits t) else 0 := rfl

end MonteCarloPredictor

end Papers.arxiv_2606_28795
