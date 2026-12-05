module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Scalar Discounted LQR with Residual Two-Gain ReLU Controllers

This module formalizes Section 2 (plus the shared Eq. `\label{eq_bad_sets}` definitions from
Section 4) of Jhojan A. Rodriguez-Gil and César A. Uribe,
*Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR*
(`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`):

- Closed-loop scalar discrete-time dynamics `closedLoopNext`, trajectories `closedLoopTraj`,
  asymptotic stability `IsStabilizing`, discounted infinite-horizon cost-to-go `stateValue`, and
  expected cost `expectedCost`.
- Assumption 2 (`HasInitialMoments`) on the initial state distribution `ρ` with arbitrary
  strictly positive finite half-line second moments `σ₁Sq` and `σ₂Sq`, minimum and total
  second moments `minSecondMoment` ($\underline{\sigma}^2$) and `totalSecondMoment`
  ($\sigma_{\mathcal{D}}^2$), and the concrete two-point probability measure `twoPointMeasure`.
- Residual bias-free one-hidden-layer ReLU controllers `reluPolicy` (baseline linear gain `K₀`
  plus `residualReluPolicy` of width `m`), strict positive/negative neuron sign index sets
  `posIndexSet` and `negIndexSet`, residual gains `residualGains`, effective gains
  `effectiveGains` on `EuclideanSpace ℝ (Fin 2)`, equivalence with the piecewise-linear two-gain
  policy `twoGainPolicy` (`reluPolicy_eq_twoGainPolicy`), and universal two-gain representability
  for `m ≥ 2` (`exists_residual_realization`).
- The stability-margin set `stabilizingSet` ($\mathcal{K}_\delta$), safe set `safeSet`
  ($\mathcal{K}_{\overline{\delta}}$ with $\overline{\delta} = \delta/2$), uniform bounds
  `maxGainBound`, `maxStageCost`, `maxValueBound`, and asymptotic stability of every policy in
  `safeSet`.
- Shared problematic neuron index sets `initSmallWSet` ($\mathcal{S}_w$) and `initLargeVSet`
  ($\mathcal{S}_v$) and bad-set masses `initBadMassW` ($\mathcal{M}_w$) and `initBadMassV`
  ($\mathcal{M}_v$) from Eq. `\label{eq_bad_sets}`.

## Main declarations

- `Papers.«arxiv-2604.22138».twoGain`, `Papers.«arxiv-2604.22138».closedLoopNext`,
  `Papers.«arxiv-2604.22138».closedLoopTraj`, `Papers.«arxiv-2604.22138».IsStabilizing`,
  `Papers.«arxiv-2604.22138».stateValue`, `Papers.«arxiv-2604.22138».expectedCost`,
  `Papers.«arxiv-2604.22138».HasInitialMoments`,
  `Papers.«arxiv-2604.22138».minSecondMoment`,
  `Papers.«arxiv-2604.22138».totalSecondMoment`,
  `Papers.«arxiv-2604.22138».twoPointMeasure`,
  `Papers.«arxiv-2604.22138».hasInitialMoments_twoPointMeasure`.
- `Papers.«arxiv-2604.22138».residualReluPolicy`, `Papers.«arxiv-2604.22138».reluPolicy`,
  `Papers.«arxiv-2604.22138».posIndexSet`, `Papers.«arxiv-2604.22138».negIndexSet`,
  `Papers.«arxiv-2604.22138».residualGain1`, `Papers.«arxiv-2604.22138».residualGain2`,
  `Papers.«arxiv-2604.22138».residualGains`, `Papers.«arxiv-2604.22138».effectiveGain1`,
  `Papers.«arxiv-2604.22138».effectiveGain2`, `Papers.«arxiv-2604.22138».effectiveGains`,
  `Papers.«arxiv-2604.22138».twoGainPolicy`,
  `Papers.«arxiv-2604.22138».reluPolicy_eq_twoGainPolicy`,
  `Papers.«arxiv-2604.22138».exists_residual_realization`.
- `Papers.«arxiv-2604.22138».stabilizingSet`, `Papers.«arxiv-2604.22138».safeSet`,
  `Papers.«arxiv-2604.22138».maxGainBound`, `Papers.«arxiv-2604.22138».maxStageCost`,
  `Papers.«arxiv-2604.22138».maxValueBound`,
  `Papers.«arxiv-2604.22138».isStabilizing_twoGainPolicy_of_mem_safeSet`.
- `Papers.«arxiv-2604.22138».initSmallWSet`, `Papers.«arxiv-2604.22138».initSmallWSet_def`,
  `Papers.«arxiv-2604.22138».mem_initSmallWSet`, `Papers.«arxiv-2604.22138».initLargeVSet`,
  `Papers.«arxiv-2604.22138».initLargeVSet_def`, `Papers.«arxiv-2604.22138».mem_initLargeVSet`,
  `Papers.«arxiv-2604.22138».initBadMassW`, `Papers.«arxiv-2604.22138».initBadMassW_def`,
  `Papers.«arxiv-2604.22138».initBadMassW_eq_sum_ite`,
  `Papers.«arxiv-2604.22138».initBadMassW_nonneg`,
  `Papers.«arxiv-2604.22138».initBadMassV`, `Papers.«arxiv-2604.22138».initBadMassV_def`,
  `Papers.«arxiv-2604.22138».initBadMassV_eq_sum_ite`,
  `Papers.«arxiv-2604.22138».initBadMassV_nonneg`.

## Source correspondence

- `main.tex` (Section 2 `\label{section_problem_formulation}`):
  - Eq. `\label{eq_dynamics}`, `\label{eq_org_problem}`, `\label{eq_rl_theta_problem}`:
    `closedLoopNext`, `closedLoopTraj`, `IsStabilizing`, `stateValue`, `expectedCost`.
  - Assumption 2 `\label{assumption_initial_distribution}`: `HasInitialMoments`,
    `minSecondMoment`, `totalSecondMoment`, `HasInitialMoments.integrable_sq`,
    `HasInitialMoments.integral_sq_eq`.
  - Eq. `\label{eq_neural_cntr_def}`–`\label{eq_piecewise_controller}`: `residualReluPolicy`,
    `reluPolicy`, `posIndexSet`, `negIndexSet`, `residualGain1`, `residualGain2`,
    `residualGains`, `effectiveGain1`, `effectiveGain2`, `effectiveGains`, `twoGainPolicy`,
    `reluPolicy_eq_twoGainPolicy`, `exists_residual_realization`.
  - Stability-margin and safe sets `\mathcal{K}_\delta`, `\mathcal{K}_{\overline{\delta}}`:
    `stabilizingSet`, `safeSet`, `maxGainBound`, `maxStageCost`, `maxValueBound`,
    `isStabilizing_twoGainPolicy_of_mem_safeSet`.
- `main.tex` (Section 4 `\label{section_weights_level}`):
  - Eq. `\label{eq_bad_sets}`: `initSmallWSet`, `initSmallWSet_def`, `mem_initSmallWSet`,
    `initLargeVSet`, `initLargeVSet_def`, `mem_initLargeVSet`, `initBadMassW`, `initBadMassW_def`,
    `initBadMassW_eq_sum_ite`, `initBadMassW_nonneg`, `initBadMassV`, `initBadMassV_def`,
    `initBadMassV_eq_sum_ite`, `initBadMassV_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Matrix BigOperators

namespace Papers.arxiv_2604_22138

/-! ### Euclidean two-gain vectors -/

/-- Canonical embedding of a gain pair `(K₁, K₂) ∈ ℝ²` into `EuclideanSpace ℝ (Fin 2)`. -/
def twoGain (K₁ K₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![K₁, K₂]

/-- Defining formula for `twoGain`. -/
theorem twoGain_def (K₁ K₂ : ℝ) :
    twoGain K₁ K₂ = WithLp.toLp 2 ![K₁, K₂] := rfl

/-- First coordinate of `twoGain K₁ K₂`. -/
@[simp, grind =]
theorem twoGain_apply_zero (K₁ K₂ : ℝ) : twoGain K₁ K₂ 0 = K₁ := rfl

/-- Second coordinate of `twoGain K₁ K₂`. -/
@[simp, grind =]
theorem twoGain_apply_one (K₁ K₂ : ℝ) : twoGain K₁ K₂ 1 = K₂ := rfl

/-- Any element `μ : EuclideanSpace ℝ (Fin 2)` equals `twoGain (μ 0) (μ 1)`. -/
@[simp]
theorem twoGain_coords (μ : EuclideanSpace ℝ (Fin 2)) : twoGain (μ 0) (μ 1) = μ := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_sq_twoGain_eq (μ : EuclideanSpace ℝ (Fin 2)) :
    ‖μ‖ ^ 2 = μ 0 ^ 2 + μ 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem norm_sub_sq_eq (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖μ₁ - μ₂‖ ^ 2 = (μ₁ 0 - μ₂ 0) ^ 2 + (μ₁ 1 - μ₂ 1) ^ 2 := by
  rw [norm_sq_twoGain_eq]
  rfl

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin 2)` in coordinates. -/
theorem inner_twoGain_eq (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ μ₁ μ₂ = μ₁ 0 * μ₂ 0 + μ₁ 1 * μ₂ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### Scalar discrete-time LQR dynamics, costs, and initial-state moments -/

/-- One-step closed-loop scalar dynamics `x_{t+1} = a * x_t + b * μ(x_t)`. -/
def closedLoopNext (a b : ℝ) (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * x + b * μ x

/-- Defining formula for `closedLoopNext`. -/
theorem closedLoopNext_def (a b : ℝ) (μ : ℝ → ℝ) (x : ℝ) :
    closedLoopNext a b μ x = a * x + b * μ x := rfl

/-- Closed-loop state trajectory `x_t` starting from `x₀` under feedback law `μ`. -/
def closedLoopTraj (a b : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) : ℝ :=
  (closedLoopNext a b μ)^[t] x₀

/-- Defining formula for `closedLoopTraj`. -/
theorem closedLoopTraj_def (a b : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) :
    closedLoopTraj a b μ x₀ t = (closedLoopNext a b μ)^[t] x₀ := rfl

/-- Initial state `closedLoopTraj a b μ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem closedLoopTraj_zero (a b : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) :
    closedLoopTraj a b μ x₀ 0 = x₀ := rfl

/-- Step recurrence `closedLoopTraj a b μ x₀ (t + 1) = a * x_t + b * μ(x_t)`. -/
@[simp, grind =]
theorem closedLoopTraj_succ (a b : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) :
    closedLoopTraj a b μ x₀ (t + 1) =
      a * closedLoopTraj a b μ x₀ t + b * μ (closedLoopTraj a b μ x₀ t) := by
  rw [closedLoopTraj_def, Function.iterate_succ_apply', ← closedLoopTraj_def, closedLoopNext_def]

/-- A feedback law `μ : ℝ → ℝ` is stabilizing if `x_t → 0` for every initial state `x₀`. -/
def IsStabilizing (a b : ℝ) (μ : ℝ → ℝ) : Prop :=
  ∀ x₀ : ℝ, Tendsto (closedLoopTraj a b μ x₀) atTop (nhds 0)

/-- Defining formula for `IsStabilizing`. -/
theorem isStabilizing_def (a b : ℝ) (μ : ℝ → ℝ) :
    IsStabilizing a b μ = (∀ x₀ : ℝ, Tendsto (closedLoopTraj a b μ x₀) atTop (nhds 0)) := rfl

/-- Characterization of `IsStabilizing`. -/
@[simp, grind =]
theorem isStabilizing_iff (a b : ℝ) (μ : ℝ → ℝ) :
    IsStabilizing a b μ ↔ ∀ x₀ : ℝ, Tendsto (closedLoopTraj a b μ x₀) atTop (nhds 0) :=
  Iff.rfl

/-- Discounted state value function `J_μ(x₀) = ∑' t, γ^t * (q * x_t^2 + r * μ(x_t)^2)`. -/
def stateValue (a b q r γ : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * (q * closedLoopTraj a b μ x₀ t ^ 2 + r * μ (closedLoopTraj a b μ x₀ t) ^ 2)

/-- Defining formula for `stateValue`. -/
theorem stateValue_def (a b q r γ : ℝ) (μ : ℝ → ℝ) (x₀ : ℝ) :
    stateValue a b q r γ μ x₀ =
      ∑' t : ℕ, γ ^ t *
        (q * closedLoopTraj a b μ x₀ t ^ 2 + r * μ (closedLoopTraj a b μ x₀ t) ^ 2) := rfl

/-- Expected discounted LQR objective `𝓙_ρ(μ) = ∫ x₀, J_μ(x₀) ∂ρ`. -/
def expectedCost (a b q r γ : ℝ) (ρ : Measure ℝ) (μ : ℝ → ℝ) : ℝ :=
  ∫ x₀, stateValue a b q r γ μ x₀ ∂ρ

/-- Defining formula for `expectedCost`. -/
theorem expectedCost_def (a b q r γ : ℝ) (ρ : Measure ℝ) (μ : ℝ → ℝ) :
    expectedCost a b q r γ ρ μ = ∫ x₀, stateValue a b q r γ μ x₀ ∂ρ := rfl

/-- Assumption 2 (`assumption_initial_distribution`): the initial distribution `ρ` has finite,
strictly positive half-line second moments `σ₁Sq = ∫_{x ≥ 0} x^2 ∂ρ` and
`σ₂Sq = ∫_{x < 0} x^2 ∂ρ`. -/
def HasInitialMoments (ρ : Measure ℝ) (σ₁Sq σ₂Sq : ℝ) : Prop :=
  0 < σ₁Sq ∧ 0 < σ₂Sq ∧
    (∫ x in Ici (0 : ℝ), x ^ 2 ∂ρ = σ₁Sq) ∧
    (∫ x in Iio (0 : ℝ), x ^ 2 ∂ρ = σ₂Sq)

/-- Defining formula for `HasInitialMoments`. -/
theorem hasInitialMoments_def (ρ : Measure ℝ) (σ₁Sq σ₂Sq : ℝ) :
    HasInitialMoments ρ σ₁Sq σ₂Sq =
      (0 < σ₁Sq ∧ 0 < σ₂Sq ∧
        (∫ x in Ici (0 : ℝ), x ^ 2 ∂ρ = σ₁Sq) ∧
        (∫ x in Iio (0 : ℝ), x ^ 2 ∂ρ = σ₂Sq)) := rfl

/-- Characterization of `HasInitialMoments`. -/
@[simp, grind =]
theorem hasInitialMoments_iff (ρ : Measure ℝ) (σ₁Sq σ₂Sq : ℝ) :
    HasInitialMoments ρ σ₁Sq σ₂Sq ↔
      0 < σ₁Sq ∧ 0 < σ₂Sq ∧
        (∫ x in Ici (0 : ℝ), x ^ 2 ∂ρ = σ₁Sq) ∧
        (∫ x in Iio (0 : ℝ), x ^ 2 ∂ρ = σ₂Sq) := Iff.rfl

/-- Minimum half-line second moment `σ̲² = min {σ₁², σ₂²}`. -/
def minSecondMoment (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  min σ₁Sq σ₂Sq

/-- Defining formula for `minSecondMoment`. -/
theorem minSecondMoment_def (σ₁Sq σ₂Sq : ℝ) :
    minSecondMoment σ₁Sq σ₂Sq = min σ₁Sq σ₂Sq := rfl

/-- Positivity of `minSecondMoment σ₁Sq σ₂Sq` when `0 < σ₁Sq` and `0 < σ₂Sq`. -/
theorem minSecondMoment_pos {σ₁Sq σ₂Sq : ℝ} (h₁ : 0 < σ₁Sq) (h₂ : 0 < σ₂Sq) :
    0 < minSecondMoment σ₁Sq σ₂Sq :=
  lt_min h₁ h₂

/-- `minSecondMoment σ₁Sq σ₂Sq ≤ σ₁Sq`. -/
theorem minSecondMoment_le_left (σ₁Sq σ₂Sq : ℝ) :
    minSecondMoment σ₁Sq σ₂Sq ≤ σ₁Sq :=
  min_le_left σ₁Sq σ₂Sq

/-- `minSecondMoment σ₁Sq σ₂Sq ≤ σ₂Sq`. -/
theorem minSecondMoment_le_right (σ₁Sq σ₂Sq : ℝ) :
    minSecondMoment σ₁Sq σ₂Sq ≤ σ₂Sq :=
  min_le_right σ₁Sq σ₂Sq

/-- Total second moment `σ_𝒟² = σ₁² + σ₂²`. -/
def totalSecondMoment (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  σ₁Sq + σ₂Sq

/-- Defining formula for `totalSecondMoment`. -/
theorem totalSecondMoment_def (σ₁Sq σ₂Sq : ℝ) :
    totalSecondMoment σ₁Sq σ₂Sq = σ₁Sq + σ₂Sq := rfl

/-- Positivity of `totalSecondMoment σ₁Sq σ₂Sq` when `0 < σ₁Sq` and `0 < σ₂Sq`. -/
theorem totalSecondMoment_pos {σ₁Sq σ₂Sq : ℝ} (h₁ : 0 < σ₁Sq) (h₂ : 0 < σ₂Sq) :
    0 < totalSecondMoment σ₁Sq σ₂Sq :=
  add_pos h₁ h₂

/-- Positivity of `minSecondMoment σ₁Sq σ₂Sq` under `HasInitialMoments ρ σ₁Sq σ₂Sq`. -/
theorem HasInitialMoments.minSecondMoment_pos {ρ : Measure ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) : 0 < minSecondMoment σ₁Sq σ₂Sq :=
  _root_.Papers.arxiv_2604_22138.minSecondMoment_pos hρ.1 hρ.2.1

/-- Positivity of `totalSecondMoment σ₁Sq σ₂Sq` under `HasInitialMoments ρ σ₁Sq σ₂Sq`. -/
theorem HasInitialMoments.totalSecondMoment_pos {ρ : Measure ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) : 0 < totalSecondMoment σ₁Sq σ₂Sq :=
  _root_.Papers.arxiv_2604_22138.totalSecondMoment_pos hρ.1 hρ.2.1

/-- From `HasInitialMoments ρ σ₁Sq σ₂Sq`, `x ↦ x^2` is integrable on `[0, ∞)` and `(-∞, 0)`,
hence on all of `ℝ`. -/
theorem HasInitialMoments.integrable_sq {ρ : Measure ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) : Integrable (fun x : ℝ ↦ x ^ 2) ρ := by
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ici 0) ρ := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hρ.2.2.1] at h0
    exact hρ.1.ne' h0
  have h2 : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Iio 0) ρ := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hρ.2.2.2] at h0
    exact hρ.2.1.ne' h0
  have hunion : Ici (0 : ℝ) ∪ Iio (0 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Ici, mem_Iio, mem_univ, iff_true]
    exact le_or_gt 0 x
  rw [← integrableOn_univ, ← hunion]
  exact h1.union h2

/-- Total second moment `∫ x, x^2 ∂ρ = σ₁Sq + σ₂Sq` under `HasInitialMoments ρ σ₁Sq σ₂Sq`. -/
theorem HasInitialMoments.integral_sq_eq {ρ : Measure ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) : ∫ x : ℝ, x ^ 2 ∂ρ = σ₁Sq + σ₂Sq := by
  have hi := hρ.integrable_sq
  have hunion : Ici (0 : ℝ) ∪ Iio (0 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Ici, mem_Iio, mem_univ, iff_true]
    exact le_or_gt 0 x
  have hdisj : Disjoint (Ici (0 : ℝ)) (Iio 0) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    exact absurd (hx1.trans_lt hx2) (lt_irrefl 0)
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj measurableSet_Iio hi.integrableOn hi.integrableOn,
    hρ.2.2.1, hρ.2.2.2]

/-- Total second moment `∫ x, x^2 ∂ρ = totalSecondMoment σ₁Sq σ₂Sq`. -/
theorem HasInitialMoments.integral_sq_eq_totalSecondMoment {ρ : Measure ℝ} {σ₁Sq σ₂Sq : ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) :
    ∫ x : ℝ, x ^ 2 ∂ρ = totalSecondMoment σ₁Sq σ₂Sq :=
  hρ.integral_sq_eq

/-- Concrete two-point probability measure `(1 / 2) • δ_{x₁} + (1 / 2) • δ_{x₂}` on `ℝ`,
providing both balanced (`x₂ = -x₁`) and unbalanced (`x₂ ≠ -x₁`) instances of Assumption 2. -/
def twoPointMeasure (x₁ x₂ : ℝ) : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac x₁ + (1 / 2 : ENNReal) • Measure.dirac x₂

/-- Defining formula for `twoPointMeasure`. -/
theorem twoPointMeasure_def (x₁ x₂ : ℝ) :
    twoPointMeasure x₁ x₂ =
      (1 / 2 : ENNReal) • Measure.dirac x₁ + (1 / 2 : ENNReal) • Measure.dirac x₂ := rfl

/-- `twoPointMeasure x₁ x₂` is a probability measure for every `x₁, x₂ : ℝ`. -/
instance isProbabilityMeasure_twoPointMeasure (x₁ x₂ : ℝ) :
    IsProbabilityMeasure (twoPointMeasure x₁ x₂) where
  measure_univ := by
    rw [twoPointMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, smul_eq_mul, Pi.one_apply,
      mul_one]
    exact ENNReal.add_halves 1

/-- For every `x₁ > 0` and `x₂ < 0`, `twoPointMeasure x₁ x₂` satisfies
`HasInitialMoments (twoPointMeasure x₁ x₂) (x₁ ^ 2 / 2) (x₂ ^ 2 / 2)`. -/
theorem hasInitialMoments_twoPointMeasure {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 0) :
    HasInitialMoments (twoPointMeasure x₁ x₂) (x₁ ^ 2 / 2) (x₂ ^ 2 / 2) := by
  classical
  have hhalf_toReal : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by norm_num
  have h1 : 0 < x₁ ^ 2 / 2 := by positivity
  have h2 : 0 < x₂ ^ 2 / 2 := by
    have hx₂_sq : 0 < x₂ ^ 2 := sq_pos_of_neg hx₂
    positivity
  refine ⟨h1, h2, ?_, ?_⟩
  · have hpos_mem : x₁ ∈ Ici (0 : ℝ) := mem_Ici.mpr hx₁.le
    have hneg_not : x₂ ∉ Ici (0 : ℝ) := by
      rw [mem_Ici, not_le]
      exact hx₂
    have hrest : (twoPointMeasure x₁ x₂).restrict (Ici 0) =
        (1 / 2 : ENNReal) • Measure.dirac x₁ := by
      rw [twoPointMeasure_def, Measure.restrict_add, Measure.restrict_smul,
        Measure.restrict_smul, restrict_dirac' measurableSet_Ici,
        restrict_dirac' measurableSet_Ici]
      simp only [hpos_mem, hneg_not, ↓reduceIte, smul_zero, add_zero]
    rw [hrest, integral_smul_measure, integral_dirac, hhalf_toReal, smul_eq_mul]
    ring
  · have hpos_not : x₁ ∉ Iio (0 : ℝ) := by
      rw [mem_Iio, not_lt]
      exact hx₁.le
    have hneg_mem : x₂ ∈ Iio (0 : ℝ) := mem_Iio.mpr hx₂
    have hrest : (twoPointMeasure x₁ x₂).restrict (Iio 0) =
        (1 / 2 : ENNReal) • Measure.dirac x₂ := by
      rw [twoPointMeasure_def, Measure.restrict_add, Measure.restrict_smul,
        Measure.restrict_smul, restrict_dirac' measurableSet_Iio,
        restrict_dirac' measurableSet_Iio]
      simp only [hpos_not, hneg_mem, ↓reduceIte, smul_zero, zero_add]
    rw [hrest, integral_smul_measure, integral_dirac, hhalf_toReal, smul_eq_mul]
    ring

/-- Balanced concrete probability measure witness `twoPointMeasure 1 (-1)`. -/
theorem hasInitialMoments_twoPointMeasure_one_neg_one :
    HasInitialMoments (twoPointMeasure 1 (-1)) (1 / 2) (1 / 2) := by
  have h := hasInitialMoments_twoPointMeasure zero_lt_one (by norm_num : (-1 : ℝ) < 0)
  rwa [show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num, show (-1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num] at h

/-- Unbalanced concrete probability measure witness `twoPointMeasure 1 (-2)`. -/
theorem hasInitialMoments_twoPointMeasure_one_neg_two :
    HasInitialMoments (twoPointMeasure 1 (-2)) (1 / 2) 2 := by
  have h := hasInitialMoments_twoPointMeasure zero_lt_one (by norm_num : (-2 : ℝ) < 0)
  rwa [show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num, show (-2 : ℝ) ^ 2 / 2 = 2 by norm_num] at h

/-! ### Residual bias-free ReLU parameterization and two-gain representation -/

/-- Bias-free single-hidden-layer ReLU residual network
`μ̃_θ(x) = ∑ j, v_j * max 0 (w_j * x)`. -/
def residualReluPolicy {m : ℕ} (w v : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin m, v j * max 0 (w j * x)

/-- Defining formula for `residualReluPolicy`. -/
theorem residualReluPolicy_def {m : ℕ} (w v : Fin m → ℝ) (x : ℝ) :
    residualReluPolicy w v x = ∑ j : Fin m, v j * max 0 (w j * x) := rfl

/-- Residual bias-free single-hidden-layer ReLU controller
`μ_θ(x) = K₀ * x + ∑ j, v_j * max 0 (w_j * x)`. -/
def reluPolicy {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) (x : ℝ) : ℝ :=
  K₀ * x + residualReluPolicy w v x

/-- Defining formula for `reluPolicy`. -/
theorem reluPolicy_def {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) (x : ℝ) :
    reluPolicy K₀ w v x = K₀ * x + residualReluPolicy w v x := rfl

/-- Strictly positive-weight neuron index set `ℐ₁ = {j | 0 < w_j}`. -/
def posIndexSet {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ 0 < w j

/-- Strictly negative-weight neuron index set `ℐ₂ = {j | w_j < 0}`. -/
def negIndexSet {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ w j < 0

/-- Membership characterization for `posIndexSet`. -/
@[simp, grind =]
theorem mem_posIndexSet {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    j ∈ posIndexSet w ↔ 0 < w j := by
  simp [posIndexSet]

/-- Membership characterization for `negIndexSet`. -/
@[simp, grind =]
theorem mem_negIndexSet {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    j ∈ negIndexSet w ↔ w j < 0 := by
  simp [negIndexSet]

/-- `posIndexSet w` and `negIndexSet w` are disjoint for every weight vector `w`. -/
theorem disjoint_posIndexSet_negIndexSet {m : ℕ} (w : Fin m → ℝ) :
    Disjoint (posIndexSet w) (negIndexSet w) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_posIndexSet] at hj1
  rw [mem_negIndexSet] at hj2
  exact absurd (hj1.trans hj2) (lt_irrefl 0)

/-- Positive-half-line residual gain `K̃_{1,θ} = ∑_{j ∈ ℐ₁} v_j * w_j`. -/
def residualGain1 {m : ℕ} (w v : Fin m → ℝ) : ℝ :=
  ∑ j ∈ posIndexSet w, v j * w j

/-- Negative-half-line residual gain `K̃_{2,θ} = ∑_{j ∈ ℐ₂} v_j * w_j`. -/
def residualGain2 {m : ℕ} (w v : Fin m → ℝ) : ℝ :=
  ∑ j ∈ negIndexSet w, v j * w j

/-- Defining formula for `residualGain1`. -/
theorem residualGain1_def {m : ℕ} (w v : Fin m → ℝ) :
    residualGain1 w v = ∑ j ∈ posIndexSet w, v j * w j := rfl

/-- Defining formula for `residualGain2`. -/
theorem residualGain2_def {m : ℕ} (w v : Fin m → ℝ) :
    residualGain2 w v = ∑ j ∈ negIndexSet w, v j * w j := rfl

/-- Residual two-gain vector `K̃_θ = (K̃_{1,θ}, K̃_{2,θ}) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def residualGains {m : ℕ} (w v : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  twoGain (residualGain1 w v) (residualGain2 w v)

/-- Defining formula for `residualGains`. -/
theorem residualGains_def {m : ℕ} (w v : Fin m → ℝ) :
    residualGains w v = twoGain (residualGain1 w v) (residualGain2 w v) := rfl

/-- First coordinate of `residualGains w v`. -/
@[simp, grind =]
theorem residualGains_apply_zero {m : ℕ} (w v : Fin m → ℝ) :
    residualGains w v 0 = residualGain1 w v := rfl

/-- Second coordinate of `residualGains w v`. -/
@[simp, grind =]
theorem residualGains_apply_one {m : ℕ} (w v : Fin m → ℝ) :
    residualGains w v 1 = residualGain2 w v := rfl

/-- Positive-half-line effective gain `K_{1,θ} = K₀ + ∑_{j ∈ ℐ₁} v_j * w_j`. -/
def effectiveGain1 {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) : ℝ :=
  K₀ + residualGain1 w v

/-- Negative-half-line effective gain `K_{2,θ} = K₀ + ∑_{j ∈ ℐ₂} v_j * w_j`. -/
def effectiveGain2 {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) : ℝ :=
  K₀ + residualGain2 w v

/-- Defining formula for `effectiveGain1`. -/
theorem effectiveGain1_def {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGain1 K₀ w v = K₀ + residualGain1 w v := rfl

/-- Defining formula for `effectiveGain2`. -/
theorem effectiveGain2_def {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGain2 K₀ w v = K₀ + residualGain2 w v := rfl

/-- Effective two-gain vector `K_θ = (K_{1,θ}, K_{2,θ}) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def effectiveGains {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  twoGain (effectiveGain1 K₀ w v) (effectiveGain2 K₀ w v)

/-- Defining formula for `effectiveGains`. -/
theorem effectiveGains_def {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGains K₀ w v = twoGain (effectiveGain1 K₀ w v) (effectiveGain2 K₀ w v) := rfl

/-- First coordinate of `effectiveGains K₀ w v`. -/
@[simp, grind =]
theorem effectiveGains_apply_zero {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGains K₀ w v 0 = effectiveGain1 K₀ w v := rfl

/-- Second coordinate of `effectiveGains K₀ w v`. -/
@[simp, grind =]
theorem effectiveGains_apply_one {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGains K₀ w v 1 = effectiveGain2 K₀ w v := rfl

/-- Decomposition `effectiveGains K₀ w v = twoGain K₀ K₀ + residualGains w v`. -/
theorem effectiveGains_eq_add {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) :
    effectiveGains K₀ w v = twoGain K₀ K₀ + residualGains w v := by
  ext i
  fin_cases i <;> rfl

/-- Piecewise-linear two-gain policy `μ(x) = K₁ * x` for `x ≥ 0` and `K₂ * x` for `x < 0`. -/
def twoGainPolicy (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  if 0 ≤ x then μ 0 * x else μ 1 * x

/-- Defining formula for `twoGainPolicy`. -/
theorem twoGainPolicy_def (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    twoGainPolicy μ x = if 0 ≤ x then μ 0 * x else μ 1 * x := rfl

/-- Evaluation of `twoGainPolicy` on `x ≥ 0`. -/
@[simp]
theorem twoGainPolicy_of_nonneg (μ : EuclideanSpace ℝ (Fin 2)) {x : ℝ} (hx : 0 ≤ x) :
    twoGainPolicy μ x = μ 0 * x := by
  rw [twoGainPolicy_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Evaluation of `twoGainPolicy` on `x < 0`. -/
@[simp]
theorem twoGainPolicy_of_neg (μ : EuclideanSpace ℝ (Fin 2)) {x : ℝ} (hx : x < 0) :
    twoGainPolicy μ x = μ 1 * x := by
  rw [twoGainPolicy_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd hx (not_lt.mpr h)

/-- Continuity of `twoGainPolicy μ`. -/
theorem continuous_twoGainPolicy (μ : EuclideanSpace ℝ (Fin 2)) : Continuous (twoGainPolicy μ) := by
  have heq : twoGainPolicy μ = fun x : ℝ ↦ μ 0 * max 0 x - μ 1 * max 0 (-x) := by
    ext x
    rcases le_total 0 x with hx | hx
    · rw [twoGainPolicy_of_nonneg μ hx, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
      ring
    · rcases eq_or_lt_of_le hx with rfl | hneg
      · simp
      · rw [twoGainPolicy_of_neg μ hneg, max_eq_left hneg.le,
          max_eq_right (neg_nonneg.mpr hneg.le)]
        ring
  rw [heq]
  fun_prop

/-- Measurability of `twoGainPolicy μ`. -/
theorem measurable_twoGainPolicy (μ : EuclideanSpace ℝ (Fin 2)) : Measurable (twoGainPolicy μ) :=
  (continuous_twoGainPolicy μ).measurable

/-- Exact equivalence between the bias-free ReLU residual network and its two-gain
piecewise-linear representation:
`residualReluPolicy w v x = twoGainPolicy (residualGains w v) x` for every `x : ℝ`. -/
theorem residualReluPolicy_eq_twoGainPolicy {m : ℕ} (w v : Fin m → ℝ) (x : ℝ) :
    residualReluPolicy w v x = twoGainPolicy (residualGains w v) x := by
  rw [residualReluPolicy_def, twoGainPolicy_def]
  split_ifs with hx
  · rw [residualGains_apply_zero, residualGain1_def, Finset.sum_mul]
    have hterm : ∀ j : Fin m,
        v j * max 0 (w j * x) = if j ∈ posIndexSet w then v j * w j * x else 0 := by
      intro j
      split_ifs with hj
      · rw [mem_posIndexSet] at hj
        rw [max_eq_right (mul_nonneg hj.le hx), mul_assoc]
      · rw [mem_posIndexSet, not_lt] at hj
        rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg hj hx), mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter]
  · have hxneg : x < 0 := not_le.mp hx
    rw [residualGains_apply_one, residualGain2_def, Finset.sum_mul]
    have hterm : ∀ j : Fin m,
        v j * max 0 (w j * x) = if j ∈ negIndexSet w then v j * w j * x else 0 := by
      intro j
      split_ifs with hj
      · rw [mem_negIndexSet] at hj
        rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos hj.le hxneg.le), mul_assoc]
      · rw [mem_negIndexSet, not_lt] at hj
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hj hxneg.le), mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact equivalence between the residual ReLU network and its two-gain piecewise-linear
representation: `reluPolicy K₀ w v x = twoGainPolicy (effectiveGains K₀ w v) x` for every
`x : ℝ`. -/
theorem reluPolicy_eq_twoGainPolicy {m : ℕ} (K₀ : ℝ) (w v : Fin m → ℝ) (x : ℝ) :
    reluPolicy K₀ w v x = twoGainPolicy (effectiveGains K₀ w v) x := by
  rw [reluPolicy_def, residualReluPolicy_eq_twoGainPolicy, twoGainPolicy_def, twoGainPolicy_def]
  split_ifs with hx
  · simp only [effectiveGains_apply_zero, effectiveGain1_def, residualGains_apply_zero]
    ring
  · simp only [effectiveGains_apply_one, effectiveGain2_def, residualGains_apply_one]
    ring

/-- For width `m ≥ 2`, any target two-gain vector `twoGain K₁ K₂` (in particular the optimal
linear controller `(K⋆, K⋆)`) is representable by the residual ReLU parameterization around any
baseline linear gain `K₀`. -/
theorem exists_residual_realization {m : ℕ} (hm : 2 ≤ m) (K₀ K₁ K₂ : ℝ) :
    ∃ w v : Fin m → ℝ, effectiveGains K₀ w v = twoGain K₁ K₂ := by
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  have hne : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  let w : Fin m → ℝ := fun j ↦ if j = j₀ then 1 else if j = j₁ then -1 else 0
  let v : Fin m → ℝ := fun j ↦ if j = j₀ then K₁ - K₀ else if j = j₁ then K₀ - K₂ else 0
  refine ⟨w, v, ?_⟩
  have hpos : posIndexSet w = {j₀} := by
    ext j
    rw [mem_posIndexSet, Finset.mem_singleton]
    dsimp [w]
    split_ifs with h0
    · simp [h0]
    · simp [h0]
    · simp [h0]
  have hneg : negIndexSet w = {j₁} := by
    ext j
    rw [mem_negIndexSet, Finset.mem_singleton]
    dsimp [w]
    split_ifs with h0 h1
    · subst h0
      exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h hne.symm⟩
    · simp [h1]
    · simp [h1]
  have hg1 : effectiveGain1 K₀ w v = K₁ := by
    rw [effectiveGain1_def, residualGain1_def, hpos, Finset.sum_singleton]
    dsimp [w, v]
    simp
  have hg2 : effectiveGain2 K₀ w v = K₂ := by
    rw [effectiveGain2_def, residualGain2_def, hneg, Finset.sum_singleton]
    dsimp [w, v]
    simp only [hne, ↓reduceIte]
    ring
  rw [effectiveGains_def, hg1, hg2]

/-! ### Stability-margin sets and uniform gain/value bounds -/

/-- Stability-margin set `𝒦_δ = {μ | |a + b * K₁| ≤ 1 - δ ∧ |a + b * K₂| ≤ 1 - δ}`. -/
def stabilizingSet (a b δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {μ | |a + b * μ 0| ≤ 1 - δ ∧ |a + b * μ 1| ≤ 1 - δ}

/-- Defining formula for `stabilizingSet`. -/
theorem stabilizingSet_def (a b δ : ℝ) :
    stabilizingSet a b δ = {μ | |a + b * μ 0| ≤ 1 - δ ∧ |a + b * μ 1| ≤ 1 - δ} := rfl

/-- Membership characterization for `stabilizingSet`. -/
@[simp, grind =]
theorem mem_stabilizingSet {a b δ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)} :
    μ ∈ stabilizingSet a b δ ↔ |a + b * μ 0| ≤ 1 - δ ∧ |a + b * μ 1| ≤ 1 - δ :=
  Iff.rfl

/-- Safe set `𝒦_{δ/2}` serving as the stability buffer during training. -/
def safeSet (a b δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  stabilizingSet a b (δ / 2)

/-- Defining formula for `safeSet`. -/
theorem safeSet_def (a b δ : ℝ) :
    safeSet a b δ = stabilizingSet a b (δ / 2) := rfl

/-- Membership characterization for `safeSet`. -/
@[simp, grind =]
theorem mem_safeSet {a b δ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)} :
    μ ∈ safeSet a b δ ↔ |a + b * μ 0| ≤ 1 - δ / 2 ∧ |a + b * μ 1| ≤ 1 - δ / 2 :=
  Iff.rfl

/-- For `δ ≥ 0`, `𝒦_δ ⊆ 𝒦_{δ/2}`. -/
theorem stabilizingSet_subset_safeSet {a b δ : ℝ} (hδ : 0 ≤ δ) :
    stabilizingSet a b δ ⊆ safeSet a b δ := by
  intro μ hμ
  rw [mem_stabilizingSet] at hμ
  rw [mem_safeSet]
  exact ⟨hμ.1.trans (by linarith), hμ.2.trans (by linarith)⟩

/-- Antitonicity of `stabilizingSet a b δ` in the stability margin `δ`: if `δ₁ ≤ δ₂`, then
`stabilizingSet a b δ₂ ⊆ stabilizingSet a b δ₁`. -/
theorem stabilizingSet_mono {a b δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    stabilizingSet a b δ₂ ⊆ stabilizingSet a b δ₁ := by
  intro μ hμ
  rw [mem_stabilizingSet] at hμ ⊢
  exact ⟨hμ.1.trans (by linarith), hμ.2.trans (by linarith)⟩

/-- Exact identification `stabilizingSet a b δ = safeSet a b (2 * δ)`. -/
theorem stabilizingSet_eq_safeSet_two_mul (a b δ : ℝ) :
    stabilizingSet a b δ = safeSet a b (2 * δ) := by
  ext μ
  simp only [mem_stabilizingSet, mem_safeSet]
  have h2 : (2 * δ) / 2 = δ := by ring
  rw [h2]

/-- Convexity of `stabilizingSet a b δ`. -/
theorem convex_stabilizingSet (a b δ : ℝ) : Convex ℝ (stabilizingSet a b δ) := by
  intro μ₁ hμ₁ μ₂ hμ₂ u v hu hv huv
  rw [mem_stabilizingSet] at hμ₁ hμ₂ ⊢
  have hcomb (i : Fin 2) (hi1 : |a + b * μ₁ i| ≤ 1 - δ) (hi2 : |a + b * μ₂ i| ≤ 1 - δ) :
      |a + b * (u • μ₁ + v • μ₂) i| ≤ 1 - δ := by
    have hid : a + b * (u • μ₁ + v • μ₂) i =
        u * (a + b * μ₁ i) + v * (a + b * μ₂ i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        a + b * (u * μ₁ i + v * μ₂ i)
            = (u + v) * a + u * (b * μ₁ i) + v * (b * μ₂ i) := by rw [huv]; ring
        _ = u * (a + b * μ₁ i) + v * (a + b * μ₂ i) := by ring
    rw [hid]
    calc
      |u * (a + b * μ₁ i) + v * (a + b * μ₂ i)|
          ≤ |u * (a + b * μ₁ i)| + |v * (a + b * μ₂ i)| := abs_add_le _ _
      _ = u * |a + b * μ₁ i| + v * |a + b * μ₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * (1 - δ) + v * (1 - δ) := by gcongr
      _ = 1 - δ := by rw [← add_mul, huv, one_mul]
  exact ⟨hcomb 0 hμ₁.1 hμ₂.1, hcomb 1 hμ₁.2 hμ₂.2⟩

/-- Convexity of `safeSet a b δ`. -/
theorem convex_safeSet (a b δ : ℝ) : Convex ℝ (safeSet a b δ) :=
  convex_stabilizingSet a b (δ / 2)

/-- Maximum feedback gain magnitude `K_max = (|a| + 1 - δ / 2) / |b|` on `safeSet a b δ`. -/
def maxGainBound (a b δ : ℝ) : ℝ :=
  (|a| + (1 - δ / 2)) / |b|

/-- Defining formula for `maxGainBound`. -/
theorem maxGainBound_def (a b δ : ℝ) :
    maxGainBound a b δ = (|a| + (1 - δ / 2)) / |b| := rfl

/-- Stage-cost upper bound `φ_max = q + r * K_max^2` on `safeSet a b δ`. -/
def maxStageCost (a b q r δ : ℝ) : ℝ :=
  q + r * maxGainBound a b δ ^ 2

/-- Defining formula for `maxStageCost`. -/
theorem maxStageCost_def (a b q r δ : ℝ) :
    maxStageCost a b q r δ = q + r * maxGainBound a b δ ^ 2 := rfl

/-- Value-coefficient upper bound `P_max = φ_max / (1 - γ * (1 - δ / 2)^2)` on `safeSet a b δ`. -/
def maxValueBound (a b q r γ δ : ℝ) : ℝ :=
  maxStageCost a b q r δ / (1 - γ * (1 - δ / 2) ^ 2)

/-- Defining formula for `maxValueBound`. -/
theorem maxValueBound_def (a b q r γ δ : ℝ) :
    maxValueBound a b q r γ δ = maxStageCost a b q r δ / (1 - γ * (1 - δ / 2) ^ 2) := rfl

/-- Every policy in `safeSet a b δ` has `|μ i| ≤ maxGainBound a b δ` when `b ≠ 0`. -/
theorem abs_gain_le_maxGainBound {a b δ : ℝ} (hb : b ≠ 0) {μ : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ∈ safeSet a b δ) :
    |μ 0| ≤ maxGainBound a b δ ∧ |μ 1| ≤ maxGainBound a b δ := by
  rw [mem_safeSet] at hμ
  rw [maxGainBound_def]
  have hbpos : 0 < |b| := abs_pos.mpr hb
  have bound (K : ℝ) (hK : |a + b * K| ≤ 1 - δ / 2) : |K| ≤ (|a| + (1 - δ / 2)) / |b| := by
    have h1 : |b| * |K| ≤ |a| + (1 - δ / 2) := by
      calc
        |b| * |K| = |b * K| := (abs_mul b K).symm
        _ = |(a + b * K) - a| := by ring_nf
        _ ≤ |a + b * K| + |a| := abs_sub _ _
        _ ≤ (1 - δ / 2) + |a| := by linarith
        _ = |a| + (1 - δ / 2) := add_comm _ _
    exact (le_div_iff₀ hbpos).mpr (by linarith)
  exact ⟨bound (μ 0) hμ.1, bound (μ 1) hμ.2⟩

/-- Closed-loop contraction factor bound for `twoGainPolicy μ`. -/
theorem abs_closedLoopNext_twoGainPolicy_le {a b M : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |a + b * μ 0| ≤ M) (h1 : |a + b * μ 1| ≤ M) (x : ℝ) :
    |closedLoopNext a b (twoGainPolicy μ) x| ≤ M * |x| := by
  rw [closedLoopNext_def, twoGainPolicy_def]
  split_ifs with hx
  · rw [show a * x + b * (μ 0 * x) = (a + b * μ 0) * x by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg x)
  · rw [show a * x + b * (μ 1 * x) = (a + b * μ 1) * x by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)

/-- State trajectory bound `|x_t| ≤ M^t * |x₀|` for `twoGainPolicy μ`. -/
theorem abs_closedLoopTraj_twoGainPolicy_le {a b M : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |a + b * μ 0| ≤ M) (h1 : |a + b * μ 1| ≤ M) (x₀ : ℝ) (t : ℕ) :
    |closedLoopTraj a b (twoGainPolicy μ) x₀ t| ≤ M ^ t * |x₀| := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [closedLoopTraj_def, Function.iterate_succ_apply', ← closedLoopTraj_def, pow_succ']
    refine (abs_closedLoopNext_twoGainPolicy_le h0 h1 _).trans ?_
    have hM : 0 ≤ M := (abs_nonneg _).trans h0
    calc
      M * |closedLoopTraj a b (twoGainPolicy μ) x₀ t| ≤ M * (M ^ t * |x₀|) :=
        mul_le_mul_of_nonneg_left ih hM
      _ = M * M ^ t * |x₀| := by ring

/-- Every two-gain policy with `|a + b * μ 0| < 1` and `|a + b * μ 1| < 1` (in particular every
policy in `safeSet a b δ` with `δ > 0`) is stabilizing. -/
theorem isStabilizing_twoGainPolicy_of_abs_lt_one {a b : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |a + b * μ 0| < 1) (h1 : |a + b * μ 1| < 1) :
    IsStabilizing a b (twoGainPolicy μ) := by
  intro x₀
  set M := max |a + b * μ 0| |a + b * μ 1|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hM1 : M < 1 := max_lt h0 h1
  have hbound : ∀ t : ℕ, ‖closedLoopTraj a b (twoGainPolicy μ) x₀ t‖ ≤ M ^ t * |x₀| := fun t ↦
    abs_closedLoopTraj_twoGainPolicy_le (le_max_left _ _) (le_max_right _ _) x₀ t
  have hlim : Tendsto (fun t : ℕ ↦ M ^ t * |x₀|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hM1).mul_const |x₀|
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim)

/-- Every policy in `safeSet a b δ` (for `0 < δ`) is stabilizing. -/
theorem isStabilizing_twoGainPolicy_of_mem_safeSet {a b δ : ℝ} (hδ0 : 0 < δ)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    IsStabilizing a b (twoGainPolicy μ) := by
  rw [mem_safeSet] at hμ
  exact isStabilizing_twoGainPolicy_of_abs_lt_one (by linarith [hμ.1]) (by linarith [hμ.2])

/-! ### Potentially problematic neuron sets and bad-set masses (`eq_bad_sets`) -/

/-- Small initial first-layer weight index set `𝓢_w = {j | |w_{j,0}| ≤ τ_w / √m}`. -/
def initSmallWSet {m : ℕ} (w₀ : Fin m → ℝ) (τ_w : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ |w₀ j| ≤ τ_w / Real.sqrt m

/-- Defining formula for `initSmallWSet`. -/
theorem initSmallWSet_def {m : ℕ} (w₀ : Fin m → ℝ) (τ_w : ℝ) :
    initSmallWSet w₀ τ_w = Finset.univ.filter fun j ↦ |w₀ j| ≤ τ_w / Real.sqrt m := rfl

/-- Membership characterization for `initSmallWSet`. -/
@[simp, grind =]
theorem mem_initSmallWSet {m : ℕ} (w₀ : Fin m → ℝ) (τ_w : ℝ) (j : Fin m) :
    j ∈ initSmallWSet w₀ τ_w ↔ |w₀ j| ≤ τ_w / Real.sqrt m := by
  simp [initSmallWSet]

/-- Large initial second-layer weight index set `𝓢_v = {j | V / √m < |v_{j,0}|}`. -/
def initLargeVSet {m : ℕ} (v₀ : Fin m → ℝ) (V : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ V / Real.sqrt m < |v₀ j|

/-- Defining formula for `initLargeVSet`. -/
theorem initLargeVSet_def {m : ℕ} (v₀ : Fin m → ℝ) (V : ℝ) :
    initLargeVSet v₀ V = Finset.univ.filter fun j ↦ V / Real.sqrt m < |v₀ j| := rfl

/-- Membership characterization for `initLargeVSet`. -/
@[simp, grind =]
theorem mem_initLargeVSet {m : ℕ} (v₀ : Fin m → ℝ) (V : ℝ) (j : Fin m) :
    j ∈ initLargeVSet v₀ V ↔ V / Real.sqrt m < |v₀ j| := by
  simp [initLargeVSet]

/-- Initial small-`w` bad-set mass `𝓜_w = ∑_{j ∈ 𝓢_w} (w_{j,0}^2 + v_{j,0}^2)`. -/
def initBadMassW {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ_w : ℝ) : ℝ :=
  ∑ j ∈ initSmallWSet w₀ τ_w, (w₀ j ^ 2 + v₀ j ^ 2)

/-- Defining formula for `initBadMassW`. -/
theorem initBadMassW_def {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ_w : ℝ) :
    initBadMassW w₀ v₀ τ_w = ∑ j ∈ initSmallWSet w₀ τ_w, (w₀ j ^ 2 + v₀ j ^ 2) := rfl

/-- Sum-of-indicators expression for `initBadMassW`. -/
theorem initBadMassW_eq_sum_ite {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ_w : ℝ) :
    initBadMassW w₀ v₀ τ_w =
      ∑ j : Fin m, if |w₀ j| ≤ τ_w / Real.sqrt m then w₀ j ^ 2 + v₀ j ^ 2 else 0 := by
  rw [initBadMassW_def, initSmallWSet_def, Finset.sum_filter]

/-- Nonnegativity of `initBadMassW`. -/
theorem initBadMassW_nonneg {m : ℕ} (w₀ v₀ : Fin m → ℝ) (τ_w : ℝ) :
    0 ≤ initBadMassW w₀ v₀ τ_w := by
  rw [initBadMassW_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Initial large-`v` bad-set mass `𝓜_v = ∑_{j ∈ 𝓢_v} (w_{j,0}^2 + v_{j,0}^2)`. -/
def initBadMassV {m : ℕ} (w₀ v₀ : Fin m → ℝ) (V : ℝ) : ℝ :=
  ∑ j ∈ initLargeVSet v₀ V, (w₀ j ^ 2 + v₀ j ^ 2)

/-- Defining formula for `initBadMassV`. -/
theorem initBadMassV_def {m : ℕ} (w₀ v₀ : Fin m → ℝ) (V : ℝ) :
    initBadMassV w₀ v₀ V = ∑ j ∈ initLargeVSet v₀ V, (w₀ j ^ 2 + v₀ j ^ 2) := rfl

/-- Sum-of-indicators expression for `initBadMassV`. -/
theorem initBadMassV_eq_sum_ite {m : ℕ} (w₀ v₀ : Fin m → ℝ) (V : ℝ) :
    initBadMassV w₀ v₀ V =
      ∑ j : Fin m, if V / Real.sqrt m < |v₀ j| then w₀ j ^ 2 + v₀ j ^ 2 else 0 := by
  rw [initBadMassV_def, initLargeVSet_def, Finset.sum_filter]

/-- Nonnegativity of `initBadMassV`. -/
theorem initBadMassV_nonneg {m : ℕ} (w₀ v₀ : Fin m → ℝ) (V : ℝ) :
    0 ≤ initBadMassV w₀ v₀ V := by
  rw [initBadMassV_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

end Papers.arxiv_2604_22138
