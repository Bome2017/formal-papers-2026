module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cuong Le, Thang X. Vu, Stefano Andrenacci,
   Symeon Chatzinotas, "Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability
   and Flexibility", arXiv:2601.13883 (v1), https://arxiv.org/abs/2601.13883. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.PerformanceDifference
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted Occupancy Measures, Constraint Handling, and Lagrangian Relaxation

Formalization of Section III-D (Constraint Handling, Proposition 1, Eqs. (12)–(18)) of Cuong Le,
Thang X. Vu, Stefano Andrenacci, and Symeon Chatzinotas, *"Constrained MARL for Coexisting TN-NTN
Resource Allocation: Scalability and Flexibility"* (`arXiv:2601.13883v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All MDP objects are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers: `PMF`, `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.stateOccupancy`,
`ProbabilityTheory.policyOccupancyFlow`, `ProbabilityTheory.discountedStateDist`, and
`ProbabilityTheory.randPolicyValue`.

## Main declarations

- `Papers.arxiv_2601_13883.stateDistAt`, `stateDistAt_zero`, `stateDistAt_succ`,
  `toReal_stateDistAt_succ`, `summable_pow_mul_stateDistAt`: finite-step marginal state
  distributions via iterated `PMF.bind`.
- `Papers.arxiv_2601_13883.stageExpect`, `discountedExpect`, `occupancyExpect`,
  `summable_pow_mul_stageExpect`: stage, infinite-horizon discounted, and occupancy-measure
  expectations.
- `Papers.arxiv_2601_13883.tsum_pow_mul_stateDistAt_eq_stateOccupancy`,
  `discountedStateDist_eq_tsum`, `isProbDist_discountedStateDist`, `discountedOccupancyPMF`,
  `toReal_discountedOccupancyPMF_apply`, `discountedExpect_eq_sum_policyOccupancyFlow`,
  `discountedExpect_eq_sum_randPolicyValue`: bridge to `ProbabilityTheory` MDP occupancy theory.
- `Papers.arxiv_2601_13883.proposition1_discounted_to_avg`,
  `mul_discountedExpect_eq_occupancyExpect`: Proposition 1 (Eq. (12)).
- `Papers.arxiv_2601_13883.avgCostConstraint_iff_discountedCostConstraint`,
  `stepwise_qos_of_avgCost_le_zero`: average-cost vs. discounted-cost equivalence and stepwise
  QoS guarantee (Eqs. (13)–(14)).
- `Papers.arxiv_2601_13883.lagrangianObj`, `penalizedReward`,
  `lagrangianObj_eq_sub_occupancyExpect`, `lagrangianObj_eq_discountedExpect_penalizedReward`,
  `discountedExpect_le_lagrangianObj_of_feasible`, `hasDerivAt_lagrangianObj_lambda`,
  `dualMultiplierUpdate`, `le_dualMultiplierUpdate`,
  `occupancyExpect_cost_le_of_lagrangian_max`: Lagrangian relaxation and dual updates
  (Eqs. (15)–(18)).

## Source correspondence

- `Mainfile.tex`, Section III-D:
  - Proposition 1 / Eq. (12):
    `proposition1_discounted_to_avg`, `discountedOccupancyPMF`, `discountedStateDist_eq_tsum`.
  - Eq. (13) and Eq. (14):
    `avgCostConstraint_iff_discountedCostConstraint`, `stepwise_qos_of_avgCost_le_zero`.
  - Eq. (15) and Eq. (16):
    `lagrangianObj`, `penalizedReward`, `lagrangianObj_eq_sub_occupancyExpect`,
    `lagrangianObj_eq_discountedExpect_penalizedReward`,
    `discountedExpect_le_lagrangianObj_of_feasible`,
    `occupancyExpect_cost_le_of_lagrangian_max`.
  - Eq. (17) and Eq. (18):
    `dualMultiplierUpdate`, `le_dualMultiplierUpdate`, `hasDerivAt_lagrangianObj_lambda`.

## Formalization Notes

- **Stationary state-conditioned policies**: Policies are formalized as stationary
  state-conditioned distributions `π : S → PMF A` matching the formal equations in
  `Mainfile.tex:127, 169, 277–309` rather than observation-history Dec-POMDP policies mentioned
  in the prose (`Mainfile.tex:121–126, 161–169`; no observation emission kernel is specified in
  the paper, and state-occupancy identities require Markov state-conditioned policies).
- **Finite vs. continuous state spaces**: This module develops the finite-state (`[Fintype S]`)
  formulation via `PaperLib.Probability.Decision.MarkovDecisionProcess`; the general
  measurable-state extension (covering continuous complex channel states `ChannelState`) is
  established in `Papers/arxiv_2601_13883/ContinuousStateMDP.lean`.
-/

public section
noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_13883

/-! ### 1. Finite-Step State Distribution via `PMF.bind` -/

section StateDistAt

variable {S A : Type*}

/-- Marginal state distribution at step `t` under transition kernel `P`, initial state
distribution `μ`, and stationary randomized policy `π`, defined by iterated `PMF.bind`. -/
def stateDistAt (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) : ℕ → PMF S
  | 0 => μ
  | t + 1 => (stateDistAt P μ π t).bind fun s ↦ (π s).bind fun a ↦ P s a

/-- At time step zero, `stateDistAt` equals the initial state distribution `μ`. -/
@[simp]
theorem stateDistAt_zero (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) :
    stateDistAt P μ π 0 = μ := by rfl

/-- One-step recursion for `stateDistAt` via `PMF.bind`. -/
@[simp]
theorem stateDistAt_succ (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (t : ℕ) :
    stateDistAt P μ π (t + 1) =
      (stateDistAt P μ π t).bind fun s ↦ (π s).bind fun a ↦ P s a := by rfl

private lemma pmf_toReal_le_one {X : Type*} (p : PMF X) (x : X) : (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x)

/-- For `0 ≤ γ < 1`, the discounted state-visitation series
`t ↦ γ ^ t * (stateDistAt P μ π t s).toReal` is summable for every state `s`. -/
theorem summable_pow_mul_stateDistAt (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Summable fun t : ℕ ↦ γ ^ t * (stateDistAt P μ π t s).toReal := by
  refine Summable.of_nonneg_of_le (f := fun t : ℕ ↦ γ ^ t)
    (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) ENNReal.toReal_nonneg)
    (fun t ↦ ?_) (summable_geometric_of_lt_one hγ₀ hγ₁)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (pmf_toReal_le_one _ _) (pow_nonneg hγ₀ t)

/-- Real-valued Chapman–Kolmogorov one-step recursion for the marginal state probabilities of
`stateDistAt`. -/
theorem toReal_stateDistAt_succ [Fintype S] [Fintype A]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (t : ℕ) (s' : S) :
    (stateDistAt P μ π (t + 1) s').toReal =
      ∑ s : S, ∑ a : A,
        (stateDistAt P μ π t s).toReal * (π s a).toReal * (P s a s').toReal := by
  rw [stateDistAt_succ, PMF.bind_apply, tsum_fintype]
  have hne : ∀ s : S, stateDistAt P μ π t s * ((π s).bind fun a ↦ P s a) s' ≠ ⊤ := fun s ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum fun s _ ↦ hne s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype]
  have hne' : ∀ a : A, π s a * P s a s' ≠ ⊤ := fun a ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum fun a _ ↦ hne' a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]

end StateDistAt

/-! ### 2. Stage Expectations, Discounted Returns, and Bridge to `PaperLib` -/

section ExpectationsAndBridge

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Single-stage expected value of a state-action function `f` at time step `t`. -/
def stageExpect (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (f : S → A → ℝ) (t : ℕ) : ℝ :=
  ∑ s : S, ∑ a : A, (stateDistAt P μ π t s).toReal * (π s a).toReal * f s a

/-- Definitional equality for `stageExpect`. -/
theorem stageExpect_def (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (f : S → A → ℝ) :
    stageExpect P μ π f =
      fun t ↦ ∑ s : S, ∑ a : A, (stateDistAt P μ π t s).toReal * (π s a).toReal * f s a := by
  rfl

/-- Applied evaluation formula for `stageExpect`. -/
@[simp]
theorem stageExpect_apply (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    (f : S → A → ℝ) (t : ℕ) :
    stageExpect P μ π f t =
      ∑ s : S, ∑ a : A, (stateDistAt P μ π t s).toReal * (π s a).toReal * f s a := by rfl

/-- Infinite-horizon `γ`-discounted expected sum of a state-action function `f`. -/
def discountedExpect (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    (γ : ℝ) (f : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * stageExpect P μ π f t

/-- Definitional equality for `discountedExpect`. -/
theorem discountedExpect_def (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (γ : ℝ) :
    discountedExpect P μ π γ = fun f ↦ ∑' t : ℕ, γ ^ t * stageExpect P μ π f t := by rfl

/-- Applied evaluation formula for `discountedExpect`. -/
theorem discountedExpect_apply (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    (γ : ℝ) (f : S → A → ℝ) :
    discountedExpect P μ π γ f = ∑' t : ℕ, γ ^ t * stageExpect P μ π f t := by rfl

/-- Expectation of `f` under state distribution `d` and stationary randomized policy `π`. -/
def occupancyExpect (d : PMF S) (π : S → PMF A) (f : S → A → ℝ) : ℝ :=
  ∑ s : S, ∑ a : A, (d s).toReal * (π s a).toReal * f s a

/-- Definitional equality for `occupancyExpect`. -/
theorem occupancyExpect_def (d : PMF S) (π : S → PMF A) :
    occupancyExpect d π = fun f ↦ ∑ s : S, ∑ a : A, (d s).toReal * (π s a).toReal * f s a := by
  rfl

/-- Applied evaluation formula for `occupancyExpect`. -/
@[simp]
theorem occupancyExpect_apply (d : PMF S) (π : S → PMF A) (f : S → A → ℝ) :
    occupancyExpect d π f = ∑ s : S, ∑ a : A, (d s).toReal * (π s a).toReal * f s a := by rfl

/-- Nonnegativity of `occupancyExpect` for a pointwise nonnegative state-action function `f`. -/
theorem occupancyExpect_nonneg (d : PMF S) (π : S → PMF A) {f : S → A → ℝ}
    (hf : ∀ s a, 0 ≤ f s a) : 0 ≤ occupancyExpect d π f := by
  rw [occupancyExpect_apply]
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hf s a)

/-- For `0 ≤ γ < 1`, the discounted stage-expectation series is summable for any `f`. -/
theorem summable_pow_mul_stageExpect (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ) :
    Summable fun t : ℕ ↦ γ ^ t * stageExpect P μ π f t := by
  have hfun : (fun t : ℕ ↦ γ ^ t * stageExpect P μ π f t) =
      fun t : ℕ ↦ ∑ s : S, ∑ a : A,
        (γ ^ t * (stateDistAt P μ π t s).toReal) * ((π s a).toReal * f s a) := by
    funext t
    rw [stageExpect_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfun]
  exact summable_sum fun s _ ↦ summable_sum fun a _ ↦
    (summable_pow_mul_stateDistAt P μ π hγ₀ hγ₁ s).mul_right ((π s a).toReal * f s a)

/-- The infinite-horizon discounted state-visitation series equals the unique fixed point
`ProbabilityTheory.stateOccupancy` of the occupancy adjoint operator. -/
theorem tsum_pow_mul_stateDistAt_eq_stateOccupancy
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (∑' t : ℕ, γ ^ t * (stateDistAt P μ π t s).toReal) =
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μ.toProbDist π s := by
  let ρ : S → ℝ := fun x ↦ ∑' t : ℕ, γ ^ t * (stateDistAt P μ π t x).toReal
  suffices hρ : ρ = ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μ.toProbDist π from
    congr_fun hρ s
  apply ProbabilityTheory.stateOccupancy_unique
  funext s'
  rw [ProbabilityTheory.occupancyAdjointOp_apply, PMF.toProbDist_apply]
  have hsplit : ρ s' = (μ s').toReal +
      ∑' t : ℕ, γ ^ (t + 1) * (stateDistAt P μ π (t + 1) s').toReal := by
    change (∑' t : ℕ, γ ^ t * (stateDistAt P μ π t s').toReal) = _
    rw [(summable_pow_mul_stateDistAt P μ π hγ₀ hγ₁ s').tsum_eq_zero_add]
    simp [pow_zero, stateDistAt_zero]
  rw [hsplit]
  congr 1
  have hterm : ∀ (s : S) (a : A),
      Summable fun t : ℕ ↦
        (γ ^ t * (stateDistAt P μ π t s).toReal) * ((π s a).toReal * (P s a s').toReal) :=
    fun s a ↦ (summable_pow_mul_stateDistAt P μ π hγ₀ hγ₁ s).mul_right _
  have hinner : ∀ s : S,
      ∑ a : A, ρ s * (π s a).toReal * (P s a s').toReal =
        ∑' t : ℕ, ∑ a : A,
          (γ ^ t * (stateDistAt P μ π t s).toReal) * ((π s a).toReal * (P s a s').toReal) := by
    intro s
    rw [Summable.tsum_finsetSum fun a _ ↦ hterm s a]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc, tsum_mul_right]
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum (fun s _ ↦ summable_sum fun a _ ↦ hterm s a), ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  rw [toReal_stateDistAt_succ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ]; ring

/-- `ProbabilityTheory.discountedStateDist` equals `(1 - γ)` times the discounted state
visitation series. -/
theorem discountedStateDist_eq_tsum
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    ProbabilityTheory.discountedStateDist P hγ₀ hγ₁ μ.toProbDist π s =
      (1 - γ) * ∑' t : ℕ, γ ^ t * (stateDistAt P μ π t s).toReal := by
  rw [ProbabilityTheory.discountedStateDist_apply, tsum_pow_mul_stateDistAt_eq_stateOccupancy]

/-- The normalized discounted state distribution induced by `μ : PMF S` is a probability
distribution on `S`. -/
theorem isProbDist_discountedStateDist
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.IsProbDist
      (ProbabilityTheory.discountedStateDist P hγ₀ hγ₁ μ.toProbDist π) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ ProbabilityTheory.discountedStateDist_nonneg P hγ₀ hγ₁ μ.toProbDist_nonneg π s,
    ?_⟩
  rw [ProbabilityTheory.sum_discountedStateDist_eq]
  exact μ.isProbDist_toProbDist.sum_eq_one

/-- Normalized discounted state-occupancy measure packaged as a canonical `PMF S`. -/
def discountedOccupancyPMF (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : PMF S :=
  (isProbDist_discountedStateDist P μ π hγ₀ hγ₁).toPMF

/-- Definitional equality for `discountedOccupancyPMF`. -/
theorem discountedOccupancyPMF_def (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    discountedOccupancyPMF P μ π hγ₀ hγ₁ =
      (isProbDist_discountedStateDist P μ π hγ₀ hγ₁).toPMF := by rfl

/-- Real-valued probability masses of `discountedOccupancyPMF` agree pointwise with
`ProbabilityTheory.discountedStateDist`. -/
@[simp]
theorem toReal_discountedOccupancyPMF_apply (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    (discountedOccupancyPMF P μ π hγ₀ hγ₁ s).toReal =
      ProbabilityTheory.discountedStateDist P hγ₀ hγ₁ μ.toProbDist π s := by
  rw [discountedOccupancyPMF_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Infinite-horizon discounted expectation expressed via
`ProbabilityTheory.policyOccupancyFlow`. -/
theorem discountedExpect_eq_sum_policyOccupancyFlow
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ) :
    discountedExpect P μ π γ f =
      ∑ s : S, ∑ a : A,
        ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μ.toProbDist π (s, a) * f s a := by
  rw [discountedExpect_apply]
  have hterm : ∀ (s : S) (a : A),
      Summable fun t : ℕ ↦
        (γ ^ t * (stateDistAt P μ π t s).toReal) * ((π s a).toReal * f s a) :=
    fun s a ↦ (summable_pow_mul_stateDistAt P μ π hγ₀ hγ₁ s).mul_right _
  have hrew : ∀ t : ℕ, γ ^ t * stageExpect P μ π f t =
      ∑ s : S, ∑ a : A,
        (γ ^ t * (stateDistAt P μ π t s).toReal) * ((π s a).toReal * f s a) := by
    intro t
    rw [stageExpect_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hrew]
  rw [Summable.tsum_finsetSum fun s _ ↦ summable_sum fun a _ ↦ hterm s a]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Summable.tsum_finsetSum fun a _ ↦ hterm s a]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [tsum_mul_right, tsum_pow_mul_stateDistAt_eq_stateOccupancy,
      ProbabilityTheory.policyOccupancyFlow_apply, mul_assoc]

/-- Infinite-horizon discounted expectation expressed via `ProbabilityTheory.randPolicyValue`. -/
theorem discountedExpect_eq_sum_randPolicyValue
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ) :
    discountedExpect P μ π γ f =
      ∑ s : S, μ.toProbDist s * ProbabilityTheory.randPolicyValue P f hγ₀ hγ₁ π s := by
  rw [discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ f,
    ProbabilityTheory.sum_policyOccupancyFlow_mul_reward]

end ExpectationsAndBridge

/-! ### 3. Discounted Return to Occupancy-Measure Expectation Identity -/

section DiscountedToAvg

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Scaling an infinite-horizon discounted expectation by `1 - γ` yields the expectation under
`discountedOccupancyPMF`. -/
theorem mul_discountedExpect_eq_occupancyExpect
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ) :
    (1 - γ) * discountedExpect P μ π γ f =
      occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π f := by
  rw [discountedExpect_eq_sum_randPolicyValue P μ π hγ₀ hγ₁ f, occupancyExpect_apply]
  simp_rw [toReal_discountedOccupancyPMF_apply]
  exact (ProbabilityTheory.sum_discountedStateDist_mul_reward P f hγ₀ hγ₁ μ.toProbDist π).symm

/-- For any real-valued state-action function `f`, the infinite-horizon discounted expectation
equals `(1 / (1 - γ))` times the expectation under `discountedOccupancyPMF`. -/
theorem proposition1_discounted_to_avg
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ) :
    discountedExpect P μ π γ f =
      (1 / (1 - γ)) * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π f := by
  have hne : (1 - γ) ≠ 0 := ne_of_gt (sub_pos.mpr hγ₁)
  rw [← mul_discountedExpect_eq_occupancyExpect P μ π hγ₀ hγ₁ f]
  field_simp [hne]

end DiscountedToAvg

/-! ### 4. Constraint Handling and Lagrangian Relaxation -/

section PenalizedReward

variable {S A : Type*}

/-- Lagrangian-penalized effective reward subtracting the multiplier-weighted `(1 - γ)`-scaled
constraint costs from the base reward `r`. -/
def penalizedReward {K : Type*} [Fintype K]
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) (γ : ℝ) (s : S) (a : A) : ℝ :=
  r s a - ∑ k : K, lam k * (1 - γ) * c k s a

/-- Definitional equality for `penalizedReward`. -/
theorem penalizedReward_def {K : Type*} [Fintype K]
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) (γ : ℝ) :
    penalizedReward r c lam γ = fun s a ↦ r s a - ∑ k : K, lam k * (1 - γ) * c k s a := by rfl

/-- Applied evaluation formula for `penalizedReward`. -/
@[simp]
theorem penalizedReward_apply {K : Type*} [Fintype K]
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) (γ : ℝ) (s : S) (a : A) :
    penalizedReward r c lam γ s a = r s a - ∑ k : K, lam k * (1 - γ) * c k s a := by rfl

end PenalizedReward

section ConstraintHandlingAndLagrangian

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Nonpositivity of the occupancy-measure expected cost is equivalent to nonpositivity of
`(1 - γ)` times the infinite-horizon discounted cost expectation. -/
theorem avgCostConstraint_iff_discountedCostConstraint
    {K : Type*} (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : K → S → A → ℝ) (k : K) :
    occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k) ≤ 0 ↔
      (1 - γ) * discountedExpect P μ π γ (c k) ≤ 0 := by
  rw [mul_discountedExpect_eq_occupancyExpect P μ π hγ₀ hγ₁ (c k)]

/-- For `0 < γ < 1` and pointwise nonnegative cost `c_k`, a nonpositive occupancy-measure
expected cost forces `c_k s a = 0` at every reachable state-action pair `(s, a)` at step `t`. -/
theorem stepwise_qos_of_avgCost_le_zero
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c_k : S → A → ℝ)
    (hc : ∀ s a, 0 ≤ c_k s a)
    (havg : occupancyExpect (discountedOccupancyPMF P μ π hγ₀.le hγ₁) π c_k ≤ 0)
    (t : ℕ) {s : S} {a : A}
    (hs : 0 < (stateDistAt P μ π t s).toReal) (ha : 0 < (π s a).toReal) :
    c_k s a = 0 := by
  let d : PMF S := discountedOccupancyPMF P μ π hγ₀.le hγ₁
  have hocc_pos : 0 < (d s).toReal := by
    rw [toReal_discountedOccupancyPMF_apply, discountedStateDist_eq_tsum]
    have htsum_ge : γ ^ t * (stateDistAt P μ π t s).toReal ≤
        ∑' n : ℕ, γ ^ n * (stateDistAt P μ π n s).toReal :=
      (summable_pow_mul_stateDistAt P μ π hγ₀.le hγ₁ s).le_tsum t
        fun n _ ↦ mul_nonneg (pow_nonneg hγ₀.le n) ENNReal.toReal_nonneg
    exact mul_pos (sub_pos.mpr hγ₁) (lt_of_lt_of_le (mul_pos (pow_pos hγ₀ t) hs) htsum_ge)
  have hnonneg : ∀ s' a', 0 ≤ (d s').toReal * (π s' a').toReal * c_k s' a' := fun s' a' ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hc s' a')
  have hle_a : (d s).toReal * (π s a).toReal * c_k s a ≤
      ∑ a' : A, (d s).toReal * (π s a').toReal * c_k s a' :=
    Finset.single_le_sum (fun a' _ ↦ hnonneg s a') (Finset.mem_univ a)
  have hle_s : ∑ a' : A, (d s).toReal * (π s a').toReal * c_k s a' ≤ occupancyExpect d π c_k := by
    rw [occupancyExpect_apply]
    exact Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hnonneg s' a')
      (Finset.mem_univ s)
  have hprod_eq : (d s).toReal * (π s a).toReal * c_k s a = 0 :=
    le_antisymm ((hle_a.trans hle_s).trans havg) (hnonneg s a)
  exact (mul_eq_zero.mp hprod_eq).resolve_left (ne_of_gt (mul_pos hocc_pos ha))

/-- Lagrangian relaxation objective combining the discounted expected reward with
multiplier-weighted `(1 - γ)`-scaled discounted expected constraint costs. -/
def lagrangianObj {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (γ : ℝ)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) : ℝ :=
  discountedExpect P μ π γ r -
    ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k)

/-- Definitional equality for `lagrangianObj`. -/
theorem lagrangianObj_def {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (γ : ℝ)
    (r : S → A → ℝ) (c : K → S → A → ℝ) :
    lagrangianObj P μ π γ r c =
      fun lam ↦ discountedExpect P μ π γ r -
        ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k) := by rfl

/-- Applied evaluation formula for `lagrangianObj`. -/
@[simp]
theorem lagrangianObj_apply {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (γ : ℝ)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) :
    lagrangianObj P μ π γ r c lam =
      discountedExpect P μ π γ r -
        ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k) := by rfl

/-- Expresses `lagrangianObj` in terms of `occupancyExpect` under `discountedOccupancyPMF`. -/
theorem lagrangianObj_eq_sub_occupancyExpect {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) :
    lagrangianObj P μ π γ r c lam =
      discountedExpect P μ π γ r -
        ∑ k : K, lam k * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k) := by
  rw [lagrangianObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_discountedExpect_eq_occupancyExpect P μ π hγ₀ hγ₁ (c k)]

/-- The Lagrangian objective equals the unconstrained discounted expectation of
`penalizedReward`. -/
theorem lagrangianObj_eq_discountedExpect_penalizedReward {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) :
    lagrangianObj P μ π γ r c lam =
      discountedExpect P μ π γ (penalizedReward r c lam γ) := by
  let ν : S × A → ℝ := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μ.toProbDist π
  rw [lagrangianObj_apply,
    discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ (penalizedReward r c lam γ),
    discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ r]
  have hcost : ∀ k : K,
      discountedExpect P μ π γ (c k) = ∑ s : S, ∑ a : A, ν (s, a) * c k s a :=
    fun k ↦ discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ (c k)
  have hrhs : ∑ s : S, ∑ a : A, ν (s, a) * penalizedReward r c lam γ s a =
      (∑ s : S, ∑ a : A, ν (s, a) * r s a) -
        ∑ s : S, ∑ a : A, ν (s, a) * ∑ k : K, lam k * (1 - γ) * c k s a := by
    simp_rw [penalizedReward_apply, mul_sub, Finset.sum_sub_distrib]
  change (∑ s : S, ∑ a : A, ν (s, a) * r s a) -
      ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k) =
    ∑ s : S, ∑ a : A, ν (s, a) * penalizedReward r c lam γ s a
  rw [hrhs]
  congr 1
  calc
    ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k)
        = ∑ k : K, ∑ s : S, ∑ a : A, ν (s, a) * (lam k * (1 - γ) * c k s a) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcost k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ s : S, ∑ k : K, ∑ a : A, ν (s, a) * (lam k * (1 - γ) * c k s a) := Finset.sum_comm
    _ = ∑ s : S, ∑ a : A, ∑ k : K, ν (s, a) * (lam k * (1 - γ) * c k s a) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ a : A, ν (s, a) * ∑ k : K, lam k * (1 - γ) * c k s a :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm

/-- Weak Lagrangian duality: for nonnegative multipliers `lam` and any policy satisfying the
discounted cost constraints, the discounted reward is bounded above by `lagrangianObj`. -/
theorem discountedExpect_le_lagrangianObj_of_feasible {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A) (γ : ℝ)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ)
    (hlam : ∀ k, 0 ≤ lam k)
    (hfeas : ∀ k, (1 - γ) * discountedExpect P μ π γ (c k) ≤ 0) :
    discountedExpect P μ π γ r ≤ lagrangianObj P μ π γ r c lam := by
  rw [lagrangianObj_apply]
  have hsum : ∑ k : K, lam k * (1 - γ) * discountedExpect P μ π γ (c k) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (hlam k) (hfeas k)
  linarith

/-- Exact partial derivative of `lagrangianObj` with respect to the `k`-th Lagrange multiplier
`lam k`, equal to `-occupancyExpect (discountedOccupancyPMF ...) π (c k)`. -/
theorem hasDerivAt_lagrangianObj_lambda {K : Type*} [Fintype K] [DecidableEq K]
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) (k : K) :
    HasDerivAt
      (fun x : ℝ ↦ lagrangianObj P μ π γ r c (Function.update lam k x))
      (-occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k))
      (lam k) := by
  let d : PMF S := discountedOccupancyPMF P μ π hγ₀ hγ₁
  let C : ℝ := discountedExpect P μ π γ r -
    ∑ j ∈ Finset.univ.erase k, lam j * occupancyExpect d π (c j)
  let D : ℝ := occupancyExpect d π (c k)
  have hfun : (fun x : ℝ ↦ lagrangianObj P μ π γ r c (Function.update lam k x)) =
      fun x : ℝ ↦ C - x * D := by
    funext x
    rw [lagrangianObj_eq_sub_occupancyExpect P μ π hγ₀ hγ₁ r c (Function.update lam k x)]
    have hsplit : ∑ j : K, Function.update lam k x j * occupancyExpect d π (c j) =
        x * D + ∑ j ∈ Finset.univ.erase k, lam j * occupancyExpect d π (c j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only [C, D, d] at hsplit ⊢
    rw [hsplit]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ ↦ C - x * D) (0 - 1 * D) (lam k) :=
    (hasDerivAt_const (lam k) C).sub ((hasDerivAt_id (lam k)).mul_const D)
  simpa only [zero_sub, one_mul] using hd

/-- One step of dual subgradient descent on the Lagrange multipliers with step size `α` and
occupancy-measure gradient `-occupancyExpect (discountedOccupancyPMF ...) π (c k)`. -/
def dualMultiplierUpdate {K : Type*}
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (c : K → S → A → ℝ) (α : ℝ) (lam : K → ℝ) (k : K) : ℝ :=
  lam k + α * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k)

/-- Definitional equality for `dualMultiplierUpdate`. -/
theorem dualMultiplierUpdate_def {K : Type*}
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (c : K → S → A → ℝ) (α : ℝ) (lam : K → ℝ) :
    dualMultiplierUpdate P μ π hγ₀ hγ₁ c α lam =
      fun k ↦ lam k + α * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k) := by
  rfl

/-- Applied coordinate formula for `dualMultiplierUpdate`. -/
theorem dualMultiplierUpdate_apply {K : Type*}
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (c : K → S → A → ℝ) (α : ℝ) (lam : K → ℝ) (k : K) :
    dualMultiplierUpdate P μ π hγ₀ hγ₁ c α lam k =
      lam k + α * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k) := by rfl

/-- For nonnegative step size `α` and pointwise nonnegative constraint costs `c`,
`dualMultiplierUpdate` is componentwise nondecreasing. -/
theorem le_dualMultiplierUpdate {K : Type*}
    (P : S → A → PMF S) (μ : PMF S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (c : K → S → A → ℝ) (α : ℝ) (lam : K → ℝ)
    (hα : 0 ≤ α) (hc : ∀ k s a, 0 ≤ c k s a) (k : K) :
    lam k ≤ dualMultiplierUpdate P μ π hγ₀ hγ₁ c α lam k := by
  rw [dualMultiplierUpdate_apply]
  linarith [mul_nonneg hα
    (occupancyExpect_nonneg (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (hc k))]

/-- Penalty-driven feasibility bound: if `π₀` incurs zero occupancy cost for every constraint
and `π` achieves at least the Lagrangian value of `π₀` under nonnegative multipliers `lam` with
`0 < lam k₀`, then the `k₀`-th occupancy cost of `π` is at most the reward gap divided by
`lam k₀`. -/
theorem occupancyExpect_cost_le_of_lagrangian_max {K : Type*} [Fintype K]
    (P : S → A → PMF S) (μ : PMF S) (π₀ π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) (k₀ : K)
    (hπ₀ : ∀ k, occupancyExpect (discountedOccupancyPMF P μ π₀ hγ₀ hγ₁) π₀ (c k) = 0)
    (hc : ∀ k s a, 0 ≤ c k s a)
    (hlam : ∀ k, 0 ≤ lam k)
    (hk₀ : 0 < lam k₀)
    (hmax : lagrangianObj P μ π₀ γ r c lam ≤ lagrangianObj P μ π γ r c lam) :
    occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k₀) ≤
      (discountedExpect P μ π γ r - discountedExpect P μ π₀ γ r) / lam k₀ := by
  rw [lagrangianObj_eq_sub_occupancyExpect P μ π₀ hγ₀ hγ₁ r c lam,
    lagrangianObj_eq_sub_occupancyExpect P μ π hγ₀ hγ₁ r c lam] at hmax
  have hzero : ∑ k : K,
      lam k * occupancyExpect (discountedOccupancyPMF P μ π₀ hγ₀ hγ₁) π₀ (c k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hπ₀ k, mul_zero]
  rw [hzero, sub_zero] at hmax
  have hsingle :
      lam k₀ * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k₀) ≤
        ∑ k : K, lam k * occupancyExpect (discountedOccupancyPMF P μ π hγ₀ hγ₁) π (c k) :=
    Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hlam k) (occupancyExpect_nonneg _ _ (hc k)))
      (Finset.mem_univ k₀)
  rw [le_div_iff₀' hk₀]
  linarith

end ConstraintHandlingAndLagrangian

end Papers.arxiv_2601_13883
