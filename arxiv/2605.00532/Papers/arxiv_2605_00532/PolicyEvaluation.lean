module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.PageRank

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Policy Evaluation, Bellman/Poisson Equations, and Pathwise Expected Return

Formalization of Section 2.2 (Policy Evaluation) and the stationary-initialization expected
discounted reward remark from Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak,
*Linking PageRank, Time Reversal, and Policy Evaluation* (`arXiv:2605.00532v2`,
`conference_final.tex`).

## Main declarations

- **Finite MDPs**: `FiniteMDP`, `FiniteMDP.inducedTransition`,
  `FiniteMDP.inducedTransition_mem_rowStochastic`, `FiniteMDP.inducedReward`.
- **Bellman/Poisson, Neumann series & reward shift**: `IsBellmanSolution`,
  `isBellmanSolution_iff_poisson`, `valueFunction`, `isBellmanSolution_iff_eq_valueFunction`,
  `valueFunction_bellman`, `existsUnique_isBellmanSolution`, `valueFunction_add_const`,
  `hasSum_valueFunction`, `valueFunction_eq_tsum`, `mdpValueFunction`, `mdpValueFunction_bellman`,
  `not_isUnit_one_sub_of_mem_rowStochastic`.
- **Pathwise & stationary returns**: `discountedTrajectoryReward`,
  `summable_discountedTrajectoryReward`, `measurable_discountedTrajectoryReward`,
  `integrable_discountedTrajectoryReward`, `integral_discountedTrajectoryReward_probVecPMF`,
  `integral_discountedTrajectoryReward_dirac`, `stationaryDist_dotProduct_valueFunction`,
  `integral_discountedTrajectoryReward_stationaryPMF`.
- **Concrete `Fin 3` witness**: `finThreeMDP`, `inducedTransition_finThreeMDP_true`,
  `inducedTransition_finThreeMDP_false_ne`, `mdpValueFunction_finThreeMDP_true`,
  `mdpValueFunction_finThreeMDP_false`, `stationaryReturn_finThreeMDP_true`.

## Source correspondence

`conference_final.tex`: Section 2.2 (Equation (2), Equation (3), Equation (4)) and Section 3.1
Remark 1.
-/

public section

namespace Papers.arxiv_2605_00532

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Finite MDPs and policy-induced Markov chains -/

section MDPDef

/-- A finite Markov decision process with finite state space `S`, finite action space `A`,
transition probabilities `trans s a s'`, and immediate reward function `reward s a`. -/
@[ext] structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- One-step transition probability from state `s` to `s'` under action `a`. -/
  trans : S → A → S → ℝ
  /-- Every transition probability is nonnegative. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- Transition probabilities out of every state-action pair sum to `1`. -/
  trans_sum_eq_one : ∀ s a, ∑ s', trans s a s' = 1
  /-- Immediate reward received in state `s` when selecting action `a`. -/
  reward : S → A → ℝ

attribute [nolint defsWithUnderscore] FiniteMDP.trans FiniteMDP.reward

namespace FiniteMDP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Every transition probability of a `FiniteMDP` is at most `1`. -/
theorem trans_le_one (M : FiniteMDP S A) (s : S) (a : A) (s' : S) : M.trans s a s' ≤ 1 := by
  rw [← M.trans_sum_eq_one s a]
  exact Finset.single_le_sum (fun x _ ↦ M.trans_nonneg s a x) (Finset.mem_univ s')

/-- Transition matrix `P_π(s, s') = p(s' ∣ s, π(s))` induced by a policy `π : S → A`. -/
@[expose, nolint defsWithUnderscore]
def inducedTransition (M : FiniteMDP S A) (π : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ M.trans s (π s) s'

/-- Definitional formula for `FiniteMDP.inducedTransition`. -/
theorem inducedTransition_def (M : FiniteMDP S A) (π : S → A) :
    M.inducedTransition π = Matrix.of fun s s' ↦ M.trans s (π s) s' := rfl

/-- Entrywise evaluation of `FiniteMDP.inducedTransition`. -/
@[simp, grind =]
theorem inducedTransition_apply (M : FiniteMDP S A) (π : S → A) (s s' : S) :
    M.inducedTransition π s s' = M.trans s (π s) s' := rfl

/-- The transition matrix induced by any deterministic policy is row-stochastic. -/
theorem inducedTransition_mem_rowStochastic [DecidableEq S] (M : FiniteMDP S A) (π : S → A) :
    M.inducedTransition π ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun s s' ↦ M.trans_nonneg s (π s) s', fun s ↦ M.trans_sum_eq_one s (π s)⟩

/-- Reward vector `r_π(s) = r(s, π(s))` induced by a policy `π : S → A`. -/
@[expose, nolint defsWithUnderscore]
def inducedReward (M : FiniteMDP S A) (π : S → A) (s : S) : ℝ :=
  M.reward s (π s)

/-- Definitional formula for `FiniteMDP.inducedReward`. -/
theorem inducedReward_def (M : FiniteMDP S A) (π : S → A) :
    M.inducedReward π = fun s ↦ M.reward s (π s) := rfl

/-- Pointwise evaluation of `FiniteMDP.inducedReward`. -/
@[simp, grind =]
theorem inducedReward_apply (M : FiniteMDP S A) (π : S → A) (s : S) :
    M.inducedReward π s = M.reward s (π s) := rfl

end FiniteMDP

end MDPDef

/-! ### 2. Bellman and discounted Poisson equations, Neumann series, and reward shift -/

section BellmanDef

variable {S : Type*} [Fintype S]

/-- A vector `v : S → ℝ` satisfies the Bellman equation (Equation (3)) for transition matrix `P`,
discount factor `γ`, and reward vector `r` if `v = γ • (P *ᵥ v) + r`. -/
@[expose, nolint defsWithUnderscore]
def IsBellmanSolution (P : Matrix S S ℝ) (γ : ℝ) (r v : S → ℝ) : Prop :=
  v = γ • (P *ᵥ v) + r

/-- Definitional unfolding of `IsBellmanSolution`. -/
theorem isBellmanSolution_def (P : Matrix S S ℝ) (γ : ℝ) (r v : S → ℝ) :
    IsBellmanSolution P γ r v ↔ v = γ • (P *ᵥ v) + r := Iff.rfl

/-- Simplification characterization of `IsBellmanSolution`. -/
@[simp, grind =]
theorem isBellmanSolution_iff {P : Matrix S S ℝ} {γ : ℝ} {r v : S → ℝ} :
    IsBellmanSolution P γ r v ↔ v = γ • (P *ᵥ v) + r := Iff.rfl

/-- Equivalence between the Bellman equation (Equation (3)) and the discounted Poisson equation
(Equation (4)): `((1 : Matrix S S ℝ) - γ • P) *ᵥ v = r`. Holds for all `γ : ℝ`, including the
undiscounted case `γ = 1`. -/
theorem isBellmanSolution_iff_poisson [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    (r v : S → ℝ) :
    IsBellmanSolution P γ r v ↔ ((1 : Matrix S S ℝ) - γ • P) *ᵥ v = r := by
  rw [isBellmanSolution_iff, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · nth_rw 1 [hv]; exact add_sub_cancel_left _ _
  · calc v = (v - γ • (P *ᵥ v)) + γ • (P *ᵥ v) := (sub_add_cancel _ _).symm
      _ = γ • (P *ᵥ v) + r := by rw [h, add_comm]

end BellmanDef

section ValueFunctionTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Discounted value function `v = (1 - γ • P)⁻¹ *ᵥ r` solving the discounted Poisson equation
for transition matrix `P`, discount factor `γ`, and reward vector `r`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def valueFunction (P : Matrix S S ℝ) (γ : ℝ) (r : S → ℝ) : S → ℝ :=
  ((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ r

/-- Definitional formula for `valueFunction`. -/
theorem valueFunction_def (P : Matrix S S ℝ) (γ : ℝ) (r : S → ℝ) :
    valueFunction P γ r = ((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ r := rfl

/-- The value function of the zero reward vector is identically zero. -/
@[simp]
theorem valueFunction_zero (P : Matrix S S ℝ) (γ : ℝ) : valueFunction P γ 0 = 0 := by
  rw [valueFunction_def, Matrix.mulVec_zero]

/-- For `P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ γ < 1`, a vector satisfies the Bellman equation
if and only if it equals `valueFunction P γ r`. -/
theorem isBellmanSolution_iff_eq_valueFunction {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r v : S → ℝ) :
    IsBellmanSolution P γ r v ↔ v = valueFunction P γ r := by
  have hdet := isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1
  rw [Matrix.isUnit_iff_isUnit_det] at hdet
  rw [isBellmanSolution_iff_poisson, valueFunction_def]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · calc v = (((1 : Matrix S S ℝ) - γ • P)⁻¹ * ((1 : Matrix S S ℝ) - γ • P)) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((1 : Matrix S S ℝ) - γ • P)⁻¹ *ᵥ r := by rw [← Matrix.mulVec_mulVec, hv]
  · rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- `valueFunction P γ r` satisfies the Bellman fixed-point equation when
`P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ γ < 1`. -/
theorem valueFunction_bellman {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    IsBellmanSolution P γ r (valueFunction P γ r) :=
  (isBellmanSolution_iff_eq_valueFunction hP hγ0 hγ1 r (valueFunction P γ r)).mpr rfl

/-- `valueFunction P γ r` satisfies the discounted Poisson equation `(1 - γ • P) *ᵥ v = r`. -/
theorem valueFunction_poisson {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    ((1 : Matrix S S ℝ) - γ • P) *ᵥ valueFunction P γ r = r :=
  (isBellmanSolution_iff_poisson P γ r _).mp (valueFunction_bellman hP hγ0 hγ1 r)

/-- Existence and uniqueness of the solution to the Bellman equation for
`P ∈ Matrix.rowStochastic ℝ S` and `0 ≤ γ < 1`. -/
theorem existsUnique_isBellmanSolution {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    ∃! v : S → ℝ, IsBellmanSolution P γ r v :=
  ⟨valueFunction P γ r, valueFunction_bellman hP hγ0 hγ1 r,
    fun v hv ↦ (isBellmanSolution_iff_eq_valueFunction hP hγ0 hγ1 r v).mp hv⟩

/-- Additivity of `valueFunction` in the reward vector. -/
theorem valueFunction_add (P : Matrix S S ℝ) (γ : ℝ) (r₁ r₂ : S → ℝ) :
    valueFunction P γ (r₁ + r₂) = valueFunction P γ r₁ + valueFunction P γ r₂ := by
  simp only [valueFunction_def, Matrix.mulVec_add]

/-- Constant reward `fun _ ↦ c` yields `fun _ ↦ c / (1 - γ)` for `P ∈ Matrix.rowStochastic ℝ S`
and `0 ≤ γ < 1`. -/
theorem valueFunction_const {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    valueFunction P γ (fun _ ↦ c) = fun _ ↦ c / (1 - γ) := by
  symm
  rw [← isBellmanSolution_iff_eq_valueFunction hP hγ0 hγ1, isBellmanSolution_iff_poisson,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [show P *ᵥ (fun _ : S ↦ c / (1 - γ)) = fun _ : S ↦ c / (1 - γ) by
    rw [show (fun _ : S ↦ c / (1 - γ)) = (c / (1 - γ)) • (1 : S → ℝ) by ext; simp,
      Matrix.mulVec_smul, Matrix.one_vecMul_of_mem_rowStochastic hP]]
  ext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [sub_ne_zero.mpr hγ1.ne']

/-- Shifting rewards by `c • (fun _ ↦ 1)` shifts `valueFunction P γ r` by
`(c / (1 - γ)) • (fun _ ↦ 1)`. -/
theorem valueFunction_add_const {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) (c : ℝ) :
    valueFunction P γ (r + c • (fun _ ↦ 1)) =
      valueFunction P γ r + (c / (1 - γ)) • (fun _ ↦ 1) := by
  rw [valueFunction_add, show c • (fun _ : S ↦ (1 : ℝ)) = fun _ ↦ c by ext; simp,
    valueFunction_const hP hγ0 hγ1 c]
  ext; simp

/-- Shifting all rewards by `c` preserves pointwise policy value comparisons when `0 ≤ γ < 1`. -/
theorem valueFunction_add_const_le_iff {P₁ P₂ : Matrix S S ℝ}
    (hP₁ : P₁ ∈ Matrix.rowStochastic ℝ S) (hP₂ : P₂ ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r₁ r₂ : S → ℝ) (c : ℝ) (s : S) :
    valueFunction P₁ γ (r₁ + c • (fun _ ↦ 1)) s ≤
        valueFunction P₂ γ (r₂ + c • (fun _ ↦ 1)) s ↔
      valueFunction P₁ γ r₁ s ≤ valueFunction P₂ γ r₂ s := by
  rw [valueFunction_add_const hP₁ hγ0 hγ1, valueFunction_add_const hP₂ hγ0 hγ1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_le_add_iff_right]

/-- Convergent Neumann-series representation of `valueFunction P γ r` for `0 ≤ γ < 1`. -/
theorem hasSum_valueFunction {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    HasSum (fun t : ℕ ↦ γ ^ t • (P ^ t *ᵥ r)) (valueFunction P γ r) :=
  hasSum_inv_one_sub_smul_mulVec hP hγ0 hγ1 r

/-- Series formula `valueFunction P γ r = ∑' t, γ ^ t • (P ^ t *ᵥ r)`. -/
theorem valueFunction_eq_tsum {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    valueFunction P γ r = ∑' t : ℕ, γ ^ t • (P ^ t *ᵥ r) :=
  (hasSum_valueFunction hP hγ0 hγ1 r).tsum_eq.symm

/-- Value function `v_π` of a deterministic policy `π : S → A` in a finite MDP `M`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mdpValueFunction {A : Type*} [Fintype A]
    (M : FiniteMDP S A) (π : S → A) (γ : ℝ) : S → ℝ :=
  valueFunction (M.inducedTransition π) γ (M.inducedReward π)

/-- Definitional formula for `mdpValueFunction`. -/
theorem mdpValueFunction_def {A : Type*} [Fintype A] (M : FiniteMDP S A) (π : S → A) (γ : ℝ) :
    mdpValueFunction M π γ = valueFunction (M.inducedTransition π) γ (M.inducedReward π) := rfl

/-- `mdpValueFunction M π γ` solves the Bellman equation for policy `π` when `0 ≤ γ < 1`. -/
theorem mdpValueFunction_bellman {A : Type*} [Fintype A] (M : FiniteMDP S A) (π : S → A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsBellmanSolution (M.inducedTransition π) γ (M.inducedReward π)
      (mdpValueFunction M π γ) :=
  valueFunction_bellman (M.inducedTransition_mem_rowStochastic π) hγ0 hγ1 (M.inducedReward π)

/-- Shifting `M.reward` by `c` shifts `mdpValueFunction M π γ` by `(c / (1 - γ)) • 1`. -/
theorem mdpValueFunction_add_const {A : Type*} [Fintype A] (M : FiniteMDP S A) (π : S → A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℝ) :
    valueFunction (M.inducedTransition π) γ (M.inducedReward π + c • (fun _ ↦ 1)) =
      mdpValueFunction M π γ + (c / (1 - γ)) • (fun _ ↦ 1) :=
  valueFunction_add_const (M.inducedTransition_mem_rowStochastic π) hγ0 hγ1 (M.inducedReward π) c

/-- In the undiscounted case (`γ = 1`) on a nonempty finite state space, `(1 : Matrix S S ℝ) - P`
is singular whenever `P ∈ Matrix.rowStochastic ℝ S`. -/
theorem not_isUnit_one_sub_of_mem_rowStochastic [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) : ¬ IsUnit ((1 : Matrix S S ℝ) - P) := by
  intro hunit; rw [Matrix.isUnit_iff_isUnit_det] at hunit
  have hzero : ((1 : Matrix S S ℝ) - P) *ᵥ (1 : S → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_vecMul_of_mem_rowStochastic hP, sub_self]
  have hone : (1 : S → ℝ) = 0 := by
    calc (1 : S → ℝ) = (((1 : Matrix S S ℝ) - P)⁻¹ * ((1 : Matrix S S ℝ) - P)) *ᵥ 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  have hs := congrFun hone (Classical.arbitrary S); norm_num at hs

end ValueFunctionTheory

/-! ### 3. Pathwise trajectory expectation and stationary expected return -/

section PathExpectation

/-- Discounted cumulative reward `∑' t : ℕ, γ ^ t * r (ω t)` along `ω : ℕ → S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discountedTrajectoryReward {S : Type*} (γ : ℝ) (r : S → ℝ)
    (ω : ℕ → S) : ℝ :=
  ∑' t : ℕ, γ ^ t * r (ω t)

/-- Definitional formula for `discountedTrajectoryReward`. -/
theorem discountedTrajectoryReward_def {S : Type*} (γ : ℝ) (r : S → ℝ) :
    discountedTrajectoryReward γ r = fun ω ↦ ∑' t : ℕ, γ ^ t * r (ω t) := rfl

/-- Pointwise evaluation of `discountedTrajectoryReward`. -/
@[simp, grind =]
theorem discountedTrajectoryReward_apply {S : Type*} (γ : ℝ) (r : S → ℝ) (ω : ℕ → S) :
    discountedTrajectoryReward γ r ω = ∑' t : ℕ, γ ^ t * r (ω t) := rfl

private lemma norm_discounted_term_le {S : Type*} [Fintype S] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (r : S → ℝ) (t : ℕ) (ω : ℕ → S) :
    ‖γ ^ t * r (ω t)‖ ≤ (∑ x : S, |r x|) * γ ^ t := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), mul_comm]
  gcongr
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (r x)) (Finset.mem_univ (ω t))

variable {S : Type*} [Finite S]

/-- For finite `S` and `0 ≤ γ < 1`, `t ↦ γ ^ t * r (ω t)` is summable for all `ω : ℕ → S`. -/
theorem summable_discountedTrajectoryReward {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → ℝ) (ω : ℕ → S) :
    Summable (fun t : ℕ ↦ γ ^ t * r (ω t)) := by
  have := Fintype.ofFinite S
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_left _)
    (fun t ↦ norm_discounted_term_le hγ0 r t ω)

/-- Measurability of `discountedTrajectoryReward γ r` on path space `ℕ → S`. -/
theorem measurable_discountedTrajectoryReward [MeasurableSpace S] [MeasurableSingletonClass S]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    Measurable (discountedTrajectoryReward γ r) := by
  have hmeas : ∀ N : ℕ, Measurable (fun ω : ℕ → S ↦ ∑ t ∈ Finset.range N, γ ^ t * r (ω t)) :=
    fun N ↦ Finset.measurable_sum _ fun t _ ↦
      ((measurable_of_countable r).comp (measurable_pi_apply t)).const_mul (γ ^ t)
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  simpa [discountedTrajectoryReward_apply] using
    (summable_discountedTrajectoryReward hγ0 hγ1 r ω).hasSum.tendsto_sum_nat

/-- Bochner integrability of `discountedTrajectoryReward γ r` under any finite measure `μ`. -/
theorem integrable_discountedTrajectoryReward [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure (ℕ → S)} [IsFiniteMeasure μ] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → ℝ) :
    Integrable (discountedTrajectoryReward γ r) μ := by
  have := Fintype.ofFinite S
  have hmaj : Summable (fun t : ℕ ↦ (∑ x : S, |r x|) * γ ^ t) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left _
  refine (integrable_const (∑' t : ℕ, (∑ x : S, |r x|) * γ ^ t)).mono'
    (measurable_discountedTrajectoryReward hγ0 hγ1 r).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hsn : Summable (fun t : ℕ ↦ ‖γ ^ t * r (ω t)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_discounted_term_le hγ0 r t ω) hmaj
  exact (norm_tsum_le_tsum_norm hsn).trans
    (hsn.tsum_le_tsum (fun t ↦ norm_discounted_term_le hγ0 r t ω) hmaj)

end PathExpectation

section PathExpectationMatrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Pathwise discounted expectation under initial probability vector `u`**: for
`P ∈ Matrix.rowStochastic ℝ S`, `0 ≤ γ < 1`, and `hu : Matrix.IsProbVec u`, the expectation of
`discountedTrajectoryReward γ r` under `markovChainLaw (probVecPMF hu).toMeasure κ` equals
`∑ s, u s * valueFunction P γ r s`. -/
theorem integral_discountedTrajectoryReward_probVecPMF [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : S → ℝ} (hu : Matrix.IsProbVec u) (r : S → ℝ) :
    ∫ ω, discountedTrajectoryReward γ r ω ∂(markovChainLaw (probVecPMF hu).toMeasure
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))) =
      ∑ s : S, u s * valueFunction P γ r s := by
  let κ := Matrix.rowStochastic.toKernel (rowStochasticNNReal hP)
  let μ := markovChainLaw (probVecPMF hu).toMeasure κ
  let C : ℝ := ∑ x : S, |r x|
  have hF_int : ∀ t : ℕ, Integrable (fun ω ↦ γ ^ t * r (ω t)) μ := fun t ↦
    (integrable_const (C * γ ^ t)).mono'
      (((measurable_of_countable r).comp (measurable_pi_apply t)).const_mul
        (γ ^ t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_discounted_term_le hγ0 r t ω)
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖γ ^ t * r (ω t)‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦
      (integral_mono (hF_int t).norm (integrable_const _)
        (norm_discounted_term_le hγ0 r t)).trans_eq (by simp [C]))
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_left C)
  have hterm_int : ∀ t : ℕ, ∫ ω, γ ^ t * r (ω t) ∂μ = u ⬝ᵥ (γ ^ t • (P ^ t *ᵥ r)) := by
    intro t
    have hsplit : (fun ω : ℕ → S ↦ r (ω t)) =
        fun ω ↦ ∑ x : S, ({ω' : ℕ → S | ω' t = x}).indicator (fun _ ↦ r x) ω := by
      funext ω; symm
      rw [Finset.sum_eq_single (ω t) (fun _ _ hx ↦ by simp [Set.indicator, hx.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
    have hms : ∀ x : S, MeasurableSet {ω' : ℕ → S | ω' t = x} := fun x ↦
      show MeasurableSet ((fun ω' : ℕ → S ↦ ω' t) ⁻¹' {x}) from
        (measurable_pi_apply t) (measurableSet_singleton x)
    calc ∫ ω, γ ^ t * r (ω t) ∂μ
        = γ ^ t * ∫ ω, r (ω t) ∂μ := integral_const_mul _ _
      _ = γ ^ t * ∑ x : S, ∫ ω, ({ω' : ℕ → S | ω' t = x}).indicator (fun _ ↦ r x) ω ∂μ := by
          rw [hsplit, integral_finsetSum _ fun x _ ↦ (integrable_const (r x)).indicator (hms x)]
      _ = γ ^ t * ((u ᵥ* P ^ t) ⬝ᵥ r) := by
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [integral_indicator_const (r x) (hms x), smul_eq_mul,
            markovChainLaw_setOf_eval_eq_real hP hu t x]
      _ = u ⬝ᵥ (γ ^ t • (P ^ t *ᵥ r)) := by
          rw [dotProduct_smul, smul_eq_mul, ← Matrix.dotProduct_mulVec]
  rw [show ∫ ω, discountedTrajectoryReward γ r ω ∂μ = ∑' t : ℕ, ∫ ω, γ ^ t * r (ω t) ∂μ from
    (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm]
  simp_rw [hterm_int]
  let L : (S → ℝ) →+ ℝ :=
    ⟨⟨fun v ↦ u ⬝ᵥ v, dotProduct_zero u⟩, fun v₁ v₂ ↦ dotProduct_add u v₁ v₂⟩
  have hsum := (hasSum_valueFunction hP hγ0 hγ1 r).map L
    (continuous_const.dotProduct continuous_id)
  simpa only [L, Function.comp_def, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct] using
    hsum.tsum_eq

/-- **Pathwise discounted trajectory expectation (Equation (2))**: starting from state
`s : S`, the expectation of `discountedTrajectoryReward γ r` under
`markovChainLaw (Measure.dirac s) κ` equals `valueFunction P γ r s`. -/
theorem integral_discountedTrajectoryReward_dirac [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) (s : S) :
    ∫ ω, discountedTrajectoryReward γ r ω ∂(markovChainLaw (Measure.dirac s)
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))) =
      valueFunction P γ r s := by
  let u : S → ℝ := Pi.single s 1
  have hu : Matrix.IsProbVec u := Matrix.isProbVec_iff.mpr
    ⟨fun x ↦ by by_cases h : x = s <;> simp [u, h], by simp [u]⟩
  have hdirac : (probVecPMF hu).toMeasure = Measure.dirac s := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), probVecPMF_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases h : x = s <;> simp [u, h]
  rw [← hdirac, integral_discountedTrajectoryReward_probVecPMF hP hγ0 hγ1 hu r]
  simp [u, Pi.single_apply]

/-- For any left-invariant vector `μ` (`μ ᵥ* P = μ`), the `μ`-weighted average of
`valueFunction P γ r` equals `(∑ s, r s * μ s) / (1 - γ)`. -/
theorem dotProduct_valueFunction_of_vecMul {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} (hμP : μ ᵥ* P = μ) (r : S → ℝ) :
    ∑ s : S, μ s * valueFunction P γ r s = (∑ s : S, r s * μ s) / (1 - γ) := by
  have hbell := isBellmanSolution_iff.mp (valueFunction_bellman hP hγ0 hγ1 r)
  have hdot : μ ⬝ᵥ valueFunction P γ r = γ * (μ ⬝ᵥ valueFunction P γ r) + μ ⬝ᵥ r := by
    conv_lhs => rw [hbell]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, hμP]
  have hdiv : μ ⬝ᵥ valueFunction P γ r = (μ ⬝ᵥ r) / (1 - γ) := by
    rw [eq_div_iff (sub_ne_zero.mpr hγ1.ne')]; linarith
  simpa only [dotProduct, mul_comm (μ _) (r _)] using hdiv

/-- **Stationary expected discounted return**: for irreducible `P ∈ Matrix.rowStochastic ℝ S`
on `[Nonempty S]`, `∑ s, stationaryDist P s * valueFunction P γ r s` equals
`(∑ s, r s * stationaryDist P s) / (1 - γ)`. -/
theorem stationaryDist_dotProduct_valueFunction [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    ∑ s : S, stationaryDist P s * valueFunction P γ r s =
      (∑ s : S, r s * stationaryDist P s) / (1 - γ) :=
  dotProduct_valueFunction_of_vecMul hP hγ0 hγ1 (vecMul_stationaryDist hP hirr) r

/-- **Pathwise stationary expected discounted return**: initializing the Markov chain at
`stationaryPMF hP hirr` gives expected discounted reward
`(∑ s, r s * stationaryDist P s) / (1 - γ)`. -/
theorem integral_discountedTrajectoryReward_stationaryPMF [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    ∫ ω, discountedTrajectoryReward γ r ω ∂(markovChainLaw (stationaryPMF hP hirr).toMeasure
      (Matrix.rowStochastic.toKernel (rowStochasticNNReal hP))) =
      (∑ s : S, r s * stationaryDist P s) / (1 - γ) := by
  have hprob : Matrix.IsProbVec (stationaryDist P) := isProbVec_stationaryDist hP hirr
  have hpmf : (probVecPMF hprob).toMeasure = (stationaryPMF hP hirr).toMeasure := by
    refine Measure.ext_of_singleton fun s ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s),
      probVecPMF_apply, stationaryPMF_apply]
  rw [← hpmf, integral_discountedTrajectoryReward_probVecPMF hP hγ0 hγ1 hprob r,
    stationaryDist_dotProduct_valueFunction hP hirr hγ0 hγ1 r]

end PathExpectationMatrix

/-! ### 4. Concrete `Fin 3` MDP witness -/

section Witness

/-- Concrete two-action `Fin 3` MDP: `true` induces `cycleThreeBiasMatrix` with reward
`![1, 0, 0]`; `false` transitions deterministically to state `0` with reward `![0, 1, 1]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finThreeMDP : FiniteMDP (Fin 3) Bool where
  trans s a s' := cond a (cycleThreeBiasMatrix s s') (if s' = 0 then 1 else 0)
  trans_nonneg s a s' := by
    cases a
    · simp only [Bool.cond_false]; split_ifs <;> norm_num
    · exact Matrix.nonneg_of_mem_rowStochastic cycleThreeBiasMatrix_mem_rowStochastic
  trans_sum_eq_one s a := by
    cases a
    · simp only [Bool.cond_false, Fin.sum_univ_three]; norm_num
    · exact Matrix.sum_row_of_mem_rowStochastic cycleThreeBiasMatrix_mem_rowStochastic s
  reward s a := cond a (![(1 : ℝ), 0, 0] s) (![(0 : ℝ), 1, 1] s)

/-- Under policy `fun _ ↦ true`, `finThreeMDP` induces `cycleThreeBiasMatrix`. -/
theorem inducedTransition_finThreeMDP_true :
    finThreeMDP.inducedTransition (fun _ ↦ true) = cycleThreeBiasMatrix := by ext s s'; rfl

/-- Under `fun _ ↦ false`, `finThreeMDP` does not induce `cycleThreeBiasMatrix`. -/
theorem inducedTransition_finThreeMDP_false_ne :
    finThreeMDP.inducedTransition (fun _ ↦ false) ≠ cycleThreeBiasMatrix := by
  intro h; have h01 := congrFun₂ h 0 1
  norm_num [FiniteMDP.inducedTransition_apply, finThreeMDP, cycleThreeBiasMatrix_apply] at h01

/-- Explicit value function `![14 / 13, 2 / 13, 4 / 13]` of `finThreeMDP` under `true`,
`γ = 1 / 2`. -/
theorem mdpValueFunction_finThreeMDP_true :
    mdpValueFunction finThreeMDP (fun _ ↦ true) (1 / 2) = ![(14 / 13 : ℝ), 2 / 13, 4 / 13] := by
  let v : Fin 3 → ℝ := ![(14 / 13 : ℝ), 2 / 13, 4 / 13]
  have hv : IsBellmanSolution (finThreeMDP.inducedTransition (fun _ ↦ true)) (1 / 2)
      (finThreeMDP.inducedReward (fun _ ↦ true)) v := by
    rw [isBellmanSolution_iff, inducedTransition_finThreeMDP_true]; ext s
    fin_cases s <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cycleThreeBiasMatrix_apply, FiniteMDP.inducedReward_apply, finThreeMDP]
  exact ((isBellmanSolution_iff_eq_valueFunction
    (finThreeMDP.inducedTransition_mem_rowStochastic (fun _ ↦ true))
    (by norm_num) (by norm_num) _ v).mp hv).symm

/-- Explicit value function `![0, 1, 1]` for `finThreeMDP`, policy `false`, `γ = 1 / 2`. -/
theorem mdpValueFunction_finThreeMDP_false :
    mdpValueFunction finThreeMDP (fun _ ↦ false) (1 / 2) = ![(0 : ℝ), 1, 1] := by
  let v : Fin 3 → ℝ := ![(0 : ℝ), 1, 1]
  have hv : IsBellmanSolution (finThreeMDP.inducedTransition (fun _ ↦ false)) (1 / 2)
      (finThreeMDP.inducedReward (fun _ ↦ false)) v := by
    rw [isBellmanSolution_iff]; ext s
    fin_cases s <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      FiniteMDP.inducedTransition_apply, FiniteMDP.inducedReward_apply, finThreeMDP]
  exact ((isBellmanSolution_iff_eq_valueFunction
    (finThreeMDP.inducedTransition_mem_rowStochastic (fun _ ↦ false))
    (by norm_num) (by norm_num) _ v).mp hv).symm

/-- Stationary expected return `2 / 5` on `finThreeMDP` under `true` at `γ = 1 / 2`. -/
theorem stationaryReturn_finThreeMDP_true :
    ∑ s : Fin 3, stationaryDist cycleThreeBiasMatrix s *
        mdpValueFunction finThreeMDP (fun _ ↦ true) (1 / 2) s = 2 / 5 ∧
      (∑ s : Fin 3, finThreeMDP.inducedReward (fun _ ↦ true) s *
        stationaryDist cycleThreeBiasMatrix s) / (1 - (1 / 2 : ℝ)) = 2 / 5 := by
  rw [mdpValueFunction_finThreeMDP_true, stationaryDist_cycleThreeBiasMatrix]
  norm_num [Fin.sum_univ_three, FiniteMDP.inducedReward_apply, finThreeMDP]

end Witness

end Papers.arxiv_2605_00532
