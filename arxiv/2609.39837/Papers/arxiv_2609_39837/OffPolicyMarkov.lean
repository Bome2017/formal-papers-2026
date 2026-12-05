module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PrimitiveMixingExt
public import Papers.arxiv_2609_39837.RegularizedMDP
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Off-Policy Markov Trajectory Space, Output Law, and Filtration

Behavior-policy exploration, stationary distribution constants, exponential mixing, off-policy
batch parameters, and the canonical Markov trajectory space / filtration for Algorithm 2 of Chen,
Li, Sun, and Wei (`arXiv:2609.39837v1`).

## Main declarations

- Exploration & stationary chain: `IsFullSupportBehavior`, `IsErgodicBehavior`,
  `behaviorStatState`, `behaviorStatState_pos`, `isProbDist_behaviorStatState`,
  `isStationaryMeasure_behaviorStatState`, `behaviorStatState_eq_of_isStationary`,
  `behaviorStatSA`, `behaviorStatSA_pos`, `exists_behavior_exp_mixing`,
  `abs_pow_stateTransitionMatrix_sub_behaviorStatState_le`, `behaviorSigmaMin`, `behaviorSigmaMax`.
- Batch params: `IsOffPolicyBatchParams`.
- Trajectory & output sampling: `BehaviorStep`, `behaviorStepEquivProd`, `BehaviorPath`,
  `behaviorStepPMF`, `behaviorStepKernel`, `integral_behaviorStepKernel`,
  `integral_pow_behaviorStepKernel_state`, `behaviorPathMeasure`,
  `isMarkovChain_behaviorPathMeasure`, `pmdContraction`, `kHatPMF`, `kHatPMF_toReal_eq_inv_pow`,
  `kHatMeasure`, `offPolicyProdMeasure`, `integral_offPolicyProdMeasure`.
- Filtration & prefix measurability: `batchOffset`, `histFiltration`, `pathPrefix`, `sampleState`,
  `sampleNextState`, `sampleAction`, `prefixLift`, `factors_prefix_of_le`,
  `stronglyMeasurable_piLE_of_factors_prefix`,
  `stronglyMeasurable_histFiltration_of_factors_prefix`, `integrable_of_factors_prefix`,
  `sampleState_zero_factors_prefix`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Behavior-Policy Exploration, Stationary Constants, and Mixing -/

section BehaviorExploration
variable {S A : Type*}

/-- Full-support behavior policy: $\pi_b(a \mid s) > 0$ for all $(s, a)$. -/
def IsFullSupportBehavior (π_b : S → PMF A) : Prop := ∀ s a, 0 < (π_b s a).toReal
lemma isFullSupportBehavior_def (π_b : S → PMF A) :
    IsFullSupportBehavior π_b = ∀ s a, 0 < (π_b s a).toReal := by unfold IsFullSupportBehavior; rfl
@[simp, grind =] lemma isFullSupportBehavior_iff {π_b : S → PMF A} :
    IsFullSupportBehavior π_b ↔ ∀ s a, 0 < (π_b s a).toReal := by unfold IsFullSupportBehavior; rfl
lemma IsFullSupportBehavior.pos {π_b : S → PMF A} (hπ : IsFullSupportBehavior π_b)
    (s : S) (a : A) : 0 < (π_b s a).toReal := hπ s a

/-- Behavior-policy coverage and ergodicity assumption:
$\pi_b$ has full support and $P_{\mathcal{S}}^{\pi_b}$ is irreducible and aperiodic. -/
def IsErgodicBehavior [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → PMF S) (π_b : S → PMF A) : Prop :=
  IsFullSupportBehavior π_b ∧
    (stateTransitionMatrix P π_b).IsIrreducible ∧ (stateTransitionMatrix P π_b).IsAperiodic

section
variable [Fintype S] [DecidableEq S] [Fintype A]
lemma isErgodicBehavior_def (P : S → A → PMF S) (π_b : S → PMF A) :
    IsErgodicBehavior P π_b = (IsFullSupportBehavior π_b ∧
      (stateTransitionMatrix P π_b).IsIrreducible ∧ (stateTransitionMatrix P π_b).IsAperiodic) := by
  unfold IsErgodicBehavior; rfl
@[simp, grind =] lemma isErgodicBehavior_iff {P : S → A → PMF S} {π_b : S → PMF A} :
    IsErgodicBehavior P π_b ↔ IsFullSupportBehavior π_b ∧
      (stateTransitionMatrix P π_b).IsIrreducible ∧ (stateTransitionMatrix P π_b).IsAperiodic := by
  unfold IsErgodicBehavior; rfl
lemma IsErgodicBehavior.fullSupport {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) : IsFullSupportBehavior π_b := hErg.1
lemma IsErgodicBehavior.isIrreducible {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) : (stateTransitionMatrix P π_b).IsIrreducible := hErg.2.1
lemma IsErgodicBehavior.isAperiodic {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) : (stateTransitionMatrix P π_b).IsAperiodic := hErg.2.2
end

section StationaryBehavior
variable [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]

section
variable (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)

/-- Unique stationary state distribution $\nu^{\pi_b}$ of $P_{\mathcal{S}}^{\pi_b}$. -/
def behaviorStatState : S → ℝ :=
  (hErg.isIrreducible.isUnichain (isStochasticMatrix_stateTransitionMatrix P π_b)).stationary
lemma behaviorStatState_def : behaviorStatState P π_b hErg = (hErg.isIrreducible.isUnichain
    (isStochasticMatrix_stateTransitionMatrix P π_b)).stationary := by
  unfold behaviorStatState; rfl
/-- Strict positivity $\nu^{\pi_b}(s) > 0$. -/
theorem behaviorStatState_pos (s : S) : 0 < behaviorStatState P π_b hErg s :=
  hErg.isIrreducible.stationary_pos_of_isStochasticMatrix
    (isStochasticMatrix_stateTransitionMatrix P π_b) s
/-- `behaviorStatState` is a finite probability distribution. -/
theorem isProbDist_behaviorStatState : IsProbDist (behaviorStatState P π_b hErg) :=
  hErg.isIrreducible.isProbDist_stationary (isStochasticMatrix_stateTransitionMatrix P π_b)
/-- `behaviorStatState` satisfies $(\nu^{\pi_b})^\top P_{\mathcal{S}}^{\pi_b} =
(\nu^{\pi_b})^\top$. -/
theorem isStationaryMeasure_behaviorStatState :
    IsStationaryMeasure (stateTransitionMatrix P π_b) (behaviorStatState P π_b hErg) :=
  hErg.isIrreducible.isStationaryMeasure_stationary (isStochasticMatrix_stateTransitionMatrix P π_b)
end

/-- Uniqueness of `behaviorStatState` among stationary probability distributions. -/
theorem behaviorStatState_eq_of_isStationary {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {ν : S → ℝ} (hν_prob : IsProbDist ν)
    (hν_stat : IsStationaryMeasure (stateTransitionMatrix P π_b) ν) :
    ν = behaviorStatState P π_b hErg :=
  hErg.isIrreducible.eq_stationary (isStochasticMatrix_stateTransitionMatrix P π_b) hν_prob hν_stat

section
variable (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)

/-- Stationary state-action distribution $\sigma^{\pi_b}(s, a) := \nu^{\pi_b}(s)\,\pi_b(a \mid
s)$. -/
def behaviorStatSA (sa : S × A) : ℝ :=
  behaviorStatState P π_b hErg sa.1 * (π_b sa.1 sa.2).toReal
lemma behaviorStatSA_def : behaviorStatSA P π_b hErg = fun sa ↦
    behaviorStatState P π_b hErg sa.1 * (π_b sa.1 sa.2).toReal := by unfold behaviorStatSA; rfl
@[simp, grind =] lemma behaviorStatSA_apply (sa : S × A) : behaviorStatSA P π_b hErg sa =
    behaviorStatState P π_b hErg sa.1 * (π_b sa.1 sa.2).toReal := by unfold behaviorStatSA; rfl
theorem behaviorStatSA_pos (sa : S × A) : 0 < behaviorStatSA P π_b hErg sa :=
  mul_pos (behaviorStatState_pos P π_b hErg sa.1) (hErg.fullSupport.pos sa.1 sa.2)

theorem isProbDist_behaviorStatSA : IsProbDist (behaviorStatSA P π_b hErg) := by
  refine isProbDist_iff.mpr ⟨fun sa ↦ (behaviorStatSA_pos P π_b hErg sa).le, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [behaviorStatSA_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact (isProbDist_behaviorStatState P π_b hErg).sum_eq_one

theorem isStationaryMeasure_behaviorStatSA :
    IsStationaryMeasure (stateActionTransitionMatrix P π_b) (behaviorStatSA P π_b hErg) := by
  simpa only [behaviorStatSA_def] using isStationaryMeasure_stateActionTransitionMatrix P π_b
    (isStationaryMeasure_behaviorStatState P π_b hErg)

lemma behaviorStatSA_le_one (sa : S × A) : behaviorStatSA P π_b hErg sa ≤ 1 :=
  (isProbDist_behaviorStatSA P π_b hErg).le_one sa

/-- Exponential total-variation mixing of the ergodic behavior chain: there exist $m_b > 0$ and
$\kappa_b \in (0, 1)$
such that $d_{\mathrm{TV}}((P_{\mathcal{S}}^{\pi_b})^t(s, \cdot), \nu^{\pi_b}) \le m_b \kappa_b^t$.
-/
theorem exists_behavior_exp_mixing :
    ∃ (m_b κ_b : ℝ), 0 < m_b ∧ κ_b ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ (t : ℕ) (s : S),
      tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
        (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t :=
  hErg.isIrreducible.exists_exp_tvDistVec_pow_le_of_isAperiodic
    (isStochasticMatrix_stateTransitionMatrix P π_b) hErg.isAperiodic
end

/-- Coordinatewise mixing difference bound derived from total-variation mixing. -/
theorem abs_pow_stateTransitionMatrix_sub_behaviorStatState_le
    {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    {m_b κ_b : ℝ} (hmix : ∀ (t : ℕ) (s : S), tvDistVec
      (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s') (behaviorStatState P π_b hErg) ≤
      m_b * κ_b ^ t) (t : ℕ) (s s' : S) :
    |(stateTransitionMatrix P π_b ^ t) s s' - behaviorStatState P π_b hErg s'| ≤ m_b * κ_b ^ t := by
  have hrow : ∑ x : S, (stateTransitionMatrix P π_b ^ t) s x =
      ∑ x : S, behaviorStatState P π_b hErg x := by
    rw [(isStochasticMatrix_pow_stateTransitionMatrix P π_b t).row_sum s,
      (isProbDist_behaviorStatState P π_b hErg).sum_eq_one]
  simpa only [Finset.sum_singleton] using (abs_sum_sub_le_tvDistVec hrow {s'}).trans (hmix t s)

section SigmaExtremes
variable [Nonempty A] (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)

/-- Minimum stationary behavior probability $\widetilde{\sigma}_b := \min_{s, a}
\sigma^{\pi_b}(s, a)$. -/
def behaviorSigmaMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (behaviorStatSA P π_b hErg)
lemma behaviorSigmaMin_def : behaviorSigmaMin P π_b hErg =
    Finset.univ.inf' Finset.univ_nonempty (behaviorStatSA P π_b hErg) := by
  unfold behaviorSigmaMin; rfl
/-- Maximum stationary behavior probability $\overline{\sigma}_b := \max_{s, a}
\sigma^{\pi_b}(s, a)$. -/
def behaviorSigmaMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (behaviorStatSA P π_b hErg)
lemma behaviorSigmaMax_def : behaviorSigmaMax P π_b hErg =
    Finset.univ.sup' Finset.univ_nonempty (behaviorStatSA P π_b hErg) := by
  unfold behaviorSigmaMax; rfl
/-- Positivity $\widetilde{\sigma}_b > 0$. -/
theorem behaviorSigmaMin_pos : 0 < behaviorSigmaMin P π_b hErg := by
  rw [behaviorSigmaMin_def, Finset.lt_inf'_iff]; exact fun sa _ ↦ behaviorStatSA_pos P π_b hErg sa
theorem behaviorSigmaMin_le (sa : S × A) :
    behaviorSigmaMin P π_b hErg ≤ behaviorStatSA P π_b hErg sa :=
  behaviorSigmaMin_def P π_b hErg ▸ Finset.inf'_le (behaviorStatSA P π_b hErg) (Finset.mem_univ sa)
theorem le_behaviorSigmaMax (sa : S × A) :
    behaviorStatSA P π_b hErg sa ≤ behaviorSigmaMax P π_b hErg :=
  behaviorSigmaMax_def P π_b hErg ▸ Finset.le_sup' (behaviorStatSA P π_b hErg) (Finset.mem_univ sa)
theorem behaviorSigmaMin_le_behaviorSigmaMax :
    behaviorSigmaMin P π_b hErg ≤ behaviorSigmaMax P π_b hErg :=
  let ⟨s₀⟩ := ‹Nonempty S›; let ⟨a₀⟩ := ‹Nonempty A›
  (behaviorSigmaMin_le P π_b hErg (s₀, a₀)).trans (le_behaviorSigmaMax P π_b hErg (s₀, a₀))
theorem behaviorSigmaMax_le_one : behaviorSigmaMax P π_b hErg ≤ 1 := by
  rw [behaviorSigmaMax_def, Finset.sup'_le_iff]
  exact fun sa _ ↦ behaviorStatSA_le_one P π_b hErg sa
theorem behaviorSigmaMin_le_one : behaviorSigmaMin P π_b hErg ≤ 1 :=
  (behaviorSigmaMin_le_behaviorSigmaMax P π_b hErg).trans (behaviorSigmaMax_le_one P π_b hErg)
end SigmaExtremes
end StationaryBehavior
end BehaviorExploration

/-! ### 2. Algorithmic Conditions for Off-Policy Batch TD--PMD -/

section BatchParams

/-- Algorithmic conditions for finite-batch off-policy TD--PMD: constant critic stepsize $0 <
\alpha \le 1$, positive batch
lengths $B_k \ge 1$, and nonnegative normalized weights $\sum_{t=0}^{B_k - 1} c_t^k = 1$. -/
def IsOffPolicyBatchParams (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ (∀ k : ℕ, 1 ≤ B k) ∧
    (∀ k t : ℕ, t < B k → 0 ≤ c k t) ∧ (∀ k : ℕ, ∑ t ∈ Finset.range (B k), c k t = 1)
lemma isOffPolicyBatchParams_def (B : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (α : ℝ) :
    IsOffPolicyBatchParams B c α = (0 < α ∧ α ≤ 1 ∧ (∀ k : ℕ, 1 ≤ B k) ∧
      (∀ k t : ℕ, t < B k → 0 ≤ c k t) ∧ (∀ k : ℕ, ∑ t ∈ Finset.range (B k), c k t = 1)) := by
  unfold IsOffPolicyBatchParams; rfl
@[simp, grind =] lemma isOffPolicyBatchParams_iff {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} :
    IsOffPolicyBatchParams B c α ↔ 0 < α ∧ α ≤ 1 ∧ (∀ k : ℕ, 1 ≤ B k) ∧
      (∀ k t : ℕ, t < B k → 0 ≤ c k t) ∧ (∀ k : ℕ, ∑ t ∈ Finset.range (B k), c k t = 1) := by
  unfold IsOffPolicyBatchParams; rfl

section
variable {B : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {α : ℝ} (hB : IsOffPolicyBatchParams B c α)
include hB
lemma IsOffPolicyBatchParams.alpha_pos : 0 < α := (isOffPolicyBatchParams_iff.mp hB).1
lemma IsOffPolicyBatchParams.alpha_le_one : α ≤ 1 := (isOffPolicyBatchParams_iff.mp hB).2.1
lemma IsOffPolicyBatchParams.batch_pos (k : ℕ) : 1 ≤ B k :=
  (isOffPolicyBatchParams_iff.mp hB).2.2.1 k
lemma IsOffPolicyBatchParams.weight_nonneg {k t : ℕ} (ht : t < B k) : 0 ≤ c k t :=
  (isOffPolicyBatchParams_iff.mp hB).2.2.2.1 k t ht
lemma IsOffPolicyBatchParams.sum_weights (k : ℕ) : ∑ t ∈ Finset.range (B k), c k t = 1 :=
  (isOffPolicyBatchParams_iff.mp hB).2.2.2.2 k
lemma IsOffPolicyBatchParams.weight_le_one {k t : ℕ} (ht : t < B k) : c k t ≤ 1 :=
  (Finset.single_le_sum (fun _ hi ↦ hB.weight_nonneg (Finset.mem_range.mp hi))
    (Finset.mem_range.mpr ht)).trans_eq (hB.sum_weights k)
end
end BatchParams

/-! ### 3. Canonical Behavior Trajectory Space, Output Law, and Filtration -/

section TrajectorySpace

/-- Augmented Markov state `(prevAction, state)` recording the action taken to enter `state`
(`none` at initial step $t = 0$). -/
@[ext] structure BehaviorStep (A S : Type*) where
  /-- Action taken in the preceding transition (`none` at time $0$). -/
  prevAction : Option A
  /-- Current MDP state. -/
  state : S
deriving DecidableEq

/-- Equivalence between `BehaviorStep A S` and `Option A × S`. -/
def behaviorStepEquivProd (A S : Type*) : BehaviorStep A S ≃ Option A × S where
  toFun x := (x.prevAction, x.state)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

@[simp] lemma behaviorStepEquivProd_apply {A S : Type*} (x : BehaviorStep A S) :
    behaviorStepEquivProd A S x = (x.prevAction, x.state) := by unfold behaviorStepEquivProd; rfl
@[simp] lemma behaviorStepEquivProd_symm_apply {A S : Type*} (p : Option A × S) :
    (behaviorStepEquivProd A S).symm p = ⟨p.1, p.2⟩ := by unfold behaviorStepEquivProd; rfl

instance instFintypeBehaviorStep (A S : Type*) [Fintype A] [Fintype S] :
    Fintype (BehaviorStep A S) := Fintype.ofEquiv (Option A × S) (behaviorStepEquivProd A S).symm
instance instCountableBehaviorStep (A S : Type*) [Countable A] [Countable S] :
    Countable (BehaviorStep A S) := (behaviorStepEquivProd A S).injective.countable
instance instNonemptyBehaviorStep (A S : Type*) [Nonempty S] : Nonempty (BehaviorStep A S) :=
  ⟨⟨none, Classical.arbitrary S⟩⟩

/-- Discrete $\sigma$-algebra on `BehaviorStep A S`. -/
scoped instance instMeasurableSpaceBehaviorStep (A S : Type*) :
    MeasurableSpace (BehaviorStep A S) := ⊤
scoped instance instDiscreteMeasurableSpaceBehaviorStep (A S : Type*) :
    DiscreteMeasurableSpace (BehaviorStep A S) := ⟨fun _ ↦ trivial⟩

/-- Sample-path space $\mathbb{N} \to \mathrm{BehaviorStep}\,A\,S$ for the behavior trajectory. -/
abbrev BehaviorPath (A S : Type*) : Type _ := ℕ → BehaviorStep A S

section BehaviorChain
variable {S A : Type*}

/-- One-step transition PMF of the augmented behavior chain: sample $a' \sim \pi_b(\cdot \mid s)$
and then $s' \sim P(\cdot \mid s, a')$, returning `(some a', s')`. -/
def behaviorStepPMF (P : S → A → PMF S) (π_b : S → PMF A)
    (step : BehaviorStep A S) : PMF (BehaviorStep A S) :=
  (π_b step.state).bind fun a' ↦ (P step.state a').map fun s' ↦ ⟨some a', s'⟩

lemma behaviorStepPMF_def (P : S → A → PMF S) (π_b : S → PMF A) (step : BehaviorStep A S) :
    behaviorStepPMF P π_b step = (π_b step.state).bind fun a' ↦
      (P step.state a').map fun s' ↦ ⟨some a', s'⟩ := by unfold behaviorStepPMF; rfl

@[simp, grind =] lemma behaviorStepPMF_apply_some (P : S → A → PMF S) (π_b : S → PMF A)
    (step : BehaviorStep A S) (a : A) (s' : S) :
    behaviorStepPMF P π_b step ⟨some a, s'⟩ = π_b step.state a * P step.state a s' := by
  classical
  rw [behaviorStepPMF_def, PMF.bind_apply]
  have hterm (a' : A) : ((P step.state a').map fun s'' ↦ BehaviorStep.mk (some a') s'')
      ⟨some a, s'⟩ = if a' = a then P step.state a s' else 0 := by
    rw [PMF.map_apply]; by_cases ha : a' = a
    · subst ha; rw [ite_eq_left rfl, tsum_eq_single s'] <;> simp +contextual [Ne.symm]
    · exact (tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha]).trans (ite_eq_right ha).symm
  simp_rw [hterm, mul_ite, mul_zero]; rw [tsum_eq_single a] <;> simp +contextual

@[simp, grind =] lemma behaviorStepPMF_apply_none (P : S → A → PMF S) (π_b : S → PMF A)
    (step : BehaviorStep A S) (s' : S) : behaviorStepPMF P π_b step ⟨none, s'⟩ = 0 := by
  classical
  rw [behaviorStepPMF_def, PMF.bind_apply]
  exact tsum_eq_zero_iff.mpr fun _ ↦ by
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ ↦ by simp), mul_zero]

/-- One-step Markov kernel on `BehaviorStep A S` induced by `behaviorStepPMF`. -/
def behaviorStepKernel [Countable S] [Countable A] (P : S → A → PMF S) (π_b : S → PMF A) :
    Kernel (BehaviorStep A S) (BehaviorStep A S) := Kernel.ofPMF (behaviorStepPMF P π_b)
lemma behaviorStepKernel_def [Countable S] [Countable A] (P : S → A → PMF S) (π_b : S → PMF A) :
    behaviorStepKernel P π_b = Kernel.ofPMF (behaviorStepPMF P π_b) := by
  unfold behaviorStepKernel; rfl
instance instIsMarkovKernelBehaviorStepKernel [Countable S] [Countable A]
    (P : S → A → PMF S) (π_b : S → PMF A) : IsMarkovKernel (behaviorStepKernel P π_b) := by
  rw [behaviorStepKernel_def]; infer_instance

/-- Expectation of a test function under one transition of `behaviorStepKernel`. -/
theorem integral_behaviorStepKernel [Fintype S] [Fintype A] (P : S → A → PMF S) (π_b : S → PMF A)
    (step : BehaviorStep A S) (f : BehaviorStep A S → ℝ) :
    ∫ next, f next ∂(behaviorStepKernel P π_b step) = ∑ a' : A, (π_b step.state a').toReal *
      ∑ s' : S, (P step.state a' s').toReal * f ⟨some a', s'⟩ := by
  rw [behaviorStepKernel_def, Kernel.ofPMF_apply, PMF.integral_eq_sum,
    Fintype.sum_equiv (behaviorStepEquivProd A S) _ (fun p ↦
      (behaviorStepPMF P π_b step ⟨p.1, p.2⟩).toReal * f ⟨p.1, p.2⟩) (fun x ↦ by cases x; rfl),
    Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_eq_zero (fun s' _ ↦ by simp :
      ∀ s' ∈ (Finset.univ : Finset S), (behaviorStepPMF P π_b step ⟨none, s'⟩).toReal *
        f ⟨none, s'⟩ = 0), zero_add]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [behaviorStepPMF_apply_some, ENNReal.toReal_mul, mul_assoc]

/-- The $t$-step state marginal of `behaviorStepKernel ^ t` matches
`(stateTransitionMatrix P π_b ^ t)`. -/
theorem integral_pow_behaviorStepKernel_state [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → PMF S) (π_b : S → PMF A) (t : ℕ) (step : BehaviorStep A S) (f : S → ℝ) :
    ∫ y, f y.state ∂((behaviorStepKernel P π_b ^ t) step) =
      ∑ s' : S, (stateTransitionMatrix P π_b ^ t) step.state s' * f s' := by
  induction t generalizing step with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac' _ _
      (measurable_of_finite _).stronglyMeasurable, Finset.sum_eq_single step.state] <;>
      simp +contextual [eq_comm]
  | succ t ih =>
    rw [show (behaviorStepKernel P π_b ^ (t + 1) : Kernel _ _) =
        (behaviorStepKernel P π_b ^ t) ∘ₖ behaviorStepKernel P π_b by rw [Kernel.pow_add, pow_one],
      Kernel.integral_comp Integrable.of_finite]
    simp_rw [ih, integral_behaviorStepKernel, Finset.mul_sum]
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_comm, pow_succ', Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← stateTransitionMatrix_apply]

/-- Canonical Markov-chain probability measure on `BehaviorPath A S` started from `⟨none, s₀⟩`. -/
def behaviorPathMeasure [Countable S] [Countable A]
    (P : S → A → PMF S) (π_b : S → PMF A) (s₀ : S) : Measure (BehaviorPath A S) :=
  markovChainLaw (Measure.dirac ⟨none, s₀⟩) (behaviorStepKernel P π_b)
lemma behaviorPathMeasure_def [Countable S] [Countable A] (P : S → A → PMF S) (π_b : S → PMF A)
    (s₀ : S) : behaviorPathMeasure P π_b s₀ =
      markovChainLaw (Measure.dirac ⟨none, s₀⟩) (behaviorStepKernel P π_b) := by
  unfold behaviorPathMeasure; rfl
instance instIsProbabilityMeasureBehaviorPathMeasure [Countable S] [Countable A]
    (P : S → A → PMF S) (π_b : S → PMF A) (s₀ : S) :
    IsProbabilityMeasure (behaviorPathMeasure P π_b s₀) := by
  rw [behaviorPathMeasure_def]; infer_instance

/-- The coordinate process on `BehaviorPath A S` is a homogeneous Markov chain under
`behaviorPathMeasure`. -/
theorem isMarkovChain_behaviorPathMeasure [Countable S] [Countable A] (P : S → A → PMF S)
    (π_b : S → PMF A) (s₀ : S) : IsMarkovChain Filtration.piLE
      (fun n (ω : BehaviorPath A S) ↦ ω n) (behaviorStepKernel P π_b)
      (behaviorPathMeasure P π_b s₀) := by
  simpa only [behaviorPathMeasure_def] using
    isMarkovChain_markovChainLaw (Measure.dirac ⟨none, s₀⟩) (behaviorStepKernel P π_b)
end BehaviorChain

section OutputSampling

/-- Per-step contraction factor $\rho := (1 + \eta \tau)^{-1}$ for exponentially weighted policy
averaging. -/
def pmdContraction (η τ : ℝ) : ℝ := (1 + η * τ)⁻¹
lemma pmdContraction_def (η τ : ℝ) : pmdContraction η τ = (1 + η * τ)⁻¹ := by
  unfold pmdContraction; rfl
lemma pmdContraction_pos {η τ : ℝ} (hη : 0 < η) (hτ : 0 ≤ τ) : 0 < pmdContraction η τ := by
  rw [pmdContraction_def]; positivity
lemma pmdContraction_lt_one {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) : pmdContraction η τ < 1 := by
  rw [pmdContraction_def]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
lemma inv_pmdContraction (η τ : ℝ) : (pmdContraction η τ)⁻¹ = 1 + η * τ := by
  rw [pmdContraction_def, inv_inv]
lemma inv_pmdContraction_sub_one (η τ : ℝ) : (pmdContraction η τ)⁻¹ - 1 = η * τ := by
  rw [inv_pmdContraction]; ring

section
variable (K : ℕ) (hK : 0 < K) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)
include hK hη hτ

lemma isProbDist_kHatWeights : IsProbDist (fun k : Fin K ↦ (1 - pmdContraction η τ) *
    pmdContraction η τ ^ (K - k.1 - 1) / (1 - pmdContraction η τ ^ K)) := by
  set ρ := pmdContraction η τ
  have hρ₀ := pmdContraction_pos hη hτ.le; have hρ₁ := pmdContraction_lt_one hη hτ
  have hden : 0 < 1 - ρ ^ K := sub_pos.mpr (pow_lt_one₀ hρ₀.le hρ₁ hK.ne')
  refine isProbDist_iff.mpr ⟨fun _ ↦ div_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁.le)
    (pow_nonneg hρ₀.le _)) hden.le, ?_⟩
  have hsum : ∑ k : Fin K, (1 - ρ) * ρ ^ (K - k.1 - 1) = 1 - ρ ^ K := by
    rw [← Finset.mul_sum, Fintype.sum_equiv Fin.revPerm _ (fun j : Fin K ↦ ρ ^ j.1)
        fun k ↦ by simp only [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub],
      Fin.sum_univ_eq_sum_range (fun j ↦ ρ ^ j) K, mul_comm, geom_sum_mul_neg]
  simp_rw [← Finset.sum_div, hsum, div_self hden.ne']

/-- Exponentially weighted output-index distribution $\widehat{K} \in \{0, \dots, K - 1\}$ with
$\mathbb{P}(\widehat{K} = k) = \frac{(1 - \rho)\rho^{K - k - 1}}{1 - \rho^K}$. -/
def kHatPMF : PMF (Fin K) := (isProbDist_kHatWeights K hK hη hτ).toPMF
lemma kHatPMF_def : kHatPMF K hK hη hτ = (isProbDist_kHatWeights K hK hη hτ).toPMF := by
  unfold kHatPMF; rfl
@[simp, grind =] lemma kHatPMF_toReal (k : Fin K) : (kHatPMF K hK hη hτ k).toReal =
    (1 - pmdContraction η τ) * pmdContraction η τ ^ (K - k.1 - 1) / (1 - pmdContraction η τ ^ K) :=
  (isProbDist_kHatWeights K hK hη hτ).toReal_toPMF_apply k

/-- Inverse-contraction form of the $\widehat{K}$ probability mass:
$\mathbb{P}(\widehat{K} = k) = \frac{\rho^{-1} - 1}{\rho^{-K} - 1} \rho^{-k}$. -/
theorem kHatPMF_toReal_eq_inv_pow (k : Fin K) : (kHatPMF K hK hη hτ k).toReal =
    ((pmdContraction η τ)⁻¹ - 1) / ((pmdContraction η τ)⁻¹ ^ K - 1) *
      (pmdContraction η τ)⁻¹ ^ k.1 := by
  let ρ := pmdContraction η τ
  have hρ₀ : 0 < ρ := pmdContraction_pos hη hτ.le; have hρ₁ : ρ < 1 := pmdContraction_lt_one hη hτ
  have hden₁ : 1 - ρ ^ K ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ₀.le hρ₁ hK.ne')).ne'
  have hden₂ : ρ⁻¹ ^ K - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ ((one_lt_inv₀ hρ₀).mpr hρ₁) hK.ne')).ne'
  have hKeq : K - k.1 - 1 + 1 + k.1 = K := by have := k.isLt; omega
  rw [kHatPMF_toReal]; change (1 - ρ) * ρ ^ (K - k.1 - 1) / (1 - ρ ^ K) =
    (ρ⁻¹ - 1) / (ρ⁻¹ ^ K - 1) * ρ⁻¹ ^ k.1
  rw [div_mul_eq_mul_div, div_eq_div_iff hden₁ hden₂, inv_pow, inv_pow]
  field_simp [hρ₀.ne']; rw [← pow_succ', ← pow_add, hKeq]

/-- Measure on `Fin K` induced by `kHatPMF`. -/
def kHatMeasure : Measure (Fin K) := (kHatPMF K hK hη hτ).toMeasure
lemma kHatMeasure_def : kHatMeasure K hK hη hτ = (kHatPMF K hK hη hτ).toMeasure := by
  unfold kHatMeasure; rfl
instance instIsProbabilityMeasureKHatMeasure : IsProbabilityMeasure (kHatMeasure K hK hη hτ) := by
  rw [kHatMeasure_def]; infer_instance
end

section
variable {S A : Type*} [Countable S] [Countable A] (P : S → A → PMF S) (π_b : S → PMF A)
  (s₀ : S) (K : ℕ) (hK : 0 < K) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ)

/-- Joint product probability measure of the Markov behavior trajectory and independent output
index $\widehat{K} \in \{0, \dots, K - 1\}$. -/
def offPolicyProdMeasure : Measure (BehaviorPath A S × Fin K) :=
  (behaviorPathMeasure P π_b s₀).prod (kHatMeasure K hK hη hτ)
lemma offPolicyProdMeasure_def : offPolicyProdMeasure P π_b s₀ K hK hη hτ =
    (behaviorPathMeasure P π_b s₀).prod (kHatMeasure K hK hη hτ) := by
  unfold offPolicyProdMeasure; rfl
instance instIsProbabilityMeasureOffPolicyProdMeasure :
    IsProbabilityMeasure (offPolicyProdMeasure P π_b s₀ K hK hη hτ) := by
  rw [offPolicyProdMeasure_def]; infer_instance

/-- Fubini reduction for integrals over `offPolicyProdMeasure`. -/
theorem integral_offPolicyProdMeasure {f : BehaviorPath A S → Fin K → ℝ}
    (hf : ∀ k : Fin K, Integrable (fun ω ↦ f ω k) (behaviorPathMeasure P π_b s₀)) :
    Integrable (fun p : BehaviorPath A S × Fin K ↦ f p.1 p.2)
        (offPolicyProdMeasure P π_b s₀ K hK hη hτ) ∧
      ∫ p : BehaviorPath A S × Fin K, f p.1 p.2 ∂(offPolicyProdMeasure P π_b s₀ K hK hη hτ) =
        ∑ k : Fin K, (kHatPMF K hK hη hτ k).toReal *
          ∫ ω, f ω k ∂(behaviorPathMeasure P π_b s₀) := by
  have hint : Integrable (fun p : BehaviorPath A S × Fin K ↦ f p.1 p.2)
      (offPolicyProdMeasure P π_b s₀ K hK hη hτ) := by
    rw [show (fun p : BehaviorPath A S × Fin K ↦ f p.1 p.2) = fun p ↦ ∑ k : Fin K,
        f p.1 k * (if p.2 = k then (1 : ℝ) else 0) from funext fun ⟨_, j⟩ ↦ by simp,
      offPolicyProdMeasure_def]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hf k).mul_prod
      (Integrable.of_finite (f := fun j : Fin K ↦ if j = k then (1 : ℝ) else 0)
        (μ := kHatMeasure K hK hη hτ))
  refine ⟨hint, ?_⟩
  rw [offPolicyProdMeasure_def, integral_prod_symm _ hint, kHatMeasure_def, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
end
end OutputSampling

section FiltrationAndSamples
variable {S A : Type*}

section
variable (B : ℕ → ℕ)
/-- Cumulative transition index $N_k := \sum_{\ell = 0}^{k - 1} B_\ell$ starting batch $k$. -/
def batchOffset (k : ℕ) : ℕ := ∑ ℓ ∈ Finset.range k, B ℓ
lemma batchOffset_def (k : ℕ) : batchOffset B k = ∑ ℓ ∈ Finset.range k, B ℓ := by
  unfold batchOffset; rfl
@[simp, grind =] lemma batchOffset_zero : batchOffset B 0 = 0 := by simp [batchOffset_def]
@[simp, grind =] lemma batchOffset_succ (k : ℕ) :
    batchOffset B (k + 1) = batchOffset B k + B k := by
  simp [batchOffset_def, Finset.sum_range_succ]
lemma batchOffset_mono : Monotone (batchOffset B) := fun _ _ hjk ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono hjk)
end

section
variable (A S : Type*) (B : ℕ → ℕ)
/-- History $\sigma$-algebra $\mathcal{H}_k := \sigma(\omega_0, \dots, \omega_{N_k})$ available
before sampling batch $k$. -/
@[instance_reducible]
def histFiltration (k : ℕ) : MeasurableSpace (BehaviorPath A S) := Filtration.piLE (batchOffset B k)
lemma histFiltration_def (k : ℕ) :
    histFiltration A S B k = Filtration.piLE (batchOffset B k) := by unfold histFiltration; rfl
lemma histFiltration_le (k : ℕ) : histFiltration A S B k ≤ MeasurableSpace.pi :=
  Filtration.piLE.le (batchOffset B k)
lemma histFiltration_mono {j k : ℕ} (hjk : j ≤ k) :
    histFiltration A S B j ≤ histFiltration A S B k := Filtration.piLE.mono (batchOffset_mono B hjk)
end

/-- Finite prefix projection $\omega \mapsto (\omega_0, \dots, \omega_n)$ on path space. -/
def pathPrefix (n : ℕ) (ω : BehaviorPath A S) : Fin (n + 1) → BehaviorStep A S := fun i ↦ ω i.1
lemma pathPrefix_def (n : ℕ) (ω : BehaviorPath A S) : pathPrefix n ω = fun i ↦ ω i.1 := by
  unfold pathPrefix; rfl
@[simp, grind =] lemma pathPrefix_apply (n : ℕ) (ω : BehaviorPath A S) (i : Fin (n + 1)) :
    pathPrefix n ω i = ω i.1 := by unfold pathPrefix; rfl

section
variable (B : ℕ → ℕ) (k t : ℕ) (ω : BehaviorPath A S)
/-- Sampled current state $s_t^k$ in batch $k$ at step $t$. -/
def sampleState : S := (ω (batchOffset B k + t)).state
lemma sampleState_def : sampleState B k t ω = (ω (batchOffset B k + t)).state := by
  unfold sampleState; rfl
@[simp, grind =] lemma sampleState_apply :
    sampleState B k t ω = (ω (batchOffset B k + t)).state := by unfold sampleState; rfl
/-- Sampled next state $s_{t+1}^k$ in batch $k$ at step $t$. -/
def sampleNextState : S := (ω (batchOffset B k + t + 1)).state
lemma sampleNextState_def : sampleNextState B k t ω = (ω (batchOffset B k + t + 1)).state := by
  unfold sampleNextState; rfl
@[simp, grind =] lemma sampleNextState_apply :
    sampleNextState B k t ω = (ω (batchOffset B k + t + 1)).state := by
  unfold sampleNextState; rfl
end

section
variable [Nonempty A] (B : ℕ → ℕ) (k t : ℕ) (ω : BehaviorPath A S)
/-- Sampled behavior action $a_t^k$ in batch $k$ at step $t$. -/
def sampleAction : A := (ω (batchOffset B k + t + 1)).prevAction.getD (Classical.arbitrary A)
lemma sampleAction_def : sampleAction B k t ω =
    (ω (batchOffset B k + t + 1)).prevAction.getD (Classical.arbitrary A) := by
  unfold sampleAction; rfl
@[simp, grind =] lemma sampleAction_apply : sampleAction B k t ω =
    (ω (batchOffset B k + t + 1)).prevAction.getD (Classical.arbitrary A) := by
  unfold sampleAction; rfl
end

section PrefixMeasurability

/-- Restriction of a longer trajectory prefix `(ω_0, ..., ω_n)` to `(ω_0, ..., ω_m)` for
`m ≤ n`. -/
def prefixLift {m n : ℕ} (hmn : m ≤ n) (w : Fin (n + 1) → BehaviorStep A S) :
    Fin (m + 1) → BehaviorStep A S := fun i ↦ w (Fin.castLE (Nat.succ_le_succ hmn) i)

@[simp] lemma prefixLift_apply {m n : ℕ} (hmn : m ≤ n) (w : Fin (n + 1) → BehaviorStep A S)
    (i : Fin (m + 1)) : prefixLift hmn w i = w (Fin.castLE (Nat.succ_le_succ hmn) i) := by
  unfold prefixLift; rfl

@[simp] lemma prefixLift_pathPrefix {m n : ℕ} (hmn : m ≤ n) (ω : BehaviorPath A S) :
    prefixLift hmn (pathPrefix n ω) = pathPrefix m ω := by
  funext i; simp [prefixLift_apply, pathPrefix_apply]

/-- If `f` factors through `pathPrefix m` with `m ≤ n`, then `f` factors through `pathPrefix n`. -/
theorem factors_prefix_of_le {β : Type*} {m n : ℕ} (hmn : m ≤ n) {f : BehaviorPath A S → β}
    (hf : ∃ F : (Fin (m + 1) → BehaviorStep A S) → β, ∀ ω, f ω = F (pathPrefix m ω)) :
    ∃ G : (Fin (n + 1) → BehaviorStep A S) → β, ∀ ω, f ω = G (pathPrefix n ω) :=
  let ⟨F, hF⟩ := hf
  ⟨fun w ↦ F (prefixLift hmn w), fun ω ↦ by dsimp only; rw [hF ω, prefixLift_pathPrefix]⟩

/-- Any normed-group-valued function factoring through `pathPrefix n` is strongly measurable with
respect to `Filtration.piLE n`. -/
theorem stronglyMeasurable_piLE_of_factors_prefix [Finite S] [Finite A]
    {E : Type*} [NormedAddCommGroup E] (n : ℕ) {f : BehaviorPath A S → E}
    (hf : ∃ F : (Fin (n + 1) → BehaviorStep A S) → E, ∀ ω, f ω = F (pathPrefix n ω)) :
    StronglyMeasurable[Filtration.piLE n] f := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A; obtain ⟨F, hF⟩ := hf
  rw [show f = fun ω ↦ ∑ w : Fin (n + 1) → BehaviorStep A S,
      (pathPrefix n ⁻¹' {w}).indicator (fun _ ↦ F w) ω from funext fun ω ↦ by
    rw [hF ω, Finset.sum_eq_single (pathPrefix n ω)] <;>
      simp +contextual [Set.indicator_of_notMem, eq_comm]]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun w _ ↦
    stronglyMeasurable_const.indicator ?_
  rw [Filtration.piLE_eq_comap_prefix n]; exact ⟨{w}, measurableSet_singleton w, rfl⟩

/-- Any normed-group-valued function factoring through `pathPrefix (batchOffset B k)` is strongly
measurable with respect to `histFiltration A S B k`. -/
theorem stronglyMeasurable_histFiltration_of_factors_prefix [Finite S] [Finite A]
    {E : Type*} [NormedAddCommGroup E] (B : ℕ → ℕ) (k : ℕ)
    {f : BehaviorPath A S → E} (hf : ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → E,
      ∀ ω, f ω = F (pathPrefix (batchOffset B k) ω)) :
    StronglyMeasurable[histFiltration A S B k] f :=
  stronglyMeasurable_piLE_of_factors_prefix (batchOffset B k) hf

/-- Any normed-group-valued function factoring through `pathPrefix n` is integrable under every
finite measure on `BehaviorPath A S`. -/
theorem integrable_of_factors_prefix [Finite S] [Finite A]
    {E : Type*} [NormedAddCommGroup E] (μ : Measure (BehaviorPath A S))
    [IsFiniteMeasure μ] (n : ℕ) {f : BehaviorPath A S → E}
    (hf : ∃ F : (Fin (n + 1) → BehaviorStep A S) → E, ∀ ω, f ω = F (pathPrefix n ω)) :
    Integrable f μ := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A
  have hsm := (stronglyMeasurable_piLE_of_factors_prefix n hf).mono (Filtration.piLE.le n)
  obtain ⟨F, hF⟩ := hf
  by_cases hne : Nonempty (Fin (n + 1) → BehaviorStep A S)
  · exact ⟨hsm.aestronglyMeasurable, .of_bounded (C := Finset.univ.sup' Finset.univ_nonempty
      fun w ↦ ‖F w‖) (Eventually.of_forall fun ω ↦ by
        rw [hF ω]; exact Finset.le_sup' (fun w ↦ ‖F w‖) (Finset.mem_univ (pathPrefix n ω)))⟩
  · exact ⟨hsm.aestronglyMeasurable, .of_bounded (C := 0)
      (Eventually.of_forall fun ω ↦ (hne ⟨pathPrefix n ω⟩).elim)⟩

theorem sampleState_zero_factors_prefix (B : ℕ → ℕ) (k : ℕ) :
    ∃ F : (Fin (batchOffset B k + 1) → BehaviorStep A S) → S,
      ∀ ω, sampleState B k 0 ω = F (pathPrefix (batchOffset B k) ω) :=
  ⟨fun w ↦ (w (Fin.last (batchOffset B k))).state,
    fun ω ↦ by simp [sampleState_apply, pathPrefix_apply]⟩
end PrefixMeasurability
end FiltrationAndSamples
end TrajectorySpace

end Papers.arxiv_2609_39837

end
end
