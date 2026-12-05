module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.SpecialFunctions.Exp

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Q-Learning for 3D Coverage Control in VCSEL Optical Wireless Systems

Formalization in Lean with standard axioms of the reinforcement learning and Q-learning
formulation from Section IV of Safi, Ahmad, Tavakkolnia, and Haas, *Q-Learning for 3D Coverage in
VCSEL-based Optical Wireless Systems* (`arXiv:2602.03526`):

1. **MDP formulation and discounted return**: coverage-hole reward `coverageReward`, multi-step
   state distribution `stateDist` induced by a deterministic policy, infinite-horizon discounted
   return `discountedReturn` with its summability and exact value-function identity
   `discountedReturn_eq_sum_policyValue`, and the exogenous-transition contextual-bandit reduction
   theorem (`isGreedyPolicy_iff_myopic`, `policyValue_eq_optValue_iff_myopic`,
   `discountedReturn_isMax_iff_myopic`).
2. **Q-learning Bellman operator and convergence**: optimal action-value function `optQValue`,
   greedy action extraction `greedyFromQ`, the Q-Bellman contraction `qBellmanOp`, one-step tabular
   updates `qUpdate` and `qUpdateTerminal`, synchronous damped Q-iteration (`dampedQStep`),
   asynchronous deterministic full-sweep contraction and geometric convergence (`applyDetSweep`),
   and Robbins–Monro stochastic Q-iteration convergence (`tendsto_optQValue_of_contraction`).
3. **$\epsilon$-greedy exploration and episodic Q-learning**: exponential exploration schedule
   `epsSchedule`, randomized $\epsilon$-greedy policy `epsGreedyPMF` with full action support for
   $\epsilon > 0$, deterministic selection rule `epsGreedySelect`, deterministic episodic
   environment `DetEpisodeEnv`, and episodic Q-learning training loop `alg1Step`, `alg1Run`,
   `alg1Trace`, `alg1Episode`, `alg1Train`, `alg1TrainSteps`, `alg1Policy`.

## Main declarations

- `Papers.arxiv_2602_03526.coverageReward`, `Papers.arxiv_2602_03526.stateDist`,
  `Papers.arxiv_2602_03526.discountedReturn`,
  `Papers.arxiv_2602_03526.discountedReturn_eq_sum_policyValue`: MDP coverage reward and
  discounted cumulative return representation via `ProbabilityTheory.policyValue`.
- `Papers.arxiv_2602_03526.isGreedyPolicy_iff_myopic`,
  `Papers.arxiv_2602_03526.policyValue_eq_optValue_iff_myopic`,
  `Papers.arxiv_2602_03526.discountedReturn_isMax_iff_myopic`: contextual-bandit reduction
  when transition kernels are independent of actions.
- `Papers.arxiv_2602_03526.optQValue`, `Papers.arxiv_2602_03526.greedyFromQ`,
  `Papers.arxiv_2602_03526.qBellmanOp`, `Papers.arxiv_2602_03526.qUpdate`,
  `Papers.arxiv_2602_03526.qUpdateTerminal`: optimal action-value function, Q-Bellman
  contraction, and tabular Bellman update operators.
- `Papers.arxiv_2602_03526.dampedQStep`,
  `Papers.arxiv_2602_03526.tendsto_iterate_dampedQStep_optQValue`,
  `Papers.arxiv_2602_03526.applyDetSweep`,
  `Papers.arxiv_2602_03526.tendsto_iterate_applyDetSweep_optQValue`,
  `Papers.arxiv_2602_03526.tendsto_optQValue_of_contraction`: synchronous, asynchronous
  deterministic sweep, and Robbins–Monro Q-iteration convergence to `optQValue`.
- `Papers.arxiv_2602_03526.epsSchedule`, `Papers.arxiv_2602_03526.epsGreedyPMF`,
  `Papers.arxiv_2602_03526.epsGreedySelect`, `Papers.arxiv_2602_03526.DetEpisodeEnv`,
  `Papers.arxiv_2602_03526.alg1Step`, `Papers.arxiv_2602_03526.alg1Episode`,
  `Papers.arxiv_2602_03526.alg1Train`, `Papers.arxiv_2602_03526.alg1TrainSteps`,
  `Papers.arxiv_2602_03526.alg1Policy`: exponential $\epsilon$-greedy exploration and
  multi-episode Q-learning training loop.

## Source correspondence

Corresponds to `Div_Angle_VCSEL_Final.tex`, Section IV
(, lines 249–370):
- Section IV.A (Eqs. (11)–(14), lines 255–303): `coverageReward`, `stateDist`,
  `discountedReturn`, `discountedReturn_eq_sum_policyValue`, `discountedReturn_le_optReturn`,
  `bellmanActionVal_sub_eq_reward_sub`, `optBellmanOp_eq_sup_add_continuation`,
  `isGreedyPolicy_iff_myopic`, `policyValue_eq_optValue_iff_myopic`,
  `discountedReturn_isMax_iff_myopic`.
- Section IV.B (Eqs. (15)–(17), , lines 305–322): `optQValue`,
  `optQValue_bellman_eq`, `greedyFromQ`, `isGreedyPolicy_greedyFromQ_optQValue`, `qBellmanOp`,
  `contractingWith_qBellmanOp`, `optQValue_unique`, `qUpdate`, `qUpdateTerminal`,
  `dampedQStep`, `tendsto_iterate_dampedQStep_optQValue`, `applyDetSweep`,
  `norm_applyDetSweep_sub_optQValue_le`, `tendsto_iterate_applyDetSweep_optQValue`,
  `tendsto_optQValue_of_contraction`, `epsSchedule`, `epsGreedyPMF`, `epsGreedySelect`.
- Section IV.C (Eq. (18), , lines 323–369): `DetEpisodeEnv`,
  `alg1Step`, `alg1Run`, `alg1Trace`, `alg1Episode`, `alg1Train`, `alg1TrainSteps`,
  `alg1Policy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2602_03526

/-! ### 1. MDP Formulation, Discounted Return, and Contextual Bandit Reduction -/

section CoverageReward

/-- Instantaneous coverage reward $R(s, a) = 100 - \mathrm{Hole}(s, a)$ defined from the
percentage of uncovered grid points $\mathrm{Hole}(s, a)$. -/
def coverageReward {S A : Type*} (hole : S → A → ℝ) (s : S) (a : A) : ℝ :=
  100 - hole s a

/-- Definitional unfolding of `coverageReward`. -/
lemma coverageReward_def {S A : Type*} (hole : S → A → ℝ) (s : S) (a : A) :
    coverageReward hole s a = 100 - hole s a := rfl

/-- Evaluation formula for `coverageReward`. -/
@[simp, grind =] lemma coverageReward_apply {S A : Type*} (hole : S → A → ℝ) (s : S) (a : A) :
    coverageReward hole s a = 100 - hole s a := rfl

/-- When `hole s a = 100 * (1 - cov s a)`, `coverageReward hole s a` equals `100 * cov s a`. -/
lemma coverageReward_eq_hundred_mul {S A : Type*} (hole cov : S → A → ℝ) (s : S) (a : A)
    (hhole : hole s a = 100 * (1 - cov s a)) :
    coverageReward hole s a = 100 * cov s a := by
  rw [coverageReward_def, hhole]
  ring

/-- Maximizing `coverageReward hole` is equivalent to minimizing the hole percentage `hole`. -/
lemma coverageReward_le_iff {S A : Type*} (hole : S → A → ℝ) (s : S) (a a' : A) :
    coverageReward hole s a ≤ coverageReward hole s a' ↔ hole s a' ≤ hole s a := by
  simp only [coverageReward_def]
  constructor <;> intro h <;> linarith

end CoverageReward

section DiscountedReturn

variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (R : S → A → ℝ)

/-- Multi-step state distribution induced by deterministic policy `d : S → A` starting from
initial weights `μ : S → ℝ`. -/
def stateDist (d : S → A) (μ : S → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | t + 1 => fun s' ↦ ∑ s : S, stateDist d μ t s * (P s (d s) s').toReal

/-- At time `0`, `stateDist` equals the initial distribution `μ`. -/
@[simp, grind =]
lemma stateDist_zero (d : S → A) (μ : S → ℝ) :
    stateDist P d μ 0 = μ :=
  rfl

/-- One-step Chapman–Kolmogorov propagation for `stateDist`. -/
@[simp, grind =]
lemma stateDist_succ (d : S → A) (μ : S → ℝ) (t : ℕ) (s' : S) :
    stateDist P d μ (t + 1) s' = ∑ s : S, stateDist P d μ t s * (P s (d s) s').toReal :=
  rfl

/-- If the initial distribution `μ` is pointwise nonnegative, then `stateDist` remains
nonnegative at every time step. -/
lemma stateDist_nonneg (d : S → A) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (t : ℕ) (s : S) :
    0 ≤ stateDist P d μ t s := by
  induction t generalizing s with
  | zero => exact hμ s
  | succ t ih =>
      rw [stateDist_succ]
      exact Finset.sum_nonneg fun s₀ _ ↦ mul_nonneg (ih s₀) ENNReal.toReal_nonneg

/-- Total mass of `stateDist` is preserved at every time step. -/
lemma sum_stateDist_eq (d : S → A) (μ : S → ℝ) (t : ℕ) :
    ∑ s : S, stateDist P d μ t s = ∑ s : S, μ s := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp_rw [stateDist_succ]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans ih
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- The $\ell_1$ norm of `stateDist` at any step is bounded by the initial $\ell_1$ norm. -/
lemma sum_abs_stateDist_le (d : S → A) (μ : S → ℝ) (t : ℕ) :
    ∑ s : S, |stateDist P d μ t s| ≤ ∑ s : S, |μ s| := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      calc
        ∑ s' : S, |stateDist P d μ (t + 1) s'|
          ≤ ∑ s' : S, ∑ s : S, |stateDist P d μ t s| * (P s (d s) s').toReal := by
              refine Finset.sum_le_sum fun s' _ ↦ ?_
              rw [stateDist_succ]
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ = ∑ s : S, |stateDist P d μ t s| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
        _ ≤ ∑ s : S, |μ s| := ih

private lemma abs_sum_mul_le_sum_abs_mul (f g : S → ℝ) :
    |∑ s : S, f s * g s| ≤ (∑ s : S, |f s|) * (∑ s : S, |g s|) := by
  calc
    |∑ s : S, f s * g s|
      ≤ ∑ s : S, |f s| * |g s| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun s _ ↦ abs_mul _ _
    _ ≤ ∑ s : S, |f s| * (∑ s' : S, |g s'|) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum (fun s' _ ↦ abs_nonneg (g s')) (Finset.mem_univ s)
    _ = (∑ s : S, |f s|) * (∑ s' : S, |g s'|) := (Finset.sum_mul _ _ _).symm

/-- Expected infinite-horizon discounted cumulative reward of deterministic policy `d` from
initial weights `μ`. -/
def discountedReturn (γ : ℝ) (d : S → A) (μ : S → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s)

/-- Definitional unfolding of `discountedReturn`. -/
lemma discountedReturn_def (γ : ℝ) (d : S → A) (μ : S → ℝ) :
    discountedReturn P R γ d μ =
      ∑' t : ℕ, γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s) :=
  rfl

/-- For discount factor `0 ≤ γ < 1`, the infinite discounted return series is summable. -/
theorem summable_discountedReturn {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A)
    (μ : S → ℝ) :
    Summable (fun t : ℕ ↦ γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s)) := by
  let C : ℝ := (∑ s : S, |μ s|) * (∑ s : S, |R s (d s)|)
  have hgeom : Summable (fun t : ℕ ↦ C * γ ^ t) :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left C
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  have h1 : |∑ s : S, stateDist P d μ t s * R s (d s)| ≤ C :=
    (abs_sum_mul_le_sum_abs_mul (stateDist P d μ t) (fun s ↦ R s (d s))).trans
      (mul_le_mul_of_nonneg_right (sum_abs_stateDist_le P d μ t)
        (Finset.sum_nonneg fun s _ ↦ abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ₀ t)).trans_eq (mul_comm _ _)

/-- Exact representation of `discountedReturn` via the policy value function `policyValue`. -/
theorem discountedReturn_eq_sum_policyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (d : S → A) (μ : S → ℝ) :
    discountedReturn P R γ d μ =
      ∑ s : S, μ s * ProbabilityTheory.policyValue P R hγ₀ hγ₁ d s := by
  let v : S → ℝ := ProbabilityTheory.policyValue P R hγ₀ hγ₁ d
  let Φ : ℕ → ℝ := fun t ↦ γ ^ t * ∑ s : S, stateDist P d μ t s * v s
  have htele : ∀ t : ℕ,
      γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s) = Φ t - Φ (t + 1) := by
    intro t
    have hbell : ∀ s : S, R s (d s) = v s - γ * ∑ s' : S, (P s (d s) s').toReal * v s' := by
      intro s
      have h := congr_fun (ProbabilityTheory.policyBellmanOp_policyValue P R hγ₀ hγ₁ d) s
      rw [ProbabilityTheory.policyBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def] at h
      linarith
    have hsum_R : ∑ s : S, stateDist P d μ t s * R s (d s) =
        (∑ s : S, stateDist P d μ t s * v s) -
          γ * ∑ s' : S, stateDist P d μ (t + 1) s' * v s' := by
      calc
        ∑ s : S, stateDist P d μ t s * R s (d s)
          = ∑ s : S, (stateDist P d μ t s * v s -
              γ * ∑ s' : S, stateDist P d μ t s * (P s (d s) s').toReal * v s') := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hbell s, mul_sub, mul_left_comm (stateDist P d μ t s) γ _, Finset.mul_sum]
              congr 1
              congr 1
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
        _ = (∑ s : S, stateDist P d μ t s * v s) -
              γ * ∑ s : S, ∑ s' : S, stateDist P d μ t s * (P s (d s) s').toReal * v s' := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ s : S, stateDist P d μ t s * v s) -
              γ * ∑ s' : S, stateDist P d μ (t + 1) s' * v s' := by
              congr 2
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [stateDist_succ, Finset.sum_mul]
    calc
      γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s)
        = γ ^ t * (∑ s : S, stateDist P d μ t s * v s) -
            (γ ^ t * γ) * ∑ s' : S, stateDist P d μ (t + 1) s' * v s' := by
            rw [hsum_R, mul_sub]; ring
      _ = Φ t - Φ (t + 1) := by rw [← pow_succ]
  have hpart : ∀ N : ℕ,
      ∑ t ∈ Finset.range N, γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s) =
        Φ 0 - Φ N := by
    intro N
    simp_rw [htele]
    exact Finset.sum_range_sub' Φ N
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    let C : ℝ := (∑ s : S, |μ s|) * (∑ s : S, |v s|)
    have hbound : ∀ t : ℕ, |Φ t| ≤ C * γ ^ t := fun t ↦ by
      rw [show Φ t = γ ^ t * ∑ s : S, stateDist P d μ t s * v s from rfl, abs_mul,
        abs_of_nonneg (pow_nonneg hγ₀ t)]
      have h1 : |∑ s : S, stateDist P d μ t s * v s| ≤ C :=
        (abs_sum_mul_le_sum_abs_mul (stateDist P d μ t) v).trans
          (mul_le_mul_of_nonneg_right (sum_abs_stateDist_le P d μ t)
            (Finset.sum_nonneg fun s _ ↦ abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ₀ t)).trans_eq (mul_comm _ _)
    have hpow0 : Tendsto (fun t : ℕ ↦ C * γ ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
    · exact Eventually.of_forall fun t ↦ norm_nonneg _
    · exact Eventually.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using hbound t
  have hsum_tendsto :
      Tendsto (fun N ↦ ∑ t ∈ Finset.range N, γ ^ t * ∑ s : S, stateDist P d μ t s * R s (d s))
        atTop (𝓝 (Φ 0)) := by
    simp_rw [hpart]
    simpa only [sub_zero] using tendsto_const_nhds.sub hΦ_tendsto
  have hhasSum := (summable_discountedReturn P R hγ₀ hγ₁ d μ).hasSum_iff_tendsto_nat.mpr
    hsum_tendsto
  rw [discountedReturn_def]
  simpa only [Φ, pow_zero, one_mul, stateDist_zero] using hhasSum.tsum_eq

/-- Under nonnegative initial weights `μ`, every deterministic policy's discounted return is
bounded above by the optimal return `∑ s, μ s * optValue ... s`. -/
theorem discountedReturn_le_optReturn [Fintype A] [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (d : S → A) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    discountedReturn P R γ d μ ≤
      ∑ s : S, μ s * ProbabilityTheory.optValue P R hγ₀ hγ₁ s := by
  rw [discountedReturn_eq_sum_policyValue P R hγ₀ hγ₁ d μ]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (ProbabilityTheory.policyValue_le_optValue P R hγ₀ hγ₁ d s) (hμ s)

/-- Any deterministic policy greedy with respect to `optValue` attains the optimal discounted
return. -/
theorem discountedReturn_eq_optReturn_of_isGreedyPolicy [Fintype A] [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : S → A}
    (hd : ProbabilityTheory.IsGreedyPolicy P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁) d)
    (μ : S → ℝ) :
    discountedReturn P R γ d μ =
      ∑ s : S, μ s * ProbabilityTheory.optValue P R hγ₀ hγ₁ s := by
  rw [discountedReturn_eq_sum_policyValue P R hγ₀ hγ₁ d μ,
    ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P R hγ₀ hγ₁ hd]

end DiscountedReturn

section ContextualBanditReduction

variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (P₀ : S → PMF S) (R : S → A → ℝ)

/-- When transitions `P s a = P₀ s` are exogenous, differences of `bellmanActionVal` cancel
the continuation term and reduce to differences of immediate rewards. -/
theorem bellmanActionVal_sub_eq_reward_sub (hP : ∀ s a, P s a = P₀ s) (γ : ℝ) (v : S → ℝ)
    (s : S) (a a' : A) :
    ProbabilityTheory.bellmanActionVal P R γ v s a -
        ProbabilityTheory.bellmanActionVal P R γ v s a' =
      R s a - R s a' := by
  simp only [ProbabilityTheory.bellmanActionVal_def, hP s a, hP s a']
  ring

/-- When transitions `P s a = P₀ s` are exogenous, the optimal Bellman operator decomposes into
the instantaneous maximum reward plus the exogenous continuation term. -/
theorem optBellmanOp_eq_sup_add_continuation [Fintype A] [Nonempty A]
    (hP : ∀ s a, P s a = P₀ s) (γ : ℝ) (v : S → ℝ) (s : S) :
    ProbabilityTheory.optBellmanOp P R γ v s =
      Finset.univ.sup' Finset.univ_nonempty (R s) +
        γ * ∑ s' : S, (P₀ s s').toReal * v s' := by
  rw [ProbabilityTheory.optBellmanOp_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [ProbabilityTheory.bellmanActionVal_def, hP s a]
    exact add_le_add_left (Finset.le_sup' (R s) (Finset.mem_univ a)) _
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (R s)
    rw [ha]
    have hval := Finset.le_sup' (fun b ↦ ProbabilityTheory.bellmanActionVal P R γ v s b)
      (Finset.mem_univ a)
    rw [ProbabilityTheory.bellmanActionVal_def, hP s a] at hval
    exact hval

/-- Contextual-bandit greediness equivalence: under exogenous transitions `P s a = P₀ s`, a
policy `d` is greedy with respect to any `v` and `γ` if and only if it maximizes immediate
reward `R s ·` at every state `s`. -/
theorem isGreedyPolicy_iff_myopic [Fintype A] [Nonempty A] (hP : ∀ s a, P s a = P₀ s)
    (γ : ℝ) (v : S → ℝ) (d : S → A) :
    ProbabilityTheory.IsGreedyPolicy P R γ v d ↔ ∀ s a, R s a ≤ R s (d s) := by
  rw [ProbabilityTheory.isGreedyPolicy_iff_forall]
  refine forall₂_congr fun s a ↦ ?_
  simp only [ProbabilityTheory.bellmanActionVal_def, hP s a, hP s (d s), add_le_add_iff_right]

/-- Contextual-bandit value optimality equivalence: under exogenous transitions, `policyValue`
equals `optValue` if and only if `d` maximizes immediate reward `R s ·` at every state `s`. -/
theorem policyValue_eq_optValue_iff_myopic [Fintype A] [Nonempty A] (hP : ∀ s a, P s a = P₀ s)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (d : S → A) :
    ProbabilityTheory.policyValue P R hγ₀ hγ₁ d = ProbabilityTheory.optValue P R hγ₀ hγ₁ ↔
      ∀ s a, R s a ≤ R s (d s) := by
  constructor
  · intro hd
    have hgreedy : ProbabilityTheory.IsGreedyPolicy P R γ
        (ProbabilityTheory.optValue P R hγ₀ hγ₁) d := by
      rw [ProbabilityTheory.isGreedyPolicy_iff, ← hd,
        ProbabilityTheory.policyBellmanOp_policyValue, hd,
        ProbabilityTheory.optBellmanOp_optValue]
    exact (isGreedyPolicy_iff_myopic P P₀ R hP γ _ d).mp hgreedy
  · intro hmyo
    have hgreedy := (isGreedyPolicy_iff_myopic P P₀ R hP γ
      (ProbabilityTheory.optValue P R hγ₀ hγ₁) d).mpr hmyo
    exact ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P R hγ₀ hγ₁ hgreedy

/-- Contextual-bandit return optimality equivalence: under exogenous transitions and strictly
positive initial weights `μ`, a deterministic policy `d` maximizes `discountedReturn` over all
deterministic policies if and only if `d` maximizes immediate reward `R s ·` at every state. -/
theorem discountedReturn_isMax_iff_myopic [Finite A] [Nonempty A] (hP : ∀ s a, P s a = P₀ s)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 < μ s) (d : S → A) :
    (∀ d' : S → A, discountedReturn P R γ d' μ ≤ discountedReturn P R γ d μ) ↔
      ∀ s a, R s a ≤ R s (d s) := by
  let _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hmax
    obtain ⟨dStar, hdStar⟩ := ProbabilityTheory.exists_policyValue_eq_optValue P R hγ₀ hγ₁
    have hle := hmax dStar
    rw [discountedReturn_eq_sum_policyValue P R hγ₀ hγ₁ dStar μ, hdStar,
      discountedReturn_eq_sum_policyValue P R hγ₀ hγ₁ d μ] at hle
    have hdiff : ∑ s : S, μ s * (ProbabilityTheory.optValue P R hγ₀ hγ₁ s -
        ProbabilityTheory.policyValue P R hγ₀ hγ₁ d s) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ s ∈ (Finset.univ : Finset S),
        0 ≤ μ s * (ProbabilityTheory.optValue P R hγ₀ hγ₁ s -
          ProbabilityTheory.policyValue P R hγ₀ hγ₁ d s) := fun s _ ↦
      mul_nonneg (hμ s).le
        (sub_nonneg.mpr (ProbabilityTheory.policyValue_le_optValue P R hγ₀ hγ₁ d s))
    have hzero : ∑ s : S, μ s * (ProbabilityTheory.optValue P R hγ₀ hγ₁ s -
        ProbabilityTheory.policyValue P R hγ₀ hγ₁ d s) = 0 :=
      le_antisymm hdiff (Finset.sum_nonneg hnn)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hval : ProbabilityTheory.policyValue P R hγ₀ hγ₁ d =
        ProbabilityTheory.optValue P R hγ₀ hγ₁ := by
      ext s
      have hs := mul_eq_zero.mp (hall s (Finset.mem_univ s))
      exact (sub_eq_zero.mp (hs.resolve_left (hμ s).ne')).symm
    exact (policyValue_eq_optValue_iff_myopic P P₀ R hP hγ₀ hγ₁ d).mp hval
  · intro hmyo d'
    have hval := (policyValue_eq_optValue_iff_myopic P P₀ R hP hγ₀ hγ₁ d).mpr hmyo
    calc
      discountedReturn P R γ d' μ
        ≤ ∑ s : S, μ s * ProbabilityTheory.optValue P R hγ₀ hγ₁ s :=
          discountedReturn_le_optReturn P R hγ₀ hγ₁ d' (fun s ↦ (hμ s).le)
      _ = ∑ s : S, μ s * ProbabilityTheory.policyValue P R hγ₀ hγ₁ d s := by
          rw [hval]
      _ = discountedReturn P R γ d μ :=
          (discountedReturn_eq_sum_policyValue P R hγ₀ hγ₁ d μ).symm

end ContextualBanditReduction

/-! ### 2. Q-Learning Bellman Operator, Updates, and Convergence -/

section GreedyFromQ

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Greedy action extractor $\pi_Q(s) \in \arg\max_{a \in A} Q(s, a)$ from an action-value table
`Q : S × A → ℝ`. -/
def greedyFromQ (Q : S × A → ℝ) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose

/-- Definitional unfolding of `greedyFromQ`. -/
lemma greedyFromQ_def (Q : S × A → ℝ) (s : S) :
    greedyFromQ Q s =
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose :=
  rfl

/-- Evaluating `Q` at `(s, greedyFromQ Q s)` attains the action supremum at `s`. -/
lemma apply_greedyFromQ (Q : S × A → ℝ) (s : S) :
    Q (s, greedyFromQ Q s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ Q (s, a))).choose_spec.2.symm

/-- `greedyFromQ Q s` dominates every action `a` under `Q (s, ·)`. -/
lemma le_greedyFromQ (Q : S × A → ℝ) (s : S) (a : A) :
    Q (s, a) ≤ Q (s, greedyFromQ Q s) := by
  rw [apply_greedyFromQ Q s]
  exact Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a)

end GreedyFromQ

section QBellman

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (R : S → A → ℝ)

private lemma abs_sup'_sub_sup'_le {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f g : ι → ℝ) {C : ℝ} (hC : ∀ i ∈ t, |f i - g i| ≤ C) :
    |t.sup' ht f - t.sup' ht g| ≤ C := by
  have h1 : t.sup' ht f ≤ t.sup' ht g + C := by
    refine Finset.sup'_le ht _ fun i hi ↦ ?_
    have hfg : f i - g i ≤ C := (abs_le.mp (hC i hi)).2
    have hgi : g i ≤ t.sup' ht g := Finset.le_sup' g hi
    linarith
  have h2 : t.sup' ht g ≤ t.sup' ht f + C := by
    refine Finset.sup'_le ht _ fun i hi ↦ ?_
    have hgf : g i - f i ≤ C := by linarith [(abs_le.mp (hC i hi)).1]
    have hfi : f i ≤ t.sup' ht f := Finset.le_sup' f hi
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Optimal state-action value function $Q^*(s, a)$ defined from `bellmanActionVal` and
`optValue`. -/
def optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) : ℝ :=
  ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁) sa.1 sa.2

/-- Definitional unfolding of `optQValue`. -/
lemma optQValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (sa : S × A) :
    optQValue P R hγ₀ hγ₁ sa =
      ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁)
        sa.1 sa.2 :=
  rfl

/-- Evaluation formula for `optQValue` at `(s, a)`. -/
@[simp, grind =]
lemma optQValue_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optQValue P R hγ₀ hγ₁ (s, a) =
      ProbabilityTheory.bellmanActionVal P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁) s a :=
  rfl

/-- Maximum over actions of `optQValue` at `s` recovers `optValue s`. -/
lemma sup'_optQValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optQValue P R hγ₀ hγ₁ (s, a)) =
      ProbabilityTheory.optValue P R hγ₀ hγ₁ s := by
  have h := congr_fun (ProbabilityTheory.optBellmanOp_optValue P R hγ₀ hγ₁) s
  rw [ProbabilityTheory.optBellmanOp_apply] at h
  exact h

/-- Bellman optimality equation for `optQValue`:
$Q^*(s, a) = R(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max_{a'} Q^*(s', a')$. -/
theorem optQValue_bellman_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    optQValue P R hγ₀ hγ₁ (s, a) =
      R s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ optQValue P R hγ₀ hγ₁ (s', a')) := by
  rw [optQValue_apply, ProbabilityTheory.bellmanActionVal_def]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [sup'_optQValue_eq_optValue]

/-- The greedy policy extracted from `optQValue` is greedy with respect to `optValue`. -/
theorem isGreedyPolicy_greedyFromQ_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.IsGreedyPolicy P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁)
      (greedyFromQ (optQValue P R hγ₀ hγ₁)) := by
  rw [ProbabilityTheory.isGreedyPolicy_iff_forall]
  intro s a
  exact le_greedyFromQ (optQValue P R hγ₀ hγ₁) s a

/-- The greedy policy extracted from `optQValue` attains the optimal value function `optValue`. -/
theorem policyValue_greedyFromQ_optQValue_eq_optValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.policyValue P R hγ₀ hγ₁ (greedyFromQ (optQValue P R hγ₀ hγ₁)) =
      ProbabilityTheory.optValue P R hγ₀ hγ₁ :=
  ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P R hγ₀ hγ₁
    (isGreedyPolicy_greedyFromQ_optQValue P R hγ₀ hγ₁)

/-- Q-learning Bellman optimality operator on `S × A → ℝ`:
$(T_Q Q)(s, a) = R(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max_{a'} Q(s', a')$. -/
def qBellmanOp (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))

/-- Definitional unfolding of `qBellmanOp`. -/
lemma qBellmanOp_def (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    qBellmanOp P R γ Q sa =
      R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) :=
  rfl

/-- Evaluation formula for `qBellmanOp` at `(s, a)`. -/
@[simp, grind =]
lemma qBellmanOp_apply (γ : ℝ) (Q : S × A → ℝ) (s : S) (a : A) :
    qBellmanOp P R γ Q (s, a) =
      R s a + γ * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) :=
  rfl

/-- Supremum-norm Lipschitz bound `‖qBellmanOp P R γ Q₁ - qBellmanOp P R γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖`. -/
theorem norm_qBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖qBellmanOp P R γ Q₁ - qBellmanOp P R γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (Q₁ - Q₂)))).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, qBellmanOp_def, qBellmanOp_def]
  have hdiff :
      R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
        (R sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a'))) =
        γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a'))) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, (P sa.1 sa.2 s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a')))|
      ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal *
          |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a'))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * ‖Q₁ - Q₂‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ fun a' _ ↦ ?_
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q₁ - Q₂) (s', a')
    _ = ‖Q₁ - Q₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- For `0 ≤ γ < 1`, `qBellmanOp P R γ` is a `γ`-contraction on `S × A → ℝ`. -/
theorem contractingWith_qBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qBellmanOp P R γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  change dist (qBellmanOp P R γ Q₁) (qBellmanOp P R γ Q₂) ≤ γ * dist Q₁ Q₂
  simpa only [dist_eq_norm] using norm_qBellmanOp_sub_le P R hγ₀ Q₁ Q₂

/-- `optQValue` is a fixed point of `qBellmanOp`. -/
@[simp, grind =]
theorem qBellmanOp_optQValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    qBellmanOp P R γ (optQValue P R hγ₀ hγ₁) = optQValue P R hγ₀ hγ₁ := by
  ext ⟨s, a⟩
  rw [qBellmanOp_apply]
  exact (optQValue_bellman_eq P R hγ₀ hγ₁ s a).symm

/-- Uniqueness of `optQValue`: any fixed point of `qBellmanOp` equals `optQValue`. -/
theorem optQValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : qBellmanOp P R γ Q = Q) : Q = optQValue P R hγ₀ hγ₁ := by
  have h1 := (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint_unique hQ
  have h2 := (contractingWith_qBellmanOp P R hγ₀ hγ₁).fixedPoint_unique
    (qBellmanOp_optQValue P R hγ₀ hγ₁)
  exact h1.trans h2.symm

end QBellman

section QTerminalUpdate

variable {S A : Type*}

/-- Terminal tabular Q-learning update rule (no bootstrapping):
$Q(s, a) \leftarrow Q(s, a) + \alpha [r - Q(s, a)]$. -/
def qUpdateTerminal [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward : ℝ)
    (s : S) (a : A) : S × A → ℝ :=
  fun sa ↦ if sa = (s, a) then Q (s, a) + α * (reward - Q (s, a)) else Q sa

/-- Definitional unfolding of `qUpdateTerminal`. -/
lemma qUpdateTerminal_def [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward : ℝ)
    (s : S) (a : A) (sa : S × A) :
    qUpdateTerminal Q α reward s a sa =
      if sa = (s, a) then Q (s, a) + α * (reward - Q (s, a)) else Q sa :=
  rfl

/-- Evaluation of `qUpdateTerminal` at the updated pair `(s, a)`. -/
@[simp, grind =]
lemma qUpdateTerminal_self [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward : ℝ)
    (s : S) (a : A) :
    qUpdateTerminal Q α reward s a (s, a) = Q (s, a) + α * (reward - Q (s, a)) := by
  simp [qUpdateTerminal]

/-- Evaluation of `qUpdateTerminal` away from `(s, a)` leaves `Q` unchanged. -/
@[simp]
lemma qUpdateTerminal_ne [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward : ℝ)
    (s : S) (a : A) {sa : S × A} (hsa : sa ≠ (s, a)) :
    qUpdateTerminal Q α reward s a sa = Q sa := by
  simp [qUpdateTerminal, hsa]

end QTerminalUpdate

section QUpdatesAndDamped

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Non-terminal tabular Q-learning update rule:
$Q(s, a) \leftarrow Q(s, a) + \alpha [r + \gamma \max_{a'} Q(s', a') - Q(s, a)]$. -/
def qUpdate [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward γ : ℝ)
    (s : S) (a : A) (s' : S) : S × A → ℝ :=
  fun sa ↦ if sa = (s, a) then
    Q (s, a) +
      α * (reward + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) - Q (s, a))
  else Q sa

/-- Definitional unfolding of `qUpdate`. -/
lemma qUpdate_def [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward γ : ℝ)
    (s : S) (a : A) (s' : S) (sa : S × A) :
    qUpdate Q α reward γ s a s' sa = if sa = (s, a) then
      Q (s, a) +
        α * (reward + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) - Q (s, a))
    else Q sa :=
  rfl

/-- Evaluation of `qUpdate` at the updated pair `(s, a)`. -/
@[simp, grind =]
lemma qUpdate_self [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward γ : ℝ)
    (s : S) (a : A) (s' : S) :
    qUpdate Q α reward γ s a s' (s, a) =
      Q (s, a) +
        α * (reward + γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) -
          Q (s, a)) := by
  simp [qUpdate]

/-- Evaluation of `qUpdate` away from `(s, a)` leaves `Q` unchanged. -/
@[simp]
lemma qUpdate_ne [DecidableEq S] [DecidableEq A] (Q : S × A → ℝ) (α reward γ : ℝ)
    (s : S) (a : A) (s' : S) {sa : S × A} (hsa : sa ≠ (s, a)) :
    qUpdate Q α reward γ s a s' sa = Q sa := by
  simp [qUpdate, hsa]

section DampedQIteration

variable [Fintype S] (P : S → A → PMF S) (R : S → A → ℝ)

/-- Synchronous damped Q-iteration step `(1 - α) • Q + α • qBellmanOp P R γ Q`. -/
def dampedQStep (γ α : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  (1 - α) • Q + α • qBellmanOp P R γ Q

/-- Definitional unfolding of `dampedQStep`. -/
lemma dampedQStep_def (γ α : ℝ) (Q : S × A → ℝ) :
    dampedQStep P R γ α Q = (1 - α) • Q + α • qBellmanOp P R γ Q :=
  rfl

/-- Evaluation formula for `dampedQStep` at `(s, a)`. -/
@[simp, grind =]
lemma dampedQStep_apply (γ α : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    dampedQStep P R γ α Q sa = (1 - α) * Q sa + α * qBellmanOp P R γ Q sa :=
  rfl

/-- One-step supremum-norm contraction bound for `dampedQStep`:
`‖dampedQStep P R γ α Q - optQValue‖ ≤ (1 - α * (1 - γ)) * ‖Q - optQValue‖`. -/
theorem norm_dampedQStep_sub_optQValue_le {γ α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q : S × A → ℝ) :
    ‖dampedQStep P R γ α Q - optQValue P R hγ₀ hγ₁‖ ≤
      (1 - α * (1 - γ)) * ‖Q - optQValue P R hγ₀ hγ₁‖ := by
  let Qstar := optQValue P R hγ₀ hγ₁
  have hdiff : dampedQStep P R γ α Q - Qstar =
      (1 - α) • (Q - Qstar) + α • (qBellmanOp P R γ Q - qBellmanOp P R γ Qstar) := by
    ext sa
    have hfix := congr_fun (qBellmanOp_optQValue P R hγ₀ hγ₁) sa
    change (1 - α) * Q sa + α * qBellmanOp P R γ Q sa - Qstar sa =
      (1 - α) * (Q sa - Qstar sa) + α * (qBellmanOp P R γ Q sa - qBellmanOp P R γ Qstar sa)
    rw [hfix]
    ring
  calc
    ‖dampedQStep P R γ α Q - Qstar‖
      = ‖(1 - α) • (Q - Qstar) + α • (qBellmanOp P R γ Q - qBellmanOp P R γ Qstar)‖ := by
          rw [hdiff]
    _ ≤ ‖(1 - α) • (Q - Qstar)‖ + ‖α • (qBellmanOp P R γ Q - qBellmanOp P R γ Qstar)‖ :=
          norm_add_le _ _
    _ = |1 - α| * ‖Q - Qstar‖ + |α| * ‖qBellmanOp P R γ Q - qBellmanOp P R γ Qstar‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (1 - α) * ‖Q - Qstar‖ + α * (γ * ‖Q - Qstar‖) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hα₁), abs_of_nonneg hα₀]
          gcongr
          exact norm_qBellmanOp_sub_le P R hγ₀ Q Qstar
    _ = (1 - α * (1 - γ)) * ‖Q - Qstar‖ := by ring

/-- Iterated geometric error bound for `dampedQStep`. -/
theorem norm_iterate_dampedQStep_sub_optQValue_le {γ α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q₀ : S × A → ℝ) (n : ℕ) :
    ‖(dampedQStep P R γ α)^[n] Q₀ - optQValue P R hγ₀ hγ₁‖ ≤
      (1 - α * (1 - γ)) ^ n * ‖Q₀ - optQValue P R hγ₀ hγ₁‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖dampedQStep P R γ α ((dampedQStep P R γ α)^[n] Q₀) - optQValue P R hγ₀ hγ₁‖
          ≤ (1 - α * (1 - γ)) *
              ‖(dampedQStep P R γ α)^[n] Q₀ - optQValue P R hγ₀ hγ₁‖ :=
            norm_dampedQStep_sub_optQValue_le P R hα₀ hα₁ hγ₀ hγ₁ _
        _ ≤ (1 - α * (1 - γ)) * ((1 - α * (1 - γ)) ^ n * ‖Q₀ - optQValue P R hγ₀ hγ₁‖) :=
            mul_le_mul_of_nonneg_left ih hρ₀
        _ = (1 - α * (1 - γ)) ^ (n + 1) * ‖Q₀ - optQValue P R hγ₀ hγ₁‖ := by
            rw [pow_succ']; ring

/-- Synchronous damped Q-iteration converges geometrically to `optQValue` for `0 < α ≤ 1` and
`0 ≤ γ < 1`. -/
theorem tendsto_iterate_dampedQStep_optQValue {γ α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (Q₀ : S × A → ℝ) :
    Tendsto (fun n ↦ (dampedQStep P R γ α)^[n] Q₀) atTop (𝓝 (optQValue P R hγ₀ hγ₁)) := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  have hρ₁ : 1 - α * (1 - γ) < 1 := by nlinarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - α * (1 - γ)) ^ n * ‖Q₀ - optQValue P R hγ₀ hγ₁‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const
        ‖Q₀ - optQValue P R hγ₀ hγ₁‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · exact Eventually.of_forall fun n ↦ norm_nonneg _
  · exact Eventually.of_forall fun n ↦
      norm_iterate_dampedQStep_sub_optQValue_le P R hα₀.le hα₁ hγ₀ hγ₁ Q₀ n

end DampedQIteration

section DetSweepDef

variable [DecidableEq S] [DecidableEq A]

/-- Sequential fold of deterministic tabular Q-learning updates along a list `seq` of
state-action pairs. -/
def applyDetSweep (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ)
    (seq : List (S × A)) (Q : S × A → ℝ) : S × A → ℝ :=
  seq.foldl (fun acc sa ↦ qUpdate acc α (R sa.1 sa.2) γ sa.1 sa.2 (nextState sa.1)) Q

/-- Definitional unfolding of `applyDetSweep` on an empty list. -/
@[simp, grind =]
lemma applyDetSweep_nil (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ) (Q : S × A → ℝ) :
    applyDetSweep nextState R α γ [] Q = Q :=
  rfl

/-- Cons unfolding of `applyDetSweep`. -/
@[simp, grind =]
lemma applyDetSweep_cons (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ) (sa : S × A)
    (seq : List (S × A)) (Q : S × A → ℝ) :
    applyDetSweep nextState R α γ (sa :: seq) Q =
      applyDetSweep nextState R α γ seq
        (qUpdate Q α (R sa.1 sa.2) γ sa.1 sa.2 (nextState sa.1)) :=
  rfl

private lemma applyDetSweep_of_not_mem (nextState : S → S) (R : S → A → ℝ) (α γ : ℝ)
    (seq : List (S × A)) (Q : S × A → ℝ) {sa : S × A} (hmem : sa ∉ seq) :
    applyDetSweep nextState R α γ seq Q sa = Q sa := by
  induction seq generalizing Q with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.mem_cons, not_or] at hmem
      rw [applyDetSweep_cons, ih _ hmem.2, qUpdate_ne _ _ _ _ _ _ _ hmem.1]

end DetSweepDef

section AsyncDetQLearning

variable [Fintype S] [DecidableEq S] [DecidableEq A]

/-- Coordinate contraction at `(s, a)` for a deterministic tabular Q-learning update against
the deterministic optimal action-value function `optQValue (fun s _ ↦ PMF.pure (nextState s))`. -/
theorem abs_qUpdate_det_sub_optQValue_le (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Q : S × A → ℝ) (s : S) (a : A) :
    |qUpdate Q α (R s a) γ s a (nextState s) (s, a) -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁ (s, a)| ≤
      (1 - α * (1 - γ)) * ‖Q - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  let P : S → A → PMF S := fun s _ ↦ PMF.pure (nextState s)
  let Qstar := optQValue P R hγ₀ hγ₁
  have hsum_pure : ∀ f : S → ℝ,
      ∑ s' : S, (PMF.pure (nextState s) s').toReal * f s' = f (nextState s) := fun f ↦ by
    classical
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hQstar_eq : Qstar (s, a) =
      R s a + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ Qstar (nextState s, a')) := by
    have h := optQValue_bellman_eq P R hγ₀ hγ₁ s a
    simpa only [P, hsum_pure] using h
  have hdiff : qUpdate Q α (R s a) γ s a (nextState s) (s, a) - Qstar (s, a) =
      (1 - α) * (Q (s, a) - Qstar (s, a)) +
        α * γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s, a')) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (nextState s, a'))) := by
    rw [qUpdate_self]
    have hmul := congr_arg (α * ·) hQstar_eq
    linarith
  have hsup :
      |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s, a')) -
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (nextState s, a'))| ≤
        ‖Q - Qstar‖ := by
    refine abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _ fun a' _ ↦ ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (nextState s, a')
  have hcoord : |Q (s, a) - Qstar (s, a)| ≤ ‖Q - Qstar‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) (s, a)
  calc
    |qUpdate Q α (R s a) γ s a (nextState s) (s, a) - Qstar (s, a)|
      ≤ |(1 - α) * (Q (s, a) - Qstar (s, a))| +
          |α * γ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s, a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (nextState s, a')))| := by
          rw [hdiff]
          exact abs_add_le _ _
    _ = (1 - α) * |Q (s, a) - Qstar (s, a)| +
          (α * γ) * |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s, a')) -
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qstar (nextState s, a'))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα₁),
            abs_of_nonneg (mul_nonneg hα₀ hγ₀)]
    _ ≤ (1 - α) * ‖Q - Qstar‖ + (α * γ) * ‖Q - Qstar‖ := by
          gcongr
    _ = (1 - α * (1 - γ)) * ‖Q - Qstar‖ := by ring

/-- One-step supremum-norm non-expansiveness of a deterministic tabular Q-learning update
toward `optQValue`. -/
theorem norm_qUpdate_det_sub_optQValue_le (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Q : S × A → ℝ) (s : S) (a : A) :
    ‖qUpdate Q α (R s a) γ s a (nextState s) -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ ≤
      ‖Q - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  let Qstar := optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (Q - Qstar))).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hsa : sa = (s, a)
  · subst hsa
    have hρ₁ : 1 - α * (1 - γ) ≤ 1 := by nlinarith
    exact (abs_qUpdate_det_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ Q s a).trans
      (mul_le_of_le_one_left (norm_nonneg _) hρ₁)
  · rw [qUpdate_ne Q α (R s a) γ s a (nextState s) hsa]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (Q - Qstar) sa

/-- Any finite sequence of deterministic tabular Q-learning updates is non-expansive toward
`optQValue` in the supremum norm. -/
theorem norm_applyDetSweep_sub_optQValue_nonexpansive (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (seq : List (S × A)) (Q : S × A → ℝ) :
    ‖applyDetSweep nextState R α γ seq Q -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ ≤
      ‖Q - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  induction seq generalizing Q with
  | nil => exact le_rfl
  | cons b bs ih =>
      rw [applyDetSweep_cons]
      exact (ih _).trans (norm_qUpdate_det_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ Q b.1 b.2)

private lemma abs_applyDetSweep_sub_optQValue_le_of_mem (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (seq : List (S × A)) (Q : S × A → ℝ) {sa : S × A} (hsa : sa ∈ seq) :
    |applyDetSweep nextState R α γ seq Q sa -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁ sa| ≤
      (1 - α * (1 - γ)) * ‖Q - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  induction seq generalizing Q with
  | nil => cases hsa
  | cons b bs ih =>
      rw [applyDetSweep_cons]
      by_cases hbs : sa ∈ bs
      · refine (ih _ hbs).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_qUpdate_det_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ Q b.1 b.2) hρ₀
      · have heq : sa = b := (List.mem_cons.mp hsa).resolve_right hbs
        subst heq
        rw [applyDetSweep_of_not_mem nextState R α γ bs _ hbs]
        exact abs_qUpdate_det_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ Q sa.1 sa.2

/-- Full-sweep contraction for asynchronous deterministic Q-learning: if every state-action
pair `(s, a)` appears at least once in `seq`, then `applyDetSweep` contracts toward `optQValue`
by factor `1 - α * (1 - γ)` in the supremum norm. -/
theorem norm_applyDetSweep_sub_optQValue_le (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {seq : List (S × A)} (hcov : ∀ sa : S × A, sa ∈ seq) (Q : S × A → ℝ) :
    ‖applyDetSweep nextState R α γ seq Q -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ ≤
      (1 - α * (1 - γ)) * ‖Q - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ₀ (norm_nonneg _))).mpr fun sa ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_applyDetSweep_sub_optQValue_le_of_mem nextState R hα₀ hα₁ hγ₀ hγ₁ seq Q (hcov sa)

/-- Iterated geometric error bound for repeated full deterministic Q-learning sweeps. -/
theorem norm_iterate_applyDetSweep_sub_optQValue_le (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {seq : List (S × A)} (hcov : ∀ sa : S × A, sa ∈ seq) (Q₀ : S × A → ℝ) (n : ℕ) :
    ‖(applyDetSweep nextState R α γ seq)^[n] Q₀ -
        optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ ≤
      (1 - α * (1 - γ)) ^ n *
        ‖Q₀ - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖applyDetSweep nextState R α γ seq ((applyDetSweep nextState R α γ seq)^[n] Q₀) -
            optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖
          ≤ (1 - α * (1 - γ)) *
              ‖(applyDetSweep nextState R α γ seq)^[n] Q₀ -
                optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ :=
            norm_applyDetSweep_sub_optQValue_le nextState R hα₀ hα₁ hγ₀ hγ₁ hcov _
        _ ≤ (1 - α * (1 - γ)) * ((1 - α * (1 - γ)) ^ n *
              ‖Q₀ - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖) :=
            mul_le_mul_of_nonneg_left ih hρ₀
        _ = (1 - α * (1 - γ)) ^ (n + 1) *
              ‖Q₀ - optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁‖ := by
            rw [pow_succ']; ring

/-- Asynchronous deterministic full-sweep Q-learning converges geometrically to `optQValue` for
`0 < α ≤ 1` and `0 ≤ γ < 1`. -/
theorem tendsto_iterate_applyDetSweep_optQValue (nextState : S → S) (R : S → A → ℝ)
    {α γ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {seq : List (S × A)} (hcov : ∀ sa : S × A, sa ∈ seq) (Q₀ : S × A → ℝ) :
    Tendsto (fun n ↦ (applyDetSweep nextState R α γ seq)^[n] Q₀) atTop
      (𝓝 (optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁)) := by
  let Qstar := optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁
  have hρ₀ : 0 ≤ 1 - α * (1 - γ) := by nlinarith
  have hρ₁ : 1 - α * (1 - γ) < 1 := by nlinarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - α * (1 - γ)) ^ n * ‖Q₀ - Qstar‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const ‖Q₀ - Qstar‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦
      norm_iterate_applyDetSweep_sub_optQValue_le nextState R hα₀.le hα₁ hγ₀ hγ₁ hcov Q₀ n)

end AsyncDetQLearning

section StochasticQConvergence

variable [Fintype S] (P : S → A → PMF S) (R : S → A → ℝ)

/-- Robbins–Monro stochastic Q-iteration convergence: any sequence `Q : ℕ → S × A → ℝ`
satisfying the perturbed contraction inequality with non-summable step sizes
`0 ≤ α n ≤ 1 / (1 - γ)`, vanishing noise `β n → 0`, and summable nonnegative errors `η n`
converges to `optQValue`. -/
theorem tendsto_optQValue_of_contraction {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → S × A → ℝ} {α β η : ℕ → ℝ}
    (hα₀ : ∀ n, 0 ≤ α n) (hα₁ : ∀ n, α n ≤ 1 / (1 - γ)) (hα_ns : ¬ Summable α)
    (hβ : Tendsto β atTop (𝓝 0)) (hη₀ : ∀ n, 0 ≤ η n) (hη_sum : Summable η)
    (hrec : ∀ n, ‖Q (n + 1) - optQValue P R hγ₀ hγ₁‖ ≤
      (1 - α n * (1 - γ)) * ‖Q n - optQValue P R hγ₀ hγ₁‖ + α n * β n + η n) :
    Tendsto Q atTop (𝓝 (optQValue P R hγ₀ hγ₁)) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hα'_ns : ¬ Summable (fun n ↦ α n * (1 - γ)) := fun hs ↦
    hα_ns <| (hs.mul_right (1 - γ)⁻¹).congr fun n ↦ mul_inv_cancel_right₀ h1γ_pos.ne' (α n)
  have hα'_le : ∀ᶠ n in atTop, α n * (1 - γ) ≤ 1 := Eventually.of_forall fun n ↦ by
    have h := mul_le_mul_of_nonneg_right (hα₁ n) h1γ_pos.le
    rwa [one_div_mul_cancel h1γ_pos.ne'] at h
  have hβ' : Tendsto (fun n ↦ β n / (1 - γ)) atTop (𝓝 0) := by
    simpa only [zero_div] using hβ.div_const (1 - γ)
  have hrec' : ∀ᶠ n in atTop,
      ‖Q (n + 1) - optQValue P R hγ₀ hγ₁‖ ≤
        (1 - α n * (1 - γ)) * ‖Q n - optQValue P R hγ₀ hγ₁‖ +
          (α n * (1 - γ)) * (β n / (1 - γ)) + η n := Eventually.of_forall fun n ↦ by
    rw [show (α n * (1 - γ)) * (β n / (1 - γ)) = α n * β n by field_simp [h1γ_pos.ne']]
    exact hrec n
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ProbabilityTheory.tendsto_zero_of_contraction_perturbation
    (fun _ ↦ norm_nonneg _) (fun n ↦ mul_nonneg (hα₀ n) h1γ_pos.le) hη₀
    hα'_ns hα'_le hβ' hη_sum hrec'

end StochasticQConvergence

end QUpdatesAndDamped

/-! ### 3. Epsilon-Greedy Exploration and Algorithm 1 -/

section EpsGreedy

/-- Exponential $\epsilon$-greedy decay schedule:
$\epsilon(n) = \epsilon_{\min} + (\epsilon_{\max} - \epsilon_{\min}) e^{-\lambda n}$. -/
def epsSchedule (εMin εMax lam : ℝ) (n : ℕ) : ℝ :=
  εMin + (εMax - εMin) * Real.exp (-lam * n)

/-- Definitional unfolding of `epsSchedule`. -/
lemma epsSchedule_def (εMin εMax lam : ℝ) (n : ℕ) :
    epsSchedule εMin εMax lam n = εMin + (εMax - εMin) * Real.exp (-lam * n) := rfl

/-- Evaluation formula for `epsSchedule`. -/
@[simp, grind =] lemma epsSchedule_apply (εMin εMax lam : ℝ) (n : ℕ) :
    epsSchedule εMin εMax lam n = εMin + (εMax - εMin) * Real.exp (-lam * n) := rfl

/-- At episode `0`, `epsSchedule` equals `εMax`. -/
lemma epsSchedule_zero (εMin εMax lam : ℝ) :
    epsSchedule εMin εMax lam 0 = εMax := by simp [epsSchedule]

/-- For `εMin ≤ εMax` and `0 ≤ lam`, `epsSchedule` remains within `[εMin, εMax]`. -/
lemma epsSchedule_mem_Icc {εMin εMax lam : ℝ} (hε : εMin ≤ εMax) (hlam : 0 ≤ lam) (n : ℕ) :
    epsSchedule εMin εMax lam n ∈ Set.Icc εMin εMax := by
  rw [epsSchedule_apply, Set.mem_Icc]
  have hexp_pos : 0 ≤ Real.exp (-lam * n) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-lam * n) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (Nat.cast_nonneg n)
  have hdiff : 0 ≤ εMax - εMin := sub_nonneg.mpr hε
  refine ⟨by linarith [mul_nonneg hdiff hexp_pos], ?_⟩
  have hmul : (εMax - εMin) * Real.exp (-lam * n) ≤ (εMax - εMin) * 1 :=
    mul_le_mul_of_nonneg_left hexp_le hdiff
  linarith

/-- Whenever `εMin < εMax`, `epsSchedule` stays strictly above `εMin` at every episode. -/
lemma epsSchedule_gt_epsMin {εMin εMax lam : ℝ} (hε : εMin < εMax) (n : ℕ) :
    εMin < epsSchedule εMin εMax lam n := by
  rw [epsSchedule_apply]
  linarith [mul_pos (sub_pos.mpr hε) (Real.exp_pos (-lam * n))]

/-- For `0 < lam` and `εMin < εMax`, `epsSchedule` is strictly decreasing in the episode index. -/
theorem strictAnti_epsSchedule {εMin εMax lam : ℝ} (hlam : 0 < lam) (hε : εMin < εMax) :
    StrictAnti (epsSchedule εMin εMax lam) := by
  intro m n hmn
  rw [epsSchedule_apply, epsSchedule_apply]
  have hlt : -lam * (n : ℝ) < -lam * (m : ℝ) := by
    have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith [mul_lt_mul_of_pos_left hmn' hlam]
  have hexp : Real.exp (-lam * (n : ℝ)) < Real.exp (-lam * (m : ℝ)) :=
    Real.exp_lt_exp.mpr hlt
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hε)]

/-- For `0 < lam`, `epsSchedule` converges asymptotically to `εMin`. -/
theorem tendsto_epsSchedule_atTop {εMin εMax lam : ℝ} (hlam : 0 < lam) :
    Tendsto (epsSchedule εMin εMax lam) atTop (𝓝 εMin) := by
  have hneg : Tendsto (fun n : ℕ ↦ -lam * (n : ℝ)) atTop atBot := by
    have hpos : Tendsto (fun n : ℕ ↦ lam * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hlam
    exact (tendsto_neg_atTop_atBot.comp hpos).congr fun n ↦ by simp [neg_mul]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-lam * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  change Tendsto (fun n : ℕ ↦ εMin + (εMax - εMin) * Real.exp (-lam * n)) atTop (𝓝 εMin)
  simpa only [mul_zero, add_zero] using
    tendsto_const_nhds.add (hexp.const_mul (εMax - εMin))

/-- Randomized $\epsilon$-greedy action-selection PMF at state `s`: chooses `greedyFromQ Q s`
with probability `1 - ε` and explores uniformly over `A` with probability `ε`. -/
def epsGreedyPMF {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) : PMF A :=
  PMF.ofFintype
    (fun a ↦ ENNReal.ofReal
      ((1 - ε) * (if a = greedyFromQ Q s then 1 else 0) + ε / Fintype.card A))
    (by
      have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      have hnn : ∀ a : A,
          0 ≤ (1 - ε) * (if a = greedyFromQ Q s then 1 else 0) + ε / Fintype.card A := fun a ↦
        add_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) (by split_ifs <;> norm_num))
          (div_nonneg hε₀ hcard_pos.le)
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a]
      have hsum : ∑ a : A,
          ((1 - ε) * (if a = greedyFromQ Q s then 1 else 0) + ε / Fintype.card A) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.mem_univ, mul_div_cancel₀ _ hcard_pos.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Real-valued probability of action `a` under `epsGreedyPMF`. -/
@[simp, grind =]
lemma epsGreedyPMF_toReal {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) (a : A) :
    (epsGreedyPMF ε hε₀ hε₁ Q s a).toReal =
      (1 - ε) * (if a = greedyFromQ Q s then 1 else 0) + ε / Fintype.card A := by
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hnn : 0 ≤ (1 - ε) * (if a = greedyFromQ Q s then 1 else 0) + ε / Fintype.card A :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) (by split_ifs <;> norm_num))
      (div_nonneg hε₀ hcard_pos.le)
  rw [epsGreedyPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]

/-- For `0 < ε ≤ 1`, `epsGreedyPMF` assigns strictly positive probability to every action `a`. -/
theorem epsGreedyPMF_toReal_pos {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) (a : A) :
    0 < (epsGreedyPMF ε hε₀.le hε₁ Q s a).toReal := by
  rw [epsGreedyPMF_toReal]
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 0 ≤ (1 - ε) * (if a = greedyFromQ Q s then 1 else 0) :=
    mul_nonneg (sub_nonneg.mpr hε₁) (by split_ifs <;> norm_num)
  have h2 : 0 < ε / Fintype.card A := div_pos hε₀ hcard_pos
  linarith

/-- At `ε = 0`, `epsGreedyPMF` collapses to the deterministic greedy policy `greedyFromQ Q s`. -/
lemma epsGreedyPMF_zero {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (Q : S × A → ℝ) (s : S) :
    epsGreedyPMF (0 : ℝ) le_rfl zero_le_one Q s = PMF.pure (greedyFromQ Q s) := by
  ext a
  simp only [epsGreedyPMF, PMF.ofFintype_apply, PMF.pure_apply]
  split_ifs <;> simp

/-- The greedy action `greedyFromQ Q s` has the highest selection probability under
`epsGreedyPMF`. -/
lemma epsGreedyPMF_le_greedy {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (Q : S × A → ℝ) (s : S) (a : A) :
    (epsGreedyPMF ε hε₀ hε₁ Q s a).toReal ≤
      (epsGreedyPMF ε hε₀ hε₁ Q s (greedyFromQ Q s)).toReal := by
  simp only [epsGreedyPMF_toReal, ite_true, mul_one, add_le_add_iff_right]
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  split_ifs <;> linarith

/-- Deterministic $\epsilon$-greedy action selection rule: chooses exploration action `randAct` when
`u < ε` and otherwise chooses `greedyFromQ Q s`. -/
def epsGreedySelect {S A : Type*} [Fintype A] [Nonempty A]
    (u : ℝ) (randAct : A) (ε : ℝ) (Q : S × A → ℝ) (s : S) : A :=
  if u < ε then randAct else greedyFromQ Q s

/-- Definitional unfolding of `epsGreedySelect`. -/
lemma epsGreedySelect_def {S A : Type*} [Fintype A] [Nonempty A]
    (u : ℝ) (randAct : A) (ε : ℝ) (Q : S × A → ℝ) (s : S) :
    epsGreedySelect u randAct ε Q s = if u < ε then randAct else greedyFromQ Q s := rfl

/-- When `u < ε`, `epsGreedySelect` chooses the exploratory action `randAct`. -/
@[simp] lemma epsGreedySelect_of_lt {S A : Type*} [Fintype A] [Nonempty A]
    {u ε : ℝ} (h : u < ε) (randAct : A) (Q : S × A → ℝ) (s : S) :
    epsGreedySelect u randAct ε Q s = randAct := by simp [epsGreedySelect, h]

/-- When `ε ≤ u`, `epsGreedySelect` exploits the greedy action `greedyFromQ Q s`. -/
@[simp] lemma epsGreedySelect_of_le {S A : Type*} [Fintype A] [Nonempty A]
    {u ε : ℝ} (h : ε ≤ u) (randAct : A) (Q : S × A → ℝ) (s : S) :
    epsGreedySelect u randAct ε Q s = greedyFromQ Q s := by simp [epsGreedySelect, not_lt.mpr h]

end EpsGreedy

section Algorithm1

/-- Deterministic episodic RL environment interface with reset state `initState` and transition
function `step s a = (s', reward, done)`. -/
@[ext]
structure DetEpisodeEnv (S A : Type*) where
  /-- Initial state returned by environment reset at the start of each episode. -/
  initState : S
  /-- Deterministic transition `(nextState, reward, done)` upon taking action `a` in state `s`. -/
  step : S → A → S × ℝ × Bool

section Alg1Ops

variable {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
variable (env : DetEpisodeEnv S A) (α γ : ℝ)

/-- Single transition and episodic Q-table update, branching on whether `done` holds (terminal
update without bootstrapping vs. full Bellman update). -/
def alg1Step (state : S × (S × A → ℝ)) (a : A) : S × (S × A → ℝ) × Bool :=
  let res := env.step state.1 a
  let Q' := if res.2.2 then qUpdateTerminal state.2 α res.2.1 state.1 a
            else qUpdate state.2 α res.2.1 γ state.1 a res.1
  (res.1, Q', res.2.2)

/-- Bounded episodic Q-learning execution loop within one episode given action selector
`act : ℕ → S → (S × A → ℝ) → A` and remaining step budget `rem`. -/
def alg1Run (act : ℕ → S → (S × A → ℝ) → A) :
    ℕ → ℕ → S → (S × A → ℝ) → Bool → S × (S × A → ℝ) × Bool
  | _, 0, s, Q, done => (s, Q, done)
  | _, _ + 1, s, Q, true => (s, Q, true)
  | k, rem + 1, s, Q, false =>
      let next := alg1Step env α γ (s, Q) (act k s Q)
      alg1Run act (k + 1) rem next.1 next.2.1 next.2.2

/-- List of `(s, a)` pairs visited during an episodic Q-learning run before termination or budget
exhaustion. -/
def alg1Trace (act : ℕ → S → (S × A → ℝ) → A) :
    ℕ → ℕ → S → (S × A → ℝ) → Bool → List (S × A)
  | _, 0, _, _, _ => []
  | _, _ + 1, _, _, true => []
  | k, rem + 1, s, Q, false =>
      let a := act k s Q
      let next := alg1Step env α γ (s, Q) a
      (s, a) :: alg1Trace act (k + 1) rem next.1 next.2.1 next.2.2

/-- Updated Q-table produced by running one Q-learning episode from `env.initState` with step
budget `maxSteps`. -/
def alg1Episode (act : ℕ → S → (S × A → ℝ) → A) (maxSteps : ℕ) (Q₀ : S × A → ℝ) :
    S × A → ℝ :=
  (alg1Run env α γ act 0 maxSteps env.initState Q₀ false).2.1

/-- Multi-episode tabular Q-learning training loop starting from `Q = 0` and running `nEp`
episodes with exponentially decaying exploration `epsSchedule εMin εMax lam (n + 1)`. -/
def alg1Train (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps : ℕ) :
    ℕ → S × A → ℝ
  | 0 => 0
  | n + 1 =>
      let Qprev := alg1Train εMin εMax lam act maxSteps n
      let eps := epsSchedule εMin εMax lam (n + 1)
      alg1Episode env α γ (act (n + 1) eps) maxSteps Qprev

/-- Total number of Q-table updates performed across `nEp` episodes of `alg1Train`. -/
def alg1TrainSteps (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let Qprev := alg1Train env α γ εMin εMax lam act maxSteps n
      let eps := epsSchedule εMin εMax lam (n + 1)
      alg1TrainSteps εMin εMax lam act maxSteps n +
        (alg1Trace env α γ (act (n + 1) eps) 0 maxSteps env.initState Qprev false).length

/-- Greedy policy $\pi^*(s) = \arg\max_{a \in A} Q(s, a)$ extracted after `nEp` episodes of
`alg1Train`. -/
def alg1Policy (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps nEp : ℕ) : S → A :=
  greedyFromQ (alg1Train env α γ εMin εMax lam act maxSteps nEp)

/-- Evaluates `alg1Episode` directly via `alg1Run`. -/
lemma alg1Episode_def (act : ℕ → S → (S × A → ℝ) → A) (maxSteps : ℕ) (Q₀ : S × A → ℝ) :
    alg1Episode env α γ act maxSteps Q₀ =
      (alg1Run env α γ act 0 maxSteps env.initState Q₀ false).2.1 := rfl
/-- First projection (next state) of `alg1Step`. -/
@[simp] lemma alg1Step_fst (s : S) (Q : S × A → ℝ) (a : A) :
    (alg1Step env α γ (s, Q) a).1 = (env.step s a).1 := rfl
/-- Second projection's first component (updated Q-table) of `alg1Step`. -/
lemma alg1Step_snd_fst (s : S) (Q : S × A → ℝ) (a : A) :
    (alg1Step env α γ (s, Q) a).2.1 =
      if (env.step s a).2.2 then qUpdateTerminal Q α (env.step s a).2.1 s a
      else qUpdate Q α (env.step s a).2.1 γ s a (env.step s a).1 := rfl
/-- Third projection (`done` flag) of `alg1Step`. -/
@[simp] lemma alg1Step_snd_snd (s : S) (Q : S × A → ℝ) (a : A) :
    (alg1Step env α γ (s, Q) a).2.2 = (env.step s a).2.2 := rfl
/-- When `env.step s a` signals episode termination (`done = true`), `alg1Step` performs the
non-bootstrapping terminal update `qUpdateTerminal`. -/
lemma alg1Step_done_true (s : S) (Q : S × A → ℝ) (a : A)
    (hdone : (env.step s a).2.2 = true) :
    alg1Step env α γ (s, Q) a =
      ((env.step s a).1, qUpdateTerminal Q α (env.step s a).2.1 s a, true) := by
  simp [alg1Step, hdone]
/-- When `env.step s a` is non-terminal (`done = false`), `alg1Step` performs the full Bellman
update `qUpdate`. -/
lemma alg1Step_done_false (s : S) (Q : S × A → ℝ) (a : A)
    (hdone : (env.step s a).2.2 = false) :
    alg1Step env α γ (s, Q) a =
      ((env.step s a).1, qUpdate Q α (env.step s a).2.1 γ s a (env.step s a).1, false) := by
  simp [alg1Step, hdone]
/-- Once `done = true`, `alg1Run` leaves `s` and `Q` unchanged. -/
@[simp] lemma alg1Run_done (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ) :
    alg1Run env α γ act k rem s Q true = (s, Q, true) := by cases rem <;> rfl

/-- One step unfolding of `alg1Run` when `done = false` and budget `rem + 1`. -/
lemma alg1Run_succ_false (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ) :
    alg1Run env α γ act k (rem + 1) s Q false =
      alg1Run env α γ act (k + 1) rem (alg1Step env α γ (s, Q) (act k s Q)).1
        (alg1Step env α γ (s, Q) (act k s Q)).2.1 (alg1Step env α γ (s, Q) (act k s Q)).2.2 := rfl

/-- With zero remaining budget, `alg1Trace` is empty. -/
@[simp] lemma alg1Trace_zero (act : ℕ → S → (S × A → ℝ) → A) (k : ℕ) (s : S) (Q : S × A → ℝ)
    (done : Bool) : alg1Trace env α γ act k 0 s Q done = [] := rfl

/-- Once `done = true`, `alg1Trace` records no further state-action pairs. -/
@[simp] lemma alg1Trace_done (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ) :
    alg1Trace env α γ act k rem s Q true = [] := by cases rem <;> rfl

/-- One step unfolding of `alg1Trace` when `done = false` and budget `rem + 1`. -/
lemma alg1Trace_succ_false (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ) :
    alg1Trace env α γ act k (rem + 1) s Q false =
      (s, act k s Q) :: alg1Trace env α γ act (k + 1) rem
        (alg1Step env α γ (s, Q) (act k s Q)).1 (alg1Step env α γ (s, Q) (act k s Q)).2.1
        (alg1Step env α γ (s, Q) (act k s Q)).2.2 := rfl

/-- One non-terminal step (`done = false`) of `alg1Run` updates `Q` via `qUpdate`. -/
lemma alg1Run_step_false (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ)
    (hdone : (env.step s (act k s Q)).2.2 = false) :
    alg1Run env α γ act k (rem + 1) s Q false =
      alg1Run env α γ act (k + 1) rem (env.step s (act k s Q)).1
        (qUpdate Q α (env.step s (act k s Q)).2.1 γ s (act k s Q) (env.step s (act k s Q)).1)
        false := by simp [alg1Run, alg1Step_done_false, hdone]

/-- One terminal step (`done = true`) of `alg1Run` performs `qUpdateTerminal` and stops. -/
lemma alg1Run_step_true (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ)
    (hdone : (env.step s (act k s Q)).2.2 = true) :
    alg1Run env α γ act k (rem + 1) s Q false =
      ((env.step s (act k s Q)).1,
        qUpdateTerminal Q α (env.step s (act k s Q)).2.1 s (act k s Q), true) := by
  simp [alg1Run, alg1Step_done_true, hdone]

/-- Budget-splitting composition law for `alg1Run`. -/
lemma alg1Run_add (act : ℕ → S → (S × A → ℝ) → A) (k m n : ℕ) (s : S) (Q : S × A → ℝ)
    (done : Bool) :
    alg1Run env α γ act k (m + n) s Q done =
      let mid := alg1Run env α γ act k m s Q done
      alg1Run env α γ act (k + m) n mid.1 mid.2.1 mid.2.2 := by
  induction m generalizing k s Q done with
  | zero => simp [alg1Run]
  | succ m ih =>
      cases done with
      | true => rw [show m + 1 + n = (m + n) + 1 by omega]; simp [alg1Run_done]
      | false =>
          rw [show m + 1 + n = (m + n) + 1 by omega]
          simp only [alg1Run]; rw [ih (k + 1)]; simp [add_assoc, add_comm 1 m]

/-- The number of visited transitions in `alg1Trace` never exceeds the step budget `rem`. -/
lemma alg1Trace_length_le (act : ℕ → S → (S × A → ℝ) → A) (k rem : ℕ) (s : S) (Q : S × A → ℝ)
    (done : Bool) : (alg1Trace env α γ act k rem s Q done).length ≤ rem := by
  induction rem generalizing k s Q done with
  | zero => simp [alg1Trace]
  | succ rem ih =>
      cases done with
      | true => simp [alg1Trace_done]
      | false => simp only [alg1Trace, List.length_cons]; exact Nat.succ_le_succ (ih _ _ _ _)

/-- Along any run whose transitions remain non-terminal (`done = false`), `alg1Run` updates `Q`
identically to `applyDetSweep` over the visited trajectory `alg1Trace`. -/
theorem alg1Run_eq_applyDetSweep_of_done_false (nextState : S → S) (R : S → A → ℝ)
    (act : ℕ → S → (S × A → ℝ) → A)
    (henv : ∀ s a, (env.step s a).2.2 = false →
      (env.step s a).1 = nextState s ∧ (env.step s a).2.1 = R s a)
    (k rem : ℕ) (s : S) (Q : S × A → ℝ)
    (hrun : (alg1Run env α γ act k rem s Q false).2.2 = false) :
    (alg1Run env α γ act k rem s Q false).2.1 =
      applyDetSweep nextState R α γ (alg1Trace env α γ act k rem s Q false) Q := by
  induction rem generalizing k s Q with
  | zero => rfl
  | succ rem ih =>
      simp only [alg1Run, alg1Trace] at hrun ⊢
      have hnext_false : (alg1Step env α γ (s, Q) (act k s Q)).2.2 = false := by
        by_contra htrue
        have htr : (alg1Step env α γ (s, Q) (act k s Q)).2.2 = true :=
          Bool.eq_true_of_not_eq_false htrue
        rw [htr, alg1Run_done] at hrun; cases hrun
      have hstep_false : (env.step s (act k s Q)).2.2 = false := by
        simpa [alg1Step] using hnext_false
      obtain ⟨hs', hR⟩ := henv s (act k s Q) hstep_false
      have hstep_eq : alg1Step env α γ (s, Q) (act k s Q) =
          (nextState s, qUpdate Q α (R s (act k s Q)) γ s (act k s Q) (nextState s), false) := by
        rw [alg1Step_done_false env α γ s Q _ hstep_false, hs', hR]
      rw [hstep_eq] at hrun ⊢; rw [applyDetSweep_cons]
      exact ih (k + 1) (nextState s)
        (qUpdate Q α (R s (act k s Q)) γ s (act k s Q) (nextState s)) hrun

/-- Zero step budget leaves the Q-table unchanged in `alg1Episode`. -/
@[simp]
lemma alg1Episode_zero (act : ℕ → S → (S × A → ℝ) → A) (Q₀ : S × A → ℝ) :
    alg1Episode env α γ act 0 Q₀ = Q₀ := rfl

/-- If the first transition from `env.initState` terminates immediately (`done = true`), then
`alg1Episode` with any positive step budget performs a single terminal Q-update. -/
lemma alg1Episode_succ_of_done (act : ℕ → S → (S × A → ℝ) → A) (n : ℕ) (Q₀ : S × A → ℝ)
    (hdone : (env.step env.initState (act 0 env.initState Q₀)).2.2 = true) :
    alg1Episode env α γ act (n + 1) Q₀ =
      qUpdateTerminal Q₀ α (env.step env.initState (act 0 env.initState Q₀)).2.1
        env.initState (act 0 env.initState Q₀) := by
  simp [alg1Episode, alg1Run, alg1Step_done_true, hdone]

/-- Multi-step episode decomposition: if the first `m` steps from `env.initState` remain
non-terminal (`done = false`) and step `m` signals termination (`done = true`), then for any step
budget `m + 1 + extra`, `alg1Episode` performs `applyDetSweep` along the `m`-step prefix followed by
one terminal update `qUpdateTerminal`. -/
theorem alg1Episode_prefix_then_done (nextState : S → S) (R : S → A → ℝ)
    (act : ℕ → S → (S × A → ℝ) → A) (m extra : ℕ) (Q₀ : S × A → ℝ)
    (henv : ∀ s a, (env.step s a).2.2 = false →
      (env.step s a).1 = nextState s ∧ (env.step s a).2.1 = R s a)
    (hpre : (alg1Run env α γ act 0 m env.initState Q₀ false).2.2 = false)
    (hterm : (env.step (alg1Run env α γ act 0 m env.initState Q₀ false).1
      (act m (alg1Run env α γ act 0 m env.initState Q₀ false).1
        (alg1Run env α γ act 0 m env.initState Q₀ false).2.1)).2.2 = true) :
    let mid := alg1Run env α γ act 0 m env.initState Q₀ false
    let prefixQ := applyDetSweep nextState R α γ
      (alg1Trace env α γ act 0 m env.initState Q₀ false) Q₀
    let aTerm := act m mid.1 prefixQ
    alg1Episode env α γ act (m + 1 + extra) Q₀ =
      qUpdateTerminal prefixQ α (env.step mid.1 aTerm).2.1 mid.1 aTerm := by
  dsimp only
  have hQ : (alg1Run env α γ act 0 m env.initState Q₀ false).2.1 =
      applyDetSweep nextState R α γ (alg1Trace env α γ act 0 m env.initState Q₀ false) Q₀ :=
    alg1Run_eq_applyDetSweep_of_done_false env α γ nextState R act henv 0 m env.initState Q₀ hpre
  rw [hQ] at hterm
  rw [alg1Episode, show m + 1 + extra = m + (extra + 1) by omega, alg1Run_add]
  dsimp only
  rw [zero_add, hpre, hQ, alg1Run_step_true env α γ act m extra _ _ hterm]

/-- Initialization of `alg1Train` at `0` episodes is the zero Q-table. -/
@[simp] lemma alg1Train_zero (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps : ℕ) : alg1Train env α γ εMin εMax lam act maxSteps 0 = 0 := rfl

/-- One training episode step of `alg1Train`, evaluating `epsSchedule` at episode `n + 1`. -/
lemma alg1Train_succ (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps n : ℕ) :
    alg1Train env α γ εMin εMax lam act maxSteps (n + 1) =
      alg1Episode env α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1))) maxSteps
        (alg1Train env α γ εMin εMax lam act maxSteps n) := rfl

/-- Zero episodes of `alg1TrainSteps` perform `0` updates. -/
@[simp] lemma alg1TrainSteps_zero (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps : ℕ) : alg1TrainSteps env α γ εMin εMax lam act maxSteps 0 = 0 := rfl

/-- One training episode step of `alg1TrainSteps`. -/
lemma alg1TrainSteps_succ (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps n : ℕ) :
    alg1TrainSteps env α γ εMin εMax lam act maxSteps (n + 1) =
      alg1TrainSteps env α γ εMin εMax lam act maxSteps n +
        (alg1Trace env α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1))) 0 maxSteps
          env.initState (alg1Train env α γ εMin εMax lam act maxSteps n) false).length := rfl

/-- Total Q-update step count across `nEp` episodes of `alg1Train` is at most `nEp * maxSteps`. -/
theorem alg1TrainSteps_le (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    (maxSteps nEp : ℕ) :
    alg1TrainSteps env α γ εMin εMax lam act maxSteps nEp ≤ nEp * maxSteps := by
  induction nEp with
  | zero => simp [alg1TrainSteps]
  | succ n ih =>
      simp only [alg1TrainSteps, Nat.succ_mul]
      exact Nat.add_le_add ih (alg1Trace_length_le _ _ _ _ _ _ _ _ _)

/-- When `maxSteps ≤ Fintype.card S`, total Q-updates across `nEp` episodes are at most
`nEp * Fintype.card S`. -/
theorem alg1TrainSteps_le_mul_card [Fintype S] (εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) {maxSteps : ℕ} (hmax : maxSteps ≤ Fintype.card S)
    (nEp : ℕ) : alg1TrainSteps env α γ εMin εMax lam act maxSteps nEp ≤ nEp * Fintype.card S :=
  (alg1TrainSteps_le env α γ εMin εMax lam act maxSteps nEp).trans (Nat.mul_le_mul_left nEp hmax)

/-- When every episode of `alg1Train` visits a non-terminal trace `seq` on a deterministic
continuing environment, `alg1Train` agrees identically with `(applyDetSweep ...)^[nEp] 0` and
converges geometrically to `optQValue` whenever `seq` covers `S × A`. -/
theorem tendsto_alg1Train_optQValue_of_sweep [Fintype S] (nextState : S → S) (R : S → A → ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps : ℕ)
    (seq : List (S × A)) (hcov : ∀ sa : S × A, sa ∈ seq)
    (henv : ∀ s a, (env.step s a).2.2 = false →
      (env.step s a).1 = nextState s ∧ (env.step s a).2.1 = R s a)
    (hfalse : ∀ n Q, (alg1Run env α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1)))
      0 maxSteps env.initState Q false).2.2 = false)
    (htrace : ∀ n Q, alg1Trace env α γ (act (n + 1) (epsSchedule εMin εMax lam (n + 1)))
      0 maxSteps env.initState Q false = seq) :
    Tendsto (alg1Train env α γ εMin εMax lam act maxSteps) atTop
      (𝓝 (optQValue (fun s _ ↦ PMF.pure (nextState s)) R hγ₀ hγ₁)) := by
  have heq : ∀ n, alg1Train env α γ εMin εMax lam act maxSteps n =
      (applyDetSweep nextState R α γ seq)^[n] 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
        rw [alg1Train_succ, alg1Episode,
          alg1Run_eq_applyDetSweep_of_done_false env α γ nextState R _ henv 0 maxSteps
            env.initState _ (hfalse n _),
          htrace n _, ih, Function.iterate_succ_apply']
  exact (tendsto_iterate_applyDetSweep_optQValue nextState R hα₀ hα₁ hγ₀ hγ₁ hcov 0).congr
    fun n ↦ (heq n).symm

end Alg1Ops
end Algorithm1
end Papers.arxiv_2602_03526
