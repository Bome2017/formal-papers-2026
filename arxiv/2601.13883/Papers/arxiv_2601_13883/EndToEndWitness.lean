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

public import Papers.arxiv_2601_13883.Decomposition
public import Papers.arxiv_2601_13883.OptimalityPreservation

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# End-to-End TN-NTN Specializations, Action-Dependent Kernel Counterexamples, and Witness

Connects the OFDM TN-NTN system model and SRB decomposition (`Decomposition`), discounted
occupancy-measure constraint handling (`OccupancyAndLagrangian`), and exogenous sequential
optimality preservation (`OptimalityPreservation`) of Cuong Le, Thang X. Vu, Stefano Andrenacci,
and Symeon Chatzinotas, *"Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability
and Flexibility"* (`arXiv:2601.13883v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Exogenous per-step maximization equivalence**: `isOptimalRL1All_pure_of_forall_max`,
  `forall_reward_le_of_isOptimalRL1All`.
- **End-to-end TN-NTN specializations**: `tnNtn_lemma1_obj_decomposition`,
  `tnNtn_theorem1_optimality_preservation`,
  `tnNtn_theorem1_optimality_preservation_all_policies`,
  `tnNtn_theorem1_optimality_preservation_bsFactored`,
  `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`.
- **Action-dependent kernel counterexamples**: `erratumKernel`, `erratumGroupReward`,
  `erratumGlobalReward`, `genRL2Objective`, `pairSeqPolicy`, `erratum_satisfiesRewardDecomposition`,
  `counterexample_lemma2_action_dependent_kernel`,
  `counterexample_theorem1_action_dependent_kernel`.
- **Coexisting TN-NTN benchmark system and joint non-vacuity witness**: `benchmarkTNNTNSystem`,
  `benchmarkSRBDecomposition`, `benchmarkChannelState`, `benchmarkDecomposedAction`,
  `benchmarkEnvKernel`, `exists_coexisting_tn_ntn_witness`.

## Source correspondence

- `Mainfile.tex`:
  - Section III-C1 (`Mainfile.tex:237`): `isOptimalRL1All_pure_of_forall_max`,
    `forall_reward_le_of_isOptimalRL1All`.
  - Section III-B & III-C2 (Lemma 1, Theorem 1, Claim 1) and
    Section III-D (Proposition 1, Eqs. (11)–(14)):
    `tnNtn_lemma1_obj_decomposition`, `tnNtn_theorem1_optimality_preservation`,
    `tnNtn_theorem1_optimality_preservation_all_policies`,
    `tnNtn_theorem1_optimality_preservation_bsFactored`,
    `tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero`.
  - Section II / III-A / III-C coexisting TBS-NTBS model: `benchmarkTNNTNSystem`,
    `benchmarkSRBDecomposition`, `benchmarkChannelState`, `benchmarkDecomposedAction`,
    `benchmarkEnvKernel`, `exists_coexisting_tn_ntn_witness`.

## Formalization Notes

See `README.md#formalization-notes` (`Mainfile.tex:121, 159, 189, 203–210, 235, 237`):
- Lemma 2 and Theorem 1 (Optimality Preservation) do not hold under a general action-dependent
  transition kernel `P(s' | s, a)` even when Assumptions 1 and 2 and zero constraint costs
  hold. Both failures (including both directions of Theorem 1) are formally proved in
  `counterexample_lemma2_action_dependent_kernel` and
  `counterexample_theorem1_action_dependent_kernel`; the sharp repair under exogenous state
  transitions `P(s, a) = P_env(s)` (`Mainfile.tex:237`) is established in
  `OptimalityPreservation.lean` (and extended to arbitrary measurable state spaces including
  `ChannelState` in `ContinuousStateMDP.lean`) and specialized here.
- Coupled QoS constraints (Eq. (8)) break both Lemma 2 and Theorem 1 even under exogenous
  transitions and Assumptions 1 and 2 (formalized in `ContinuousChannelWitness.lean`), consistent
  with `Mainfile.tex:235`.
-/

public section
noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2601_13883

/-! ### 1. Exogenous Per-Step Maximization Equivalence (Section III-C1) -/

section ExogenousPerStepEquivalence

variable {S : Type*} [Fintype S] {M : ℕ} {A : Fin M → Type*} [∀ m, Fintype (A m)]

/-- Under exogenous state evolution `exoKernel P_env` and `0 ≤ γ < 1`, any deterministic policy
selecting a pointwise reward maximizer `a_star s` at every state `s` is globally optimal for
RL1 over all stationary randomized joint policies. -/
theorem isOptimalRL1All_pure_of_forall_max (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → FullAction A → ℝ)
    (a_star : S → FullAction A)
    (hmax : ∀ (s : S) (a : FullAction A), r s a ≤ r s (a_star s)) :
    IsOptimalRL1All P_env μ γ r (fun s ↦ PMF.pure (a_star s)) := by
  classical
  rw [isOptimalRL1All_iff]
  intro π'
  rw [rl1Objective_apply, rl1Objective_apply, discountedExpect_apply, discountedExpect_apply]
  refine Summable.tsum_le_tsum (fun t ↦ ?_)
    (summable_pow_mul_stageExpect (exoKernel P_env) μ π' hγ₀ hγ₁ r)
    (summable_pow_mul_stageExpect (exoKernel P_env) μ (fun s ↦ PMF.pure (a_star s)) hγ₀ hγ₁ r)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ t)
  rw [stageExpect_apply, stageExpect_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  simp_rw [stateDistAt_exoKernel_eq]
  have hrhs : ∑ a : FullAction A,
      (exoStateDistAt P_env μ t s).toReal * (PMF.pure (a_star s) a).toReal * r s a =
        (exoStateDistAt P_env μ t s).toReal * r s (a_star s) := by
    rw [Finset.sum_eq_single (a_star s)]
    · simp [PMF.pure_apply]
    · intro a _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ (a_star s)) hmem
  rw [hrhs]
  calc
    ∑ a : FullAction A, (exoStateDistAt P_env μ t s).toReal * (π' s a).toReal * r s a
      ≤ ∑ a : FullAction A,
          (exoStateDistAt P_env μ t s).toReal * (π' s a).toReal * r s (a_star s) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hmax s a)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (exoStateDistAt P_env μ t s).toReal * (∑ a : FullAction A, (π' s a).toReal) *
          r s (a_star s) := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = (exoStateDistAt P_env μ t s).toReal * r s (a_star s) := by
        rw [PMF.sum_toReal_eq_one, mul_one]

/-- Converse per-step maximization necessity on reachable states: under `0 < γ < 1` and exogenous
evolution `exoKernel P_env`, every action `a` given strictly positive probability by a globally
RL1-optimal policy `π` at any reachable state `s` maximizes `r s ·`. -/
theorem forall_reward_le_of_isOptimalRL1All (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (r : S → FullAction A → ℝ)
    (π : S → PMF (FullAction A)) (hopt : IsOptimalRL1All P_env μ γ r π)
    {t : ℕ} {s : S} {a : FullAction A}
    (hs : 0 < (exoStateDistAt P_env μ t s).toReal)
    (ha : 0 < (π s a).toReal) :
    ∀ a' : FullAction A, r s a' ≤ r s a := by
  classical
  rcases Finset.exists_mem_eq_sup' (⟨a, Finset.mem_univ a⟩ : (Finset.univ : Finset _).Nonempty)
    (r s) with ⟨a_max, _, hmax_eq⟩
  have hle_max : ∀ b : FullAction A, r s b ≤ r s a_max := fun b ↦ by
    rw [← hmax_eq]; exact Finset.le_sup' (r s) (Finset.mem_univ b)
  let π' : S → PMF (FullAction A) := fun s₀ ↦ if s₀ = s then PMF.pure a_max else π s₀
  let gap : ℝ := ∑ b : FullAction A, (π s b).toReal * (r s a_max - r s b)
  have hgap_nonneg : 0 ≤ gap :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle_max b))
  have hstage_diff : ∀ n : ℕ,
      stageExpect (exoKernel P_env) μ π' r n - stageExpect (exoKernel P_env) μ π r n =
        (exoStateDistAt P_env μ n s).toReal * gap := by
    intro n
    rw [stageExpect_apply, stageExpect_apply, ← Finset.sum_sub_distrib]
    simp_rw [stateDistAt_exoKernel_eq]
    rw [Finset.sum_eq_single s]
    · have h1 : ∑ b : FullAction A,
          (exoStateDistAt P_env μ n s).toReal * (π' s b).toReal * r s b =
            (exoStateDistAt P_env μ n s).toReal * r s a_max := by
        simp only [π', ↓reduceIte]
        rw [Finset.sum_eq_single a_max]
        · simp [PMF.pure_apply]
        · intro b _ hb; simp [PMF.pure_apply, hb]
        · intro hmem; exact absurd (Finset.mem_univ a_max) hmem
      have h2 : (exoStateDistAt P_env μ n s).toReal * r s a_max =
          ∑ b : FullAction A,
            (exoStateDistAt P_env μ n s).toReal * (π s b).toReal * r s a_max := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · intro s₀ _ hs₀; simp [π', hs₀]
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hle_obj : rl1Objective P_env μ γ r π' ≤ rl1Objective P_env μ γ r π :=
    (isOptimalRL1All_iff.mp hopt) π'
  rw [rl1Objective_apply, rl1Objective_apply,
    discountedExpect_apply, discountedExpect_apply] at hle_obj
  have hsum_pi' := summable_pow_mul_stageExpect (exoKernel P_env) μ π' hγ₀.le hγ₁ r
  have hsum_pi := summable_pow_mul_stageExpect (exoKernel P_env) μ π hγ₀.le hγ₁ r
  have heq : (fun n : ℕ ↦ γ ^ n * ((exoStateDistAt P_env μ n s).toReal * gap)) =
      fun n ↦ γ ^ n * stageExpect (exoKernel P_env) μ π' r n -
        γ ^ n * stageExpect (exoKernel P_env) μ π r n :=
    funext fun n ↦ by rw [← mul_sub, hstage_diff n]
  have hdiff_le : (∑' n : ℕ, γ ^ n * ((exoStateDistAt P_env μ n s).toReal * gap)) ≤ 0 := by
    rw [heq, hsum_pi'.tsum_sub hsum_pi]; linarith
  have hsum_diff : Summable fun n : ℕ ↦ γ ^ n * ((exoStateDistAt P_env μ n s).toReal * gap) := by
    rw [heq]; exact hsum_pi'.sub hsum_pi
  have ht_le : γ ^ t * ((exoStateDistAt P_env μ t s).toReal * gap) ≤ 0 :=
    (hsum_diff.le_tsum t fun n _ ↦
      mul_nonneg (pow_nonneg hγ₀.le n) (mul_nonneg ENNReal.toReal_nonneg hgap_nonneg)).trans
      hdiff_le
  have hgap_zero : gap = 0 := by
    refine le_antisymm ?_ hgap_nonneg
    by_contra hpos; push Not at hpos
    have hmul : 0 < γ ^ t * ((exoStateDistAt P_env μ t s).toReal * gap) := by
      rw [← mul_assoc]; exact mul_pos (mul_pos (pow_pos hγ₀ t) hs) hpos
    linarith
  have hterm_le : (π s a).toReal * (r s a_max - r s a) ≤ gap :=
    Finset.single_le_sum
      (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle_max b)))
      (Finset.mem_univ a)
  have hsub_le : r s a_max - r s a ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hmul_pos : 0 < (π s a).toReal * (r s a_max - r s a) := mul_pos ha hpos
    linarith
  exact fun a' ↦ by linarith [hle_max a']

end ExogenousPerStepEquivalence

/-! ### 2. End-to-End TN-NTN Specializations -/

section TNNTNSpecializations

variable {S BS User Subchannel : Type*} [Fintype S] [Fintype BS] [DecidableEq BS]
variable [DecidableEq User] [DecidableEq Subchannel] {M : ℕ}
variable {sys : DownlinkSystem BS User Subchannel}

/-- End-to-end specialization of Lemma 1 to the TN-NTN OFDM
SRB decomposition via Claim 1 (`claim1_reward_decomposition`). -/
theorem tnNtn_lemma1_obj_decomposition (decomp : SRBDecomposition sys (Fin M))
    (stateMap : S → ChannelState BS User Subchannel) (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πBar : ∀ m : Fin M, SeqGroupPolicy S (GroupSRBAction decomp) m) :
    rl1Objective P_env μ γ (fun s a ↦ globalReward decomp (stateMap s) a)
        (composedJointPolicy πBar) =
      ∑ m : Fin M,
        rl2Objective P_env μ γ m
          (fun s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
          (prefixJointPMF πBar m.1 m.2.le) (πBar m) :=
  lemma1_obj_decomposition P_env μ hγ₀ hγ₁
    (fun s a ↦ globalReward decomp (stateMap s) a)
    (fun m s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
    (satisfiesRewardDecomposition_iff.mpr fun s a ↦
      claim1_reward_decomposition decomp (stateMap s) a) πBar

/-- End-to-end specialization of Theorem 1 (Optimality Preservation over sequential policies) to
the TN-NTN OFDM SRB decomposition. -/
theorem tnNtn_theorem1_optimality_preservation (decomp : SRBDecomposition sys (Fin M))
    (stateMap : S → ChannelState BS User Subchannel) (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πBar : ∀ m : Fin M, SeqGroupPolicy S (GroupSRBAction decomp) m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m
          (fun s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
          (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsOptimalRL1Seq P_env μ γ (fun s a ↦ globalReward decomp (stateMap s) a) πBar := by
  have hne : ∀ m : Fin M, Nonempty (GroupSRBAction decomp m) := nonempty_groupSRBAction decomp
  exact theorem1_optimality_preservation P_env μ hγ₀ hγ₁
    (fun s a ↦ globalReward decomp (stateMap s) a)
    (fun m s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
    (satisfiesRewardDecomposition_iff.mpr fun s a ↦
      claim1_reward_decomposition decomp (stateMap s) a) πBar

/-- End-to-end specialization of Theorem 1 (Optimality Preservation over all stationary randomized
joint policies) to the TN-NTN OFDM SRB decomposition. -/
theorem tnNtn_theorem1_optimality_preservation_all_policies (decomp : SRBDecomposition sys (Fin M))
    (stateMap : S → ChannelState BS User Subchannel) (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πBar : ∀ m : Fin M, SeqGroupPolicy S (GroupSRBAction decomp) m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m
          (fun s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
          (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsOptimalRL1All P_env μ γ (fun s a ↦ globalReward decomp (stateMap s) a)
        (composedJointPolicy πBar) := by
  have hne : ∀ m : Fin M, Nonempty (GroupSRBAction decomp m) := nonempty_groupSRBAction decomp
  exact theorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁
    (fun s a ↦ globalReward decomp (stateMap s) a)
    (fun m s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
    (satisfiesRewardDecomposition_iff.mpr fun s a ↦
      claim1_reward_decomposition decomp (stateMap s) a) πBar

/-- End-to-end specialization of Theorem 1 (BS-factored sequential agents, Figure 2) to the
TN-NTN OFDM SRB decomposition with local agent action spaces `LocalSRBAction decomp`. -/
theorem tnNtn_theorem1_optimality_preservation_bsFactored (decomp : SRBDecomposition sys (Fin M))
    (stateMap : S → ChannelState BS User Subchannel) (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S (LocalSRBAction decomp) n m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m
          (fun s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsOptimalRL1BSFactored P_env μ γ (fun s a ↦ globalReward decomp (stateMap s) a)
        (fun n ↦ composedJointPolicy (π_agent n)) := by
  have hne : ∀ (n : BS) (m : Fin M), Nonempty (LocalSRBAction decomp n m) :=
    nonempty_localSRBAction decomp
  exact theorem1_optimality_preservation_bsFactored P_env μ hγ₀ hγ₁
    (fun s a ↦ globalReward decomp (stateMap s) a)
    (fun m s a_m ↦ onlyGroupReward decomp m (stateMap s) a_m)
    (satisfiesRewardDecomposition_iff.mpr fun s a ↦
      claim1_reward_decomposition decomp (stateMap s) a) π_agent

/-- End-to-end stepwise P1 feasibility from occupancy-measure QoS constraints: for any transition
kernel `P`, `0 < γ < 1`, and `[Nonempty Group]`, if the occupancy-measure expected `qosCost` is
nonpositive for every user `k ∈ sys.users n`, then `(inducedAssign, inducedPower)` satisfies
`IsFeasibleP1` at every reachable state-action pair `(s, a)` at every time step `t`. -/
theorem tnNtn_stepwise_isFeasibleP1_of_avgCost_le_zero {Group : Type*} [Fintype Group]
    [DecidableEq Group] [Nonempty Group] (decomp : SRBDecomposition sys Group)
    (stateMap : S → ChannelState BS User Subchannel)
    (P : S → DecomposedSRBAction decomp → PMF S) (μ : PMF S)
    (π : S → PMF (DecomposedSRBAction decomp)) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (havg : ∀ n : BS, ∀ k ∈ sys.users n,
      occupancyExpect (discountedOccupancyPMF P μ π hγ₀.le hγ₁) π
        (fun s a ↦ qosCost decomp (stateMap s) a k n) ≤ 0)
    (t : ℕ) {s : S} {a : DecomposedSRBAction decomp}
    (hs : 0 < (stateDistAt P μ π t s).toReal) (ha : 0 < (π s a).toReal) :
    IsFeasibleP1 sys (stateMap s) (inducedAssign decomp a) (inducedPower decomp a) := by
  rw [isFeasibleP1_induced_iff_qosCost_eq_zero]
  exact fun n k hk ↦ stepwise_qos_of_avgCost_le_zero P μ π hγ₀ hγ₁
    (fun s a ↦ qosCost decomp (stateMap s) a k n)
    (fun s a ↦ qosCost_nonneg decomp (stateMap s) a k n)
    (havg n k hk) t hs ha

end TNNTNSpecializations

/-! ### 3. Action-Dependent Kernel Counterexamples -/

section ErratumCounterexamples

/-- Two-state action-dependent transition kernel on `S = Bool` with `M = 2` binary-action groups:
from state `false`, group `0`'s action determines the next state (`PMF.pure (a 0)`); state `true`
is absorbing (`PMF.pure true`). -/
def erratumKernel : Bool → FullAction (fun _ : Fin 2 ↦ Bool) → PMF Bool
  | false, a => PMF.pure (a 0)
  | true, _ => PMF.pure true

/-- Transition kernel from state `false` moves deterministically to `a 0`. -/
@[simp]
theorem erratumKernel_false (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    erratumKernel false a = PMF.pure (a 0) := by rfl

/-- Transition kernel from state `true` stays deterministically at `true`. -/
@[simp]
theorem erratumKernel_true (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    erratumKernel true a = PMF.pure true := by rfl

/-- Decoupled per-group rewards for the two-state counterexample: group `0` receives `1`
for playing `false` and `0` for `true`; group `1` receives `10` for playing `true` in absorbing
state `true`, and `0` otherwise. -/
def erratumGroupReward : Fin 2 → Bool → Bool → ℝ
  | ⟨0, _⟩ => fun _ a₀ ↦ if a₀ then 0 else 1
  | ⟨1, _⟩ => fun s a₁ ↦ if s then (if a₁ then 10 else 0) else 0

/-- Evaluation of `erratumGroupReward` for group `0`. -/
@[simp]
theorem erratumGroupReward_zero (s a₀ : Bool) :
    erratumGroupReward 0 s a₀ = if a₀ then 0 else 1 := by rfl

/-- Evaluation of `erratumGroupReward` for group `1`. -/
@[simp]
theorem erratumGroupReward_one (s a₁ : Bool) :
    erratumGroupReward 1 s a₁ = if s then (if a₁ then 10 else 0) else 0 := by rfl

/-- Additive global reward for the counterexample, satisfying Assumption 2 by construction. -/
def erratumGlobalReward (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) : ℝ :=
  ∑ m : Fin 2, erratumGroupReward m s (a m)

/-- Evaluation formula for `erratumGlobalReward`. -/
@[simp]
theorem erratumGlobalReward_apply (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    erratumGlobalReward s a = ∑ m : Fin 2, erratumGroupReward m s (a m) := by rfl

/-- `erratumGlobalReward` and `erratumGroupReward` satisfy Assumption 2. -/
theorem erratum_satisfiesRewardDecomposition :
    SatisfiesRewardDecomposition erratumGlobalReward erratumGroupReward :=
  satisfiesRewardDecomposition_iff.mpr fun _ _ ↦ rfl

/-- General-kernel RL2 subproblem objective for group `m` under an arbitrary action-dependent
transition kernel `P` and sequentially composed policy profile `πBar`. -/
def genRL2Objective {S : Type*} [Fintype S] {M : ℕ} {A : Fin M → Type*} [∀ m, Fintype (A m)]
    (P : S → FullAction A → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M) (rBar_m : S → A m → ℝ)
    (πBar : ∀ j : Fin M, SeqGroupPolicy S A j) : ℝ :=
  discountedExpect P μ (composedJointPolicy πBar) γ (fun s a ↦ rBar_m s (a m))

/-- Evaluation formula for `genRL2Objective`. -/
theorem genRL2Objective_apply {S : Type*} [Fintype S] {M : ℕ} {A : Fin M → Type*}
    [∀ m, Fintype (A m)] (P : S → FullAction A → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M)
    (rBar_m : S → A m → ℝ) (πBar : ∀ j : Fin M, SeqGroupPolicy S A j) :
    genRL2Objective P μ γ m rBar_m πBar =
      discountedExpect P μ (composedJointPolicy πBar) γ (fun s a ↦ rBar_m s (a m)) := by rfl

/-- Pair a group-`0` sequential policy and a group-`1` sequential policy into a two-group
sequential policy profile on `S = Bool`, `A _ = Bool`. -/
def pairSeqPolicy (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m
  | ⟨0, _⟩ => π₀
  | ⟨1, _⟩ => π₁

/-- Group-`0` projection of `pairSeqPolicy`. -/
@[simp]
theorem pairSeqPolicy_zero (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    pairSeqPolicy π₀ π₁ 0 = π₀ := by rfl

/-- Group-`1` projection of `pairSeqPolicy`. -/
@[simp]
theorem pairSeqPolicy_one (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    pairSeqPolicy π₀ π₁ 1 = π₁ := by rfl

private lemma tsum_half_pow : (∑' t : ℕ, ((1 : ℝ) / 2) ^ t) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma tsum_half_pow_succ : (∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1)) = 1 := by
  have h : (fun t : ℕ ↦ ((1 : ℝ) / 2) ^ (t + 1)) = fun t ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t) :=
    funext fun t ↦ pow_succ' _ t
  rw [h, tsum_mul_left, tsum_half_pow]; norm_num

private lemma sum_fullAction_bool_stay_le_one
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) (s : Bool) :
    ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
      (π s a).toReal * (if a 0 then (0 : ℝ) else 1) ≤ 1 :=
  calc
    ∑ a : FullAction (fun _ : Fin 2 ↦ Bool), (π s a).toReal * (if a 0 then (0 : ℝ) else 1)
      ≤ ∑ a : FullAction (fun _ : Fin 2 ↦ Bool), (π s a).toReal * 1 :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    _ = 1 := by simp_rw [mul_one]; exact PMF.sum_toReal_eq_one (π s)

private lemma erratum_stateDistAt_false
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) :
    ∀ t : ℕ,
      (stateDistAt erratumKernel (PMF.pure false) π t false).toReal =
        (∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
          (π false a).toReal * (if a 0 then (0 : ℝ) else 1)) ^ t
  | 0 => by simp [PMF.pure_apply]
  | t + 1 => by
      rw [toReal_stateDistAt_succ, Fintype.sum_bool, erratum_stateDistAt_false π t, pow_succ]
      have htrue : ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
          (stateDistAt erratumKernel (PMF.pure false) π t true).toReal * (π true a).toReal *
            (erratumKernel true a false).toReal = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [PMF.pure_apply]
      rw [htrue, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [erratumKernel_false, PMF.pure_apply, mul_assoc]
      cases h : a 0 <;> simp

private lemma erratum_stateDistAt_true
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) (t : ℕ) :
    (stateDistAt erratumKernel (PMF.pure false) π t true).toReal =
      1 - (stateDistAt erratumKernel (PMF.pure false) π t false).toReal := by
  have hsum : (stateDistAt erratumKernel (PMF.pure false) π t true).toReal +
      (stateDistAt erratumKernel (PMF.pure false) π t false).toReal = 1 := by
    simpa [Fintype.sum_bool] using
      PMF.sum_toReal_eq_one (stateDistAt erratumKernel (PMF.pure false) π t)
  linarith

private lemma erratum_stageExpect_zero_le_one
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) (t : ℕ) :
    stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 0 s (a 0)) t ≤ 1 :=
  calc
    stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 0 s (a 0)) t
      = ∑ s : Bool, (stateDistAt erratumKernel (PMF.pure false) π t s).toReal *
          ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
            (π s a).toReal * (if a 0 then (0 : ℝ) else 1) := by
        rw [stageExpect_apply]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [erratumGroupReward_zero, mul_assoc]
    _ ≤ ∑ s : Bool, (stateDistAt erratumKernel (PMF.pure false) π t s).toReal * 1 :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (sum_fullAction_bool_stay_le_one π s) ENNReal.toReal_nonneg
    _ = 1 := by simp_rw [mul_one]; exact PMF.sum_toReal_eq_one _

private lemma erratum_discountedExpect_zero_le_two
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) :
    discountedExpect erratumKernel (PMF.pure false) π (1 / 2)
        (fun s a ↦ erratumGroupReward 0 s (a 0)) ≤ 2 := by
  rw [discountedExpect_apply]
  calc
    ∑' t : ℕ, ((1 : ℝ) / 2) ^ t *
        stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 0 s (a 0)) t
      ≤ ∑' t : ℕ, ((1 : ℝ) / 2) ^ t := by
        refine Summable.tsum_le_tsum (fun t ↦ ?_)
          (summable_pow_mul_stageExpect erratumKernel (PMF.pure false) π
            (by norm_num) (by norm_num) _)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (erratum_stageExpect_zero_le_one π t) (pow_nonneg (by norm_num) t)
    _ = 2 := tsum_half_pow

private lemma erratum_stay_prob_of_pure_zero (b : Bool)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) (s : Bool) :
    ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
      (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure b) π₁) s a).toReal *
        (if a 0 then (0 : ℝ) else 1) = if b then 0 else 1 := by
  have h := sum_composedJointPolicy_mul_groupReward_eq
    (pairSeqPolicy (fun _ _ ↦ PMF.pure b) π₁) 0 (erratumGroupReward 0) s
  have hmarg : marginalGroupPolicy
      (prefixJointPMF (pairSeqPolicy (fun _ _ ↦ PMF.pure b) π₁) 0 (by omega))
      (pairSeqPolicy (fun _ _ ↦ PMF.pure b) π₁ 0) s = PMF.pure b := by
    rw [marginalGroupPolicy_apply, pairSeqPolicy_zero, prefixJointPMF_zero, PMF.pure_bind]
  cases b <;> simpa [erratumGroupReward_zero, hmarg, Fintype.sum_bool, PMF.pure_apply] using h

private lemma erratum_genRL2_zero_pair_stay
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0)
        (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁) = 2 := by
  rw [genRL2Objective_apply, discountedExpect_apply]
  calc
    ∑' t : ℕ, ((1 : ℝ) / 2) ^ t *
        stageExpect erratumKernel (PMF.pure false)
          (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁))
          (fun s a ↦ erratumGroupReward 0 s (a 0)) t
      = ∑' t : ℕ, ((1 : ℝ) / 2) ^ t := by
        refine tsum_congr fun t ↦ ?_
        have hstage : stageExpect erratumKernel (PMF.pure false)
            (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁))
            (fun s a ↦ erratumGroupReward 0 s (a 0)) t = 1 := by
          rw [stageExpect_apply]
          calc
            ∑ s : Bool, ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
                (stateDistAt erratumKernel (PMF.pure false)
                  (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁)) t s).toReal *
                  (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁) s a).toReal *
                  erratumGroupReward 0 s (a 0)
              = ∑ s : Bool, (stateDistAt erratumKernel (PMF.pure false)
                  (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁)) t s).toReal *
                  1 := Finset.sum_congr rfl fun s _ ↦ by
                have h := erratum_stay_prob_of_pure_zero false π₁ s
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                simp_rw [erratumGroupReward_zero, mul_assoc, ← Finset.mul_sum, h]
            _ = 1 := by simp_rw [mul_one]; exact PMF.sum_toReal_eq_one _
        rw [hstage, mul_one]
    _ = 2 := tsum_half_pow

private lemma erratum_discountedExpect_one_eq_zero_of_stay_one
    (π : Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool)))
    (hp : ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
      (π false a).toReal * (if a 0 then (0 : ℝ) else 1) = 1) :
    discountedExpect erratumKernel (PMF.pure false) π (1 / 2)
        (fun s a ↦ erratumGroupReward 1 s (a 1)) = 0 := by
  rw [discountedExpect_apply]
  refine (tsum_congr fun t ↦ ?_).trans tsum_zero
  have htrue : (stateDistAt erratumKernel (PMF.pure false) π t true).toReal = 0 := by
    rw [erratum_stateDistAt_true, erratum_stateDistAt_false, hp, one_pow, sub_self]
  have hstage : stageExpect erratumKernel (PMF.pure false) π
      (fun s a ↦ erratumGroupReward 1 s (a 1)) t = 0 := by
    rw [stageExpect_apply, Fintype.sum_bool, htrue]; simp [erratumGroupReward_one]
  rw [hstage, mul_zero]

private lemma erratum_genRL2_one_pair_stay
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
        (pairSeqPolicy (fun _ _ ↦ PMF.pure false) π₁) = 0 :=
  erratum_discountedExpect_one_eq_zero_of_stay_one _
    (by simpa using erratum_stay_prob_of_pure_zero false π₁ false)

private lemma erratum_genRL2_one_pair_move_le_ten
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) :
    genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
        (pairSeqPolicy (fun _ _ ↦ PMF.pure true) π₁) ≤ 10 := by
  let π := composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure true) π₁)
  have hsum := summable_pow_mul_stageExpect erratumKernel (PMF.pure false) π
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun s a ↦ erratumGroupReward 1 s (a 1))
  rw [genRL2Objective_apply, discountedExpect_apply, hsum.tsum_eq_zero_add]
  have h0 : ((1 : ℝ) / 2) ^ 0 *
      stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 1 s (a 1)) 0 =
        0 := by
    rw [stageExpect_apply, Fintype.sum_bool]; simp [PMF.pure_apply, erratumGroupReward_one]
  rw [h0, zero_add]
  calc
    ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) *
        stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 1 s (a 1))
          (t + 1)
      ≤ ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) * (10 : ℝ) := by
        refine Summable.tsum_le_tsum (fun t ↦ ?_) (hsum.comp_injective Nat.succ_injective)
          (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective Nat.succ_injective).mul_right 10)
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) (t + 1))
        rw [stageExpect_apply, Fintype.sum_bool]
        have hfalse : (stateDistAt erratumKernel (PMF.pure false) π (t + 1) false).toReal = 0 := by
          rw [erratum_stateDistAt_false,
            show (∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
              (π false a).toReal * (if a 0 then (0 : ℝ) else 1)) = 0 by
                simpa [π] using erratum_stay_prob_of_pure_zero true π₁ false,
            zero_pow (Nat.succ_ne_zero t)]
        have htrue : (stateDistAt erratumKernel (PMF.pure false) π (t + 1) true).toReal = 1 := by
          rw [erratum_stateDistAt_true, hfalse, sub_zero]
        rw [htrue, hfalse]
        simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero, erratumGroupReward_one,
          ↓reduceIte]
        calc
          ∑ a : FullAction (fun _ : Fin 2 ↦ Bool), (π true a).toReal * (if a 1 then (10 : ℝ) else 0)
            ≤ ∑ a : FullAction (fun _ : Fin 2 ↦ Bool), (π true a).toReal * 10 :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
          _ = 10 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = 10 := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma erratum_genRL2_one_pair_move_hi :
    genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
        (pairSeqPolicy (fun _ _ ↦ PMF.pure true) (fun _ _ ↦ PMF.pure true)) = 10 := by
  let πBar := pairSeqPolicy (fun _ _ ↦ PMF.pure true) (fun _ _ ↦ PMF.pure true)
  let π := composedJointPolicy πBar
  have hsum := summable_pow_mul_stageExpect erratumKernel (PMF.pure false) π
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun s a ↦ erratumGroupReward 1 s (a 1))
  rw [genRL2Objective_apply, discountedExpect_apply, hsum.tsum_eq_zero_add]
  have h0 : ((1 : ℝ) / 2) ^ 0 *
      stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 1 s (a 1)) 0 =
        0 := by
    rw [stageExpect_apply, Fintype.sum_bool]; simp [PMF.pure_apply, erratumGroupReward_one]
  rw [h0, zero_add]
  calc
    ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) *
        stageExpect erratumKernel (PMF.pure false) π (fun s a ↦ erratumGroupReward 1 s (a 1))
          (t + 1)
      = ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) * (10 : ℝ) := by
        refine tsum_congr fun t ↦ ?_
        congr 1
        rw [stageExpect_apply, Fintype.sum_bool]
        have hfalse : (stateDistAt erratumKernel (PMF.pure false) π (t + 1) false).toReal = 0 := by
          rw [erratum_stateDistAt_false,
            show (∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
              (π false a).toReal * (if a 0 then (0 : ℝ) else 1)) = 0 by
                simpa [π, πBar] using erratum_stay_prob_of_pure_zero true _ false,
            zero_pow (Nat.succ_ne_zero t)]
        have htrue : (stateDistAt erratumKernel (PMF.pure false) π (t + 1) true).toReal = 1 := by
          rw [erratum_stateDistAt_true, hfalse, sub_zero]
        rw [htrue, hfalse]
        simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        have h := sum_composedJointPolicy_mul_groupReward_eq πBar 1 (erratumGroupReward 1) true
        have hmarg : marginalGroupPolicy (prefixJointPMF πBar (1 : Fin 2).1 (1 : Fin 2).2.le)
            (πBar 1) true = PMF.pure true := by
          rw [marginalGroupPolicy_apply]
          change (prefixJointPMF πBar (1 : Fin 2).1 (1 : Fin 2).2.le true).bind
            (fun _ ↦ PMF.pure true) = PMF.pure true
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hmarg] at h
        simpa [π, Fintype.sum_bool, PMF.pure_apply, erratumGroupReward_one] using h
    _ = 10 := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma erratum_genRL2_zero_pair_move_hi :
    genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0)
        (pairSeqPolicy (fun _ _ ↦ PMF.pure true) (fun _ _ ↦ PMF.pure true)) = 0 := by
  let πBar := pairSeqPolicy (fun _ _ ↦ PMF.pure true) (fun _ _ ↦ PMF.pure true)
  rw [genRL2Objective_apply, discountedExpect_apply]
  refine (tsum_congr fun t ↦ ?_).trans tsum_zero
  have hstage : stageExpect erratumKernel (PMF.pure false) (composedJointPolicy πBar)
      (fun s a ↦ erratumGroupReward 0 s (a 0)) t = 0 := by
    rw [stageExpect_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hmul : ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
        (stateDistAt erratumKernel (PMF.pure false) (composedJointPolicy πBar) t s).toReal *
          (composedJointPolicy πBar s a).toReal * erratumGroupReward 0 s (a 0) =
        (stateDistAt erratumKernel (PMF.pure false) (composedJointPolicy πBar) t s).toReal *
          ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
            (composedJointPolicy πBar s a).toReal * (if a 0 then (0 : ℝ) else 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [erratumGroupReward_zero, mul_assoc]
    rw [hmul, show (∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
      (composedJointPolicy πBar s a).toReal * (if a 0 then (0 : ℝ) else 1)) = 0 by
        simpa [πBar] using erratum_stay_prob_of_pure_zero true _ s, mul_zero]
  rw [hstage, mul_zero]

/-- **Counterexample for literal Lemma 2 under action-dependent kernels**
(`Mainfile.tex:121, 159, 203–210`): under the action-dependent
kernel `erratumKernel`, `μ = PMF.pure false`, `γ = 1 / 2`, Assumptions 1 & 2, and identically zero
constraint cost, there exist group-`0` policies `π₀_stay` and `π₀_move` and corresponding
group-`1`-optimal responses `π₁_opt₁` and `π₁_opt₂` whose optimal subproblem-`1` values differ
(`0 ≠ 10`). -/
theorem counterexample_lemma2_action_dependent_kernel :
    SatisfiesRewardDecomposition erratumGlobalReward erratumGroupReward ∧
    ∃ (π₀_stay π₀_move : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
      (π₁_opt₁ π₁_opt₂ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1),
      (∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
            (pairSeqPolicy π₀_stay π₁) ≤
          genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
            (pairSeqPolicy π₀_stay π₁_opt₁)) ∧
      (∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
            (pairSeqPolicy π₀_move π₁) ≤
          genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
            (pairSeqPolicy π₀_move π₁_opt₂)) ∧
      genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          (pairSeqPolicy π₀_stay π₁_opt₁) = 0 ∧
      genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          (pairSeqPolicy π₀_move π₁_opt₂) = 10 ∧
      genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          (pairSeqPolicy π₀_stay π₁_opt₁) ≠
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          (pairSeqPolicy π₀_move π₁_opt₂) ∧
      occupancyExpect
        (discountedOccupancyPMF erratumKernel (PMF.pure false)
          (composedJointPolicy (pairSeqPolicy π₀_stay π₁_opt₁))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
        (composedJointPolicy (pairSeqPolicy π₀_stay π₁_opt₁)) (fun _ _ ↦ (0 : ℝ)) = 0 ∧
      occupancyExpect
        (discountedOccupancyPMF erratumKernel (PMF.pure false)
          (composedJointPolicy (pairSeqPolicy π₀_move π₁_opt₂))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
        (composedJointPolicy (pairSeqPolicy π₀_move π₁_opt₂)) (fun _ _ ↦ (0 : ℝ)) = 0 := by
  refine ⟨erratum_satisfiesRewardDecomposition,
    fun _ _ ↦ PMF.pure false, fun _ _ ↦ PMF.pure true,
    fun _ _ ↦ PMF.pure true, fun _ _ ↦ PMF.pure true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π₁; rw [erratum_genRL2_one_pair_stay, erratum_genRL2_one_pair_stay]
  · intro π₁; rw [erratum_genRL2_one_pair_move_hi]; exact erratum_genRL2_one_pair_move_le_ten π₁
  · exact erratum_genRL2_one_pair_stay _
  · exact erratum_genRL2_one_pair_move_hi
  · rw [erratum_genRL2_one_pair_stay, erratum_genRL2_one_pair_move_hi]; norm_num
  · simp [occupancyExpect_apply]
  · simp [occupancyExpect_apply]

/-- **Counterexample for literal Theorem 1 under action-dependent kernels**
(Optimality Preservation, `Mainfile.tex:121, 159, 203–210`): under the action-dependent kernel
`erratumKernel`, `μ = PMF.pure false`, and `γ = 1 / 2`:
1. **Forward direction fails**: there exists a sequential policy profile `πBar` that is optimal
   for subproblem `0` (against all sequential profiles `πBar'`) and optimal for subproblem `1`
   (against all `π₁'` with `πBar 0` fixed), yet strictly suboptimal for RL1 (`2 < 10`).
2. **Backward direction fails**: for every sequential policy profile `πBar` optimal for RL1 over
   sequential policies, `πBar 0` is strictly suboptimal for subproblem `0`. -/
theorem counterexample_theorem1_action_dependent_kernel :
    (∃ πBar : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m,
      (∀ πBar' : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m,
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0) πBar' ≤
          genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0) πBar) ∧
      (∀ π₁' : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
            (pairSeqPolicy (πBar 0) π₁') ≤
          genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1) πBar) ∧
      ∃ πBar' : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m,
        discountedExpect erratumKernel (PMF.pure false) (composedJointPolicy πBar) (1 / 2)
            erratumGlobalReward <
          discountedExpect erratumKernel (PMF.pure false) (composedJointPolicy πBar') (1 / 2)
            erratumGlobalReward) ∧
    (∀ πBar : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m,
      (∀ πBar' : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m,
        discountedExpect erratumKernel (PMF.pure false) (composedJointPolicy πBar') (1 / 2)
            erratumGlobalReward ≤
          discountedExpect erratumKernel (PMF.pure false) (composedJointPolicy πBar) (1 / 2)
            erratumGlobalReward) →
      ∃ π₀' : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0,
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0) πBar <
          genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0)
            (pairSeqPolicy π₀' (πBar 1))) := by
  let πBar_stay : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m :=
    pairSeqPolicy (fun _ _ ↦ PMF.pure false) (fun _ _ ↦ PMF.pure true)
  let πBar_move : ∀ m : Fin 2, SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) m :=
    pairSeqPolicy (fun _ _ ↦ PMF.pure true) (fun _ _ ↦ PMF.pure true)
  have hval_stay : discountedExpect erratumKernel (PMF.pure false)
      (composedJointPolicy πBar_stay) (1 / 2) erratumGlobalReward = 2 := by
    rw [lemma1_obj_decomposition_general erratumKernel (PMF.pure false)
        (composedJointPolicy πBar_stay) (by norm_num) (by norm_num)
        erratumGlobalReward erratumGroupReward erratum_satisfiesRewardDecomposition,
      Fin.sum_univ_two]
    change genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0)
          πBar_stay +
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          πBar_stay = 2
    rw [erratum_genRL2_zero_pair_stay, erratum_genRL2_one_pair_stay, add_zero]
  have hval_move : discountedExpect erratumKernel (PMF.pure false)
      (composedJointPolicy πBar_move) (1 / 2) erratumGlobalReward = 10 := by
    rw [lemma1_obj_decomposition_general erratumKernel (PMF.pure false)
        (composedJointPolicy πBar_move) (by norm_num) (by norm_num)
        erratumGlobalReward erratumGroupReward erratum_satisfiesRewardDecomposition,
      Fin.sum_univ_two]
    change genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0 (erratumGroupReward 0)
          πBar_move +
        genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 1 (erratumGroupReward 1)
          πBar_move = 10
    rw [erratum_genRL2_zero_pair_move_hi, erratum_genRL2_one_pair_move_hi, zero_add]
  constructor
  · refine ⟨πBar_stay, ?_, ?_, ⟨πBar_move, by rw [hval_stay, hval_move]; norm_num⟩⟩
    · intro πBar'
      rw [erratum_genRL2_zero_pair_stay, genRL2Objective_apply]
      exact erratum_discountedExpect_zero_le_two (composedJointPolicy πBar')
    · intro π₁'
      have h0 : πBar_stay 0 = fun _ _ ↦ PMF.pure false := rfl
      rw [h0, erratum_genRL2_one_pair_stay, erratum_genRL2_one_pair_stay]
  · intro πBar hopt
    refine ⟨fun _ _ ↦ PMF.pure false, ?_⟩
    rw [erratum_genRL2_zero_pair_stay]
    by_contra hge; push Not at hge
    let π := composedJointPolicy πBar
    let p : ℝ := ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
      (π false a).toReal * (if a 0 then (0 : ℝ) else 1)
    have hsum := summable_pow_mul_stageExpect erratumKernel (PMF.pure false) π
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun s a ↦ erratumGroupReward 0 s (a 0))
    have hdecomp : genRL2Objective erratumKernel (PMF.pure false) (1 / 2) 0
        (erratumGroupReward 0) πBar ≤ p + 1 := by
      rw [genRL2Objective_apply, discountedExpect_apply, hsum.tsum_eq_zero_add]
      have h0 : ((1 : ℝ) / 2) ^ 0 *
          stageExpect erratumKernel (PMF.pure false) π
            (fun s a ↦ erratumGroupReward 0 s (a 0)) 0 = p := by
        rw [pow_zero, one_mul, stageExpect_apply, Fintype.sum_bool]
        simp [p, PMF.pure_apply, erratumGroupReward_zero]
      rw [h0]
      have htail : (∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) *
          stageExpect erratumKernel (PMF.pure false) π
            (fun s a ↦ erratumGroupReward 0 s (a 0)) (t + 1)) ≤ 1 := by
        calc
          ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) *
              stageExpect erratumKernel (PMF.pure false) π
                (fun s a ↦ erratumGroupReward 0 s (a 0)) (t + 1)
            ≤ ∑' t : ℕ, ((1 : ℝ) / 2) ^ (t + 1) := by
              refine Summable.tsum_le_tsum (fun t ↦ ?_) (hsum.comp_injective Nat.succ_injective)
                ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective Nat.succ_injective)
              simpa only [mul_one] using mul_le_mul_of_nonneg_left
                (erratum_stageExpect_zero_le_one π (t + 1)) (pow_nonneg (by norm_num) (t + 1))
          _ = 1 := tsum_half_pow_succ
      linarith
    have hp_eq : p = 1 := le_antisymm (sum_fullAction_bool_stay_le_one π false) (by linarith)
    have hrl1_le : discountedExpect erratumKernel (PMF.pure false) π (1 / 2)
        erratumGlobalReward ≤ 2 := by
      rw [lemma1_obj_decomposition_general erratumKernel (PMF.pure false) π
          (by norm_num) (by norm_num) erratumGlobalReward erratumGroupReward
          erratum_satisfiesRewardDecomposition, Fin.sum_univ_two,
        erratum_discountedExpect_one_eq_zero_of_stay_one π hp_eq, add_zero]
      exact erratum_discountedExpect_zero_le_two π
    have hrl1_ge : 10 ≤ discountedExpect erratumKernel (PMF.pure false) π (1 / 2)
        erratumGlobalReward := by rw [← hval_move]; exact hopt πBar_move
    linarith

end ErratumCounterexamples

/-! ### 4. Concrete Coexisting TN-NTN Benchmark System and Joint Non-Vacuity Witness -/

section BenchmarkWitness

/-- Concrete two-BS coexisting TN-NTN downlink OFDM system: BS `0` is a terrestrial base station
(`.tbs`), BS `1` is a non-terrestrial base station (`.ntbs`), `users n = {n}`,
`subchannels _ = Finset.univ`, `W = 1`, `N₀ = 1`, `p_max = 2`, and `η_k = 1 / 2`. -/
def benchmarkTNNTNSystem : DownlinkSystem (Fin 2) (Fin 2) (Fin 2) where
  platform n := if n = 0 then .tbs else .ntbs
  users n := {n}
  subchannels _ := Finset.univ
  bandwidth := 1
  noiseDensity := 1
  maxPower := 2
  qosThreshold _ := 1 / 2
  bandwidth_pos := by norm_num
  noiseDensity_pos := by norm_num
  maxPower_pos := by norm_num
  qosThreshold_nonneg _ := by norm_num
  users_disjoint _ _ hne := Finset.disjoint_singleton.mpr hne

/-- Two-group SRB decomposition of `benchmarkTNNTNSystem` with `srb _ m = {m}` and `srbSize = 1`.
-/
def benchmarkSRBDecomposition : SRBDecomposition benchmarkTNNTNSystem (Fin 2) where
  srb _ m := {m}
  srbSize := 1
  biUnion_srb _ := by ext f; simp [benchmarkTNNTNSystem]
  disjoint_srb _ _ _ _ hne := Finset.disjoint_singleton.mpr hne
  card_srb _ _ := Finset.card_singleton _

/-- Two distinct global channel states for `benchmarkTNNTNSystem`: state `0` has unit channel
coefficients `h = 1` (power gain `1`) and state `1` has channel coefficients `h = 2` (power gain
`4`). -/
def benchmarkChannelState (s : Fin 2) : ChannelState (Fin 2) (Fin 2) (Fin 2) where
  channelCoeff _ _ _ := if s = 0 then (1 : ℂ) else (2 : ℂ)
  pathloss _ _ := 1

/-- Reference decomposed SRB action on `benchmarkSRBDecomposition`: group `m` assigns subchannel
`m` at BS `m` to user `m` and deactivates subchannel `m` at the other BS. -/
def benchmarkDecomposedAction : DecomposedSRBAction benchmarkSRBDecomposition :=
  fun m n _ ↦ if h : n = m then some ⟨m, by simp [benchmarkTNNTNSystem, h]⟩ else none

/-- Users served by BS `n` in `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_users (n : Fin 2) : benchmarkTNNTNSystem.users n = {n} := by rfl

/-- Subchannels available at BS `n` in `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_subchannels (n : Fin 2) :
    benchmarkTNNTNSystem.subchannels n = Finset.univ := by rfl

/-- Maximum transmit power of `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_maxPower : benchmarkTNNTNSystem.maxPower = 2 := by rfl

/-- QoS rate threshold of `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_qosThreshold (k : Fin 2) :
    benchmarkTNNTNSystem.qosThreshold k = 1 / 2 := by rfl

/-- Subchannel bandwidth of `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_bandwidth : benchmarkTNNTNSystem.bandwidth = 1 := by rfl

/-- Total user cardinality of `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_allUsers_card : benchmarkTNNTNSystem.allUsers.card = 2 := by
  rw [DownlinkSystem.card_allUsers_eq_sum, Fin.sum_univ_two]
  simp [benchmarkTNNTNSystem]

/-- Noise power `W * N₀` of `benchmarkTNNTNSystem`. -/
theorem benchmarkTNNTNSystem_noisePower : benchmarkTNNTNSystem.noisePower = 1 := by
  rw [DownlinkSystem.noisePower_def]; change (1 : ℝ) * 1 = 1; norm_num

/-- SRB partition of `benchmarkSRBDecomposition`. -/
theorem benchmarkSRBDecomposition_srb (n m : Fin 2) :
    benchmarkSRBDecomposition.srb n m = {m} := by rfl

/-- Self-BS assignment of `benchmarkDecomposedAction`. -/
theorem benchmarkDecomposedAction_self (m : Fin 2)
    (hf : m ∈ benchmarkSRBDecomposition.srb m m) :
    benchmarkDecomposedAction m m ⟨m, hf⟩ =
      some ⟨m, by rw [benchmarkTNNTNSystem_users]; exact Finset.mem_singleton_self m⟩ := by
  simp [benchmarkDecomposedAction]

/-- Cross-BS deactivation of `benchmarkDecomposedAction`. -/
theorem benchmarkDecomposedAction_ne {m n : Fin 2} (hne : n ≠ m)
    (hf : m ∈ benchmarkSRBDecomposition.srb n m) :
    benchmarkDecomposedAction m n ⟨m, hf⟩ = none := by
  simp [benchmarkDecomposedAction, hne]

/-- Non-trivial two-state exogenous CSI Markov transition kernel (uniform mixing over `Fin 2`). -/
def benchmarkEnvKernel : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private def benchmarkBothGroupAction (m : Fin 2) : GroupSRBAction benchmarkSRBDecomposition m :=
  fun n _ ↦ some ⟨n, by simp [benchmarkTNNTNSystem]⟩

private def benchmarkOptAction (s : Fin 2) : DecomposedSRBAction benchmarkSRBDecomposition :=
  if s = 0 then benchmarkBothGroupAction else benchmarkDecomposedAction

private lemma prefixJointPMF_pure {S : Type*} {M : ℕ} {A : Fin M → Type*}
    (d : S → FullAction A) :
    ∀ (k : ℕ) (hk : k ≤ M) (s : S),
      prefixJointPMF (fun m s _ ↦ PMF.pure (d s m)) k hk s = PMF.pure (takePrefix hk (d s))
  | 0, _, s => by
      rw [prefixJointPMF_zero]; congr 1; funext i; exact Fin.elim0 i
  | k + 1, hk, s => by
      rw [prefixJointPMF_succ, prefixJointPMF_pure d k (Nat.le_of_succ_le hk) s,
        PMF.pure_bind, PMF.pure_map]
      congr 1; funext i
      by_cases h : i.1 < k
      · rw [snocPrefix_of_lt hk _ _ i h, takePrefix_apply, takePrefix_apply]; rfl
      · have hi : i = Fin.last k := Fin.ext (by
          simpa [Fin.val_last] using Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp h))
        subst hi; rw [snocPrefix_last, takePrefix_apply]; rfl

private lemma composedJointPolicy_pure {S : Type*} {M : ℕ} {A : Fin M → Type*}
    (d : S → FullAction A) :
    composedJointPolicy (fun m s _ ↦ PMF.pure (d s m)) = fun s ↦ PMF.pure (d s) := by
  funext s
  rw [composedJointPolicy_apply, prefixJointPMF_pure]
  congr 1; funext i; exact takePrefix_apply le_rfl (d s) i

private lemma benchmark_allUsers_card : benchmarkTNNTNSystem.allUsers.card = 2 :=
  benchmarkTNNTNSystem_allUsers_card

private lemma benchmark_gain (s : Fin 2) (k n f : Fin 2) :
    (benchmarkChannelState s).gain k n f = if s = 0 then (1 : ℝ) else 4 := by
  rw [ChannelState.gain_def]
  change ‖(if s = 0 then (1 : ℂ) else (2 : ℂ))‖ ^ 2 = _
  split_ifs <;> norm_num

private lemma benchmark_noisePower : benchmarkTNNTNSystem.noisePower = 1 :=
  benchmarkTNNTNSystem_noisePower

private lemma benchmark_srbPower_eval {m : Fin 2}
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) (n : Fin 2) :
    srbPower benchmarkSRBDecomposition a_m n n m =
      if (a_m n ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome then (1 : ℝ) else 0 := by
  have hm_mem : m ∈ benchmarkSRBDecomposition.srb n m := by simp [benchmarkSRBDecomposition]
  cases ha : a_m n ⟨m, hm_mem⟩ with
  | none =>
      have hact : activeSubchannels benchmarkSRBDecomposition a_m n = ∅ := by
        ext f
        simp only [mem_activeSubchannels_iff, Finset.notMem_empty, iff_false, not_exists]
        intro hf; obtain rfl := Finset.mem_singleton.mp hf; simp [ha]
      have hc : activeCount benchmarkSRBDecomposition a_m n = 0 := by
        rw [activeCount_def, hact, Finset.card_empty]
      simp [srbPower_def, hc]
  | some u =>
      have hu : u = ⟨n, by simp [benchmarkTNNTNSystem]⟩ :=
        Subtype.ext (Finset.mem_singleton.mp u.2)
      subst hu
      have hact : activeSubchannels benchmarkSRBDecomposition a_m n = {m} := by
        ext f; simp only [mem_activeSubchannels_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hf, _⟩; exact Finset.mem_singleton.mp hf
        · rintro rfl; exact ⟨hm_mem, by simp [ha]⟩
      have hc : activeCount benchmarkSRBDecomposition a_m n = 1 := by
        rw [activeCount_def, hact, Finset.card_singleton]
      have hassign : srbAssign benchmarkSRBDecomposition a_m n n m = 1 := by
        rw [srbAssign_def]
        have hn : n ∈ benchmarkTNNTNSystem.users n := by simp [benchmarkTNNTNSystem]
        simp [hm_mem, hn, ha]
      rw [srbPower_def]
      simp only [hc, one_ne_zero, ↓reduceIte, hassign, one_mul, Nat.cast_one, mul_one,
        Fintype.card_fin]
      change (2 : ℝ) / 2 = 1; norm_num

private lemma benchmark_rate_srb {m : Fin 2} (s : Fin 2)
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) (n : Fin 2) :
    achievableRate benchmarkTNNTNSystem (benchmarkChannelState s)
      (fun k' l f' ↦ srbPower benchmarkSRBDecomposition a_m k' l f') n n m =
    Real.logb 2 (1 +
      ((if s = 0 then (1 : ℝ) else 4) *
        (if (a_m n ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome then (1 : ℝ) else 0)) /
      ((if s = 0 then (1 : ℝ) else 4) *
        (if (a_m (1 - n) ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome then (1 : ℝ) else 0) +
        1)) := by
  rw [achievableRate_def, interBSInterference_def, benchmark_gain, benchmark_noisePower,
    benchmark_srbPower_eval]
  have herase : (Finset.univ : Finset (Fin 2)).erase n = {1 - n} := by fin_cases n <;> decide
  rw [herase, Finset.sum_singleton]
  have hsum_k : ∑ k' ∈ benchmarkTNNTNSystem.users (1 - n),
      (benchmarkChannelState s).gain n (1 - n) m *
        srbPower benchmarkSRBDecomposition a_m k' (1 - n) m =
      (benchmarkChannelState s).gain n (1 - n) m *
        srbPower benchmarkSRBDecomposition a_m (1 - n) (1 - n) m :=
    Finset.sum_singleton _ _
  rw [hsum_k, benchmark_gain, benchmark_srbPower_eval]
  change (1 : ℝ) * _ = _; rw [one_mul]

private lemma benchmark_onlyGroupReward_cases (m s : Fin 2)
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    let g : ℝ := if s = 0 then 1 else 4
    let b₀ : Bool := (a_m 0 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome
    let b₁ : Bool := (a_m 1 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome
    onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s) a_m =
      if b₀ ∧ b₁ then Real.logb 2 (1 + g / (g + 1))
      else if b₀ ∨ b₁ then (1 / 2) * Real.logb 2 (1 + g)
      else 0 := by
  dsimp only
  rw [onlyGroupReward_def, benchmark_allUsers_card, Fin.sum_univ_two]
  have hsrb : ∀ n : Fin 2, benchmarkSRBDecomposition.srb n m = {m} := fun _ ↦ rfl
  have husr : ∀ n : Fin 2, benchmarkTNNTNSystem.users n = {n} := fun _ ↦ rfl
  simp_rw [hsrb, husr, Finset.sum_singleton, benchmark_rate_srb]
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h10, h11]
  cases (a_m 0 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome <;>
    cases (a_m 1 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome <;>
    simp only [Bool.false_eq_true, and_self, and_false, or_self, or_false, false_or, and_true,
      ↓reduceIte, mul_zero, mul_one, zero_div, add_zero, zero_add, div_one, Real.logb_one] <;>
    ring

private lemma benchmark_onlyGroupReward_le_opt (m s : Fin 2)
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s) a_m ≤
      onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s)
        (benchmarkOptAction s m) := by
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · have hval := benchmark_onlyGroupReward_cases m 0 a_m
    have hopt := benchmark_onlyGroupReward_cases m 0 (benchmarkOptAction 0 m)
    have hb0 : (benchmarkOptAction 0 m 0 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome =
        true := by simp [benchmarkOptAction, benchmarkBothGroupAction]
    have hb1 : (benchmarkOptAction 0 m 1 ⟨m, by simp [benchmarkSRBDecomposition]⟩).isSome =
        true := by simp [benchmarkOptAction, benchmarkBothGroupAction]
    simp only [↓reduceIte, hb0, hb1, and_self] at hval hopt
    rw [hval, hopt]
    have hsq : Real.logb 2 ((3 / 2 : ℝ) ^ 2) = 2 * Real.logb 2 (3 / 2) := by
      rw [Real.logb_pow]; norm_num
    have hlog_ge_half : (1 / 2 : ℝ) * Real.logb 2 (1 + 1) ≤ Real.logb 2 (1 + 1 / (1 + 1)) := by
      have h : Real.logb 2 2 ≤ 2 * Real.logb 2 (3 / 2) := by
        rw [← hsq]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) + 1 / (1 + 1) = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + 1 / (1 + 1)) :=
      Real.logb_nonneg (by norm_num) (by norm_num)
    split_ifs <;> linarith
  · have hval := benchmark_onlyGroupReward_cases m 1 a_m
    have hopt := benchmark_onlyGroupReward_cases m 1 (benchmarkOptAction 1 m)
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    have hopt_eq : onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState 1)
        (benchmarkOptAction 1 m) = (1 / 2) * Real.logb 2 (1 + 4) := by
      rcases hm with rfl | rfl <;>
        simpa [hne, benchmarkOptAction, benchmarkDecomposedAction] using hopt
    simp only [hne, ↓reduceIte] at hval
    rw [hval, hopt_eq]
    have hsq : Real.logb 2 ((9 / 5 : ℝ) ^ 2) = 2 * Real.logb 2 (9 / 5) := by
      rw [Real.logb_pow]; norm_num
    have hlog_le : Real.logb 2 (1 + 4 / (4 + 1)) ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + 4) := by
      have h : 2 * Real.logb 2 (9 / 5) ≤ Real.logb 2 5 := by
        rw [← hsq]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) + 4 / (4 + 1) = 9 / 5 by norm_num, show (1 : ℝ) + 4 = 5 by norm_num]
      linarith
    have hlog_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + 4) :=
      mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
    split_ifs <;> linarith

private lemma benchmark_globalReward_decomposed_pos (s : Fin 2) :
    0 < globalReward benchmarkSRBDecomposition (benchmarkChannelState s)
          benchmarkDecomposedAction := by
  rw [claim1_reward_decomposition, Fin.sum_univ_two]
  have h0 : onlyGroupReward benchmarkSRBDecomposition 0 (benchmarkChannelState s)
      (benchmarkDecomposedAction 0) = (1 / 2) * Real.logb 2 (1 + if s = 0 then 1 else 4) := by
    simpa [benchmarkDecomposedAction] using
      benchmark_onlyGroupReward_cases 0 s (benchmarkDecomposedAction 0)
  have h1 : onlyGroupReward benchmarkSRBDecomposition 1 (benchmarkChannelState s)
      (benchmarkDecomposedAction 1) = (1 / 2) * Real.logb 2 (1 + if s = 0 then 1 else 4) := by
    simpa [benchmarkDecomposedAction] using
      benchmark_onlyGroupReward_cases 1 s (benchmarkDecomposedAction 1)
  rw [h0, h1]
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · simp only [↓reduceIte]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [show (1 : ℝ) + 4 = 5 by norm_num]
    have hpos : 0 < Real.logb 2 5 := Real.logb_pos (by norm_num) (by norm_num)
    linarith

private lemma benchmark_decomposedAction_qos (s n : Fin 2) :
    qosCost benchmarkSRBDecomposition (benchmarkChannelState s) benchmarkDecomposedAction n n =
      0 := by
  rw [qosCost_eq_zero_iff, userTotalRate_def]
  change (1 / 2 : ℝ) ≤ ∑ f ∈ (Finset.univ : Finset (Fin 2)),
    achievableRate benchmarkTNNTNSystem (benchmarkChannelState s)
      (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) n n f
  have hge : achievableRate benchmarkTNNTNSystem (benchmarkChannelState s)
      (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) n n n ≤
      ∑ f ∈ (Finset.univ : Finset (Fin 2)),
        achievableRate benchmarkTNNTNSystem (benchmarkChannelState s)
          (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) n n f :=
    Finset.single_le_sum
      (fun f _ ↦ achievableRate_nonneg benchmarkTNNTNSystem (benchmarkChannelState s)
        (fun k' l f' ↦ by
          rw [inducedPower_def]
          exact Finset.sum_nonneg fun m _ ↦
            srbPower_nonneg benchmarkSRBDecomposition (benchmarkDecomposedAction m) k' l f') n n f)
      (Finset.mem_univ n)
  have hmem : n ∈ benchmarkSRBDecomposition.srb n n := by simp [benchmarkSRBDecomposition]
  have hrate_eq : achievableRate benchmarkTNNTNSystem (benchmarkChannelState s)
      (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) n n n =
      Real.logb 2 (1 + if s = 0 then (1 : ℝ) else 4) := by
    rw [achievableRate_srb_eq_of_mem_srb benchmarkSRBDecomposition _ _ hmem n,
      benchmark_rate_srb]
    have hself : (benchmarkDecomposedAction n n ⟨n, hmem⟩).isSome = true := by
      simp [benchmarkDecomposedAction]
    have hother : (benchmarkDecomposedAction n (1 - n)
        ⟨n, by simp [benchmarkSRBDecomposition]⟩).isSome = false := by
      fin_cases n <;> simp [benchmarkDecomposedAction]
    simp [hself, hother]
  have hlog : (1 / 2 : ℝ) ≤ Real.logb 2 (1 + if s = 0 then (1 : ℝ) else 4) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (1 + if s = 0 then (1 : ℝ) else 4) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
      split_ifs <;> norm_num
    linarith
  linarith

private lemma benchmark_optAction_qos (s n : Fin 2) :
    qosCost benchmarkSRBDecomposition (benchmarkChannelState s) (benchmarkOptAction s) n n = 0 := by
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · rw [qosCost_eq_zero_iff, userTotalRate_def]
    change (1 / 2 : ℝ) ≤ ∑ f ∈ (Finset.univ : Finset (Fin 2)),
      achievableRate benchmarkTNNTNSystem (benchmarkChannelState 0)
        (inducedPower benchmarkSRBDecomposition (benchmarkOptAction 0)) n n f
    have hrate : ∀ f : Fin 2,
        achievableRate benchmarkTNNTNSystem (benchmarkChannelState 0)
          (inducedPower benchmarkSRBDecomposition (benchmarkOptAction 0)) n n f =
        Real.logb 2 (3 / 2) := fun f ↦ by
      have hmem : f ∈ benchmarkSRBDecomposition.srb n f := by simp [benchmarkSRBDecomposition]
      rw [achievableRate_srb_eq_of_mem_srb benchmarkSRBDecomposition _ _ hmem n,
        benchmark_rate_srb]
      simp only [↓reduceIte, benchmarkOptAction, benchmarkBothGroupAction, Option.isSome_some]
      norm_num
    simp_rw [hrate, Fin.sum_univ_two]
    have hsq : Real.logb 2 ((3 / 2 : ℝ) ^ 2) = 2 * Real.logb 2 (3 / 2) := by
      rw [Real.logb_pow]; norm_num
    have hle : Real.logb 2 2 ≤ 2 * Real.logb 2 (3 / 2) := by
      rw [← hsq]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one (by norm_num)] at hle
    linarith
  · simpa [benchmarkOptAction] using benchmark_decomposedAction_qos 1 n

/-- Joint non-vacuity witness on the coexisting two-BS TN-NTN benchmark system establishing
simultaneously:
1. Coexisting TBS (`0`) and NTBS (`1`) platforms,
2. Stepwise `IsFeasibleP1` in both channel states for `benchmarkDecomposedAction`,
3. Strictly positive `globalReward` in both channel states,
4. Claim 1 additive reward decomposition across all states and actions,
5. Exact action-space dimensionality reduction (`|GlobalAction| = 16`, `|GroupSRBAction 0| = 4`),
6. Existence of a BS-factored sequential policy profile attaining per-group RL2 optimality and
   global RL1 optimality (both BS-factored and unrestricted) under `benchmarkEnvKernel` and
   `γ = 1 / 2`, with strictly positive RL1 objective and zero occupancy QoS cost for every user. -/
theorem exists_coexisting_tn_ntn_witness :
    benchmarkTNNTNSystem.platform 0 = .tbs ∧
    benchmarkTNNTNSystem.platform 1 = .ntbs ∧
    (∀ s : Fin 2,
      IsFeasibleP1 benchmarkTNNTNSystem (benchmarkChannelState s)
        (inducedAssign benchmarkSRBDecomposition benchmarkDecomposedAction)
        (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction)) ∧
    (∀ s : Fin 2,
      0 < globalReward benchmarkSRBDecomposition (benchmarkChannelState s)
            benchmarkDecomposedAction) ∧
    (∀ s : Fin 2, ∀ a : DecomposedSRBAction benchmarkSRBDecomposition,
      globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a =
        ∑ m : Fin 2,
          onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s) (a m)) ∧
    (Fintype.card (GlobalAction benchmarkTNNTNSystem) = 16 ∧
      Fintype.card (GroupSRBAction benchmarkSRBDecomposition 0) = 4) ∧
    ∃ π_agent : ∀ (n : Fin 2) (m : Fin 2),
        LocalSeqAgentPolicy (Fin 2) (LocalSRBAction benchmarkSRBDecomposition) n m,
      (∀ m : Fin 2,
        IsOptimalRL2 benchmarkEnvKernel (benchmarkEnvKernel 0) (1 / 2) m
          (fun s a_m ↦ onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s) a_m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      IsOptimalRL1BSFactored benchmarkEnvKernel (benchmarkEnvKernel 0) (1 / 2)
        (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
        (fun n ↦ composedJointPolicy (π_agent n)) ∧
      IsOptimalRL1All benchmarkEnvKernel (benchmarkEnvKernel 0) (1 / 2)
        (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      0 < rl1Objective benchmarkEnvKernel (benchmarkEnvKernel 0) (1 / 2)
            (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
            (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      (∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
        occupancyExpect
          (discountedOccupancyPMF (exoKernel benchmarkEnvKernel) (benchmarkEnvKernel 0)
            (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
          (fun s a ↦ qosCost benchmarkSRBDecomposition (benchmarkChannelState s) a k n) = 0) := by
  have hplat0 : benchmarkTNNTNSystem.platform 0 = .tbs := rfl
  have hplat1 : benchmarkTNNTNSystem.platform 1 = .ntbs := rfl
  have hfeas : ∀ s : Fin 2,
      IsFeasibleP1 benchmarkTNNTNSystem (benchmarkChannelState s)
        (inducedAssign benchmarkSRBDecomposition benchmarkDecomposedAction)
        (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) := fun s ↦ by
    rw [isFeasibleP1_induced_iff_qosCost_eq_zero]
    intro n k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact benchmark_decomposedAction_qos s k
  have hcard : Fintype.card (GlobalAction benchmarkTNNTNSystem) = 16 ∧
      Fintype.card (GroupSRBAction benchmarkSRBDecomposition 0) = 4 := by
    rw [card_globalAction, card_groupSRBAction]
    simp [benchmarkTNNTNSystem, benchmarkSRBDecomposition]
  let μ₀ : PMF (Fin 2) := benchmarkEnvKernel 0
  let π_agent : ∀ (n : Fin 2) (m : Fin 2),
      LocalSeqAgentPolicy (Fin 2) (LocalSRBAction benchmarkSRBDecomposition) n m :=
    fun n m s _ ↦ PMF.pure (benchmarkOptAction s m n)
  have hcomp_pure : composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) =
      fun s ↦ PMF.pure (benchmarkOptAction s) := by
    rw [composedJointPolicy_factoredGroupPolicy_eq_bsFactored]
    funext s
    have hloc : ∀ n : Fin 2, composedJointPolicy (π_agent n) s =
        PMF.pure (fun m ↦ benchmarkOptAction s m n) := fun n ↦
      congr_fun (composedJointPolicy_pure (fun s m ↦ benchmarkOptAction s m n)) s
    rw [bsFactoredJointPolicy_def]
    simp_rw [hloc, prodPMF_pure, PMF.pure_map]
  have hmax_global : ∀ (s : Fin 2) (a : DecomposedSRBAction benchmarkSRBDecomposition),
      globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a ≤
        globalReward benchmarkSRBDecomposition (benchmarkChannelState s)
          (benchmarkOptAction s) := by
    intro s a
    rw [claim1_reward_decomposition, claim1_reward_decomposition]
    exact Finset.sum_le_sum fun m _ ↦ benchmark_onlyGroupReward_le_opt m s (a m)
  have hopt_all : IsOptimalRL1All benchmarkEnvKernel μ₀ (1 / 2)
      (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
      (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) := by
    rw [hcomp_pure]
    exact isOptimalRL1All_pure_of_forall_max benchmarkEnvKernel μ₀
      (by norm_num) (by norm_num) _ benchmarkOptAction hmax_global
  have hopt_bs : IsOptimalRL1BSFactored benchmarkEnvKernel μ₀ (1 / 2)
      (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
      (fun n ↦ composedJointPolicy (π_agent n)) := by
    rw [isOptimalRL1BSFactored_iff]
    intro π_bs'
    rw [← composedJointPolicy_factoredGroupPolicy_eq_bsFactored]
    exact (isOptimalRL1All_iff.mp hopt_all) (bsFactoredJointPolicy π_bs')
  have hopt_rl2 : ∀ m : Fin 2,
      IsOptimalRL2 benchmarkEnvKernel μ₀ (1 / 2) m
        (fun s a_m ↦ onlyGroupReward benchmarkSRBDecomposition m (benchmarkChannelState s) a_m)
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
        (factoredGroupPolicy (fun n ↦ π_agent n m)) :=
    (tnNtn_theorem1_optimality_preservation_bsFactored benchmarkSRBDecomposition
      benchmarkChannelState benchmarkEnvKernel μ₀ (by norm_num) (by norm_num) π_agent).mpr hopt_bs
  have hobj_pos :
      0 < rl1Objective benchmarkEnvKernel μ₀ (1 / 2)
            (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
            (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) := by
    rw [hcomp_pure, rl1Objective_apply, discountedExpect_apply]
    have hsum := summable_pow_mul_stageExpect (exoKernel benchmarkEnvKernel) μ₀
      (fun s ↦ PMF.pure (benchmarkOptAction s))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a)
    have hstage_pos : ∀ t : ℕ, 0 < stageExpect (exoKernel benchmarkEnvKernel) μ₀
        (fun s ↦ PMF.pure (benchmarkOptAction s))
        (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a) t := by
      intro t
      rw [stageExpect_apply]
      have hterm_nonneg : ∀ s : Fin 2, 0 ≤ ∑ a : DecomposedSRBAction benchmarkSRBDecomposition,
          (stateDistAt (exoKernel benchmarkEnvKernel) μ₀
            (fun s ↦ PMF.pure (benchmarkOptAction s)) t s).toReal *
            (PMF.pure (benchmarkOptAction s) a).toReal *
            globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a := fun s ↦ by
        rw [Finset.sum_eq_single (benchmarkOptAction s)]
        · simp only [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
          exact mul_nonneg ENNReal.toReal_nonneg
            ((benchmark_globalReward_decomposed_pos s).le.trans (hmax_global s _))
        · intro a _ hne; simp [PMF.pure_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hpos_s : ∃ s : Fin 2, 0 < (stateDistAt (exoKernel benchmarkEnvKernel) μ₀
          (fun s ↦ PMF.pure (benchmarkOptAction s)) t s).toReal := by
        by_contra hall; push Not at hall
        have hzero : ∑ s : Fin 2, (stateDistAt (exoKernel benchmarkEnvKernel) μ₀
            (fun s ↦ PMF.pure (benchmarkOptAction s)) t s).toReal = 0 :=
          Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s) ENNReal.toReal_nonneg
        linarith [PMF.sum_toReal_eq_one (stateDistAt (exoKernel benchmarkEnvKernel) μ₀
          (fun s ↦ PMF.pure (benchmarkOptAction s)) t)]
      rcases hpos_s with ⟨s₀, hs₀⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ hterm_nonneg s)
        (Finset.mem_univ s₀))
      rw [Finset.sum_eq_single (benchmarkOptAction s₀)]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
        exact mul_pos hs₀ (lt_of_lt_of_le (benchmark_globalReward_decomposed_pos s₀)
          (hmax_global s₀ _))
      · intro a _ hne; simp [PMF.pure_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h0_pos : 0 < ((1 : ℝ) / 2) ^ 0 * stageExpect (exoKernel benchmarkEnvKernel) μ₀
        (fun s ↦ PMF.pure (benchmarkOptAction s))
        (fun s a ↦ globalReward benchmarkSRBDecomposition (benchmarkChannelState s) a) 0 :=
      mul_pos (by norm_num) (hstage_pos 0)
    exact lt_of_lt_of_le h0_pos
      (hsum.le_tsum 0 fun t _ ↦ mul_nonneg (pow_nonneg (by norm_num) t) (hstage_pos t).le)
  have hqos_zero : ∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
      occupancyExpect
        (discountedOccupancyPMF (exoKernel benchmarkEnvKernel) μ₀
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
        (fun s a ↦ qosCost benchmarkSRBDecomposition (benchmarkChannelState s) a k n) = 0 := by
    intro n k hk
    rcases Finset.mem_singleton.mp hk with rfl
    rw [occupancyExpect_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hcomp_pure, Finset.sum_eq_single (benchmarkOptAction s)]
    · simp [benchmark_optAction_qos s k]
    · intro a _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact ⟨hplat0, hplat1, hfeas, benchmark_globalReward_decomposed_pos,
    fun s a ↦ claim1_reward_decomposition benchmarkSRBDecomposition (benchmarkChannelState s) a,
    hcard, ⟨π_agent, hopt_rl2, hopt_bs, hopt_all, hobj_pos, hqos_zero⟩⟩

end BenchmarkWitness

end Papers.arxiv_2601_13883
