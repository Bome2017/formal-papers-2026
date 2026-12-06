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

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Papers.arxiv_2601_13883.OccupancyAndLagrangian

/-!
# Sequential Decomposition, Exogenous CSI Dynamics, and Optimality Preservation

Formalization of the sequential Markov-game decomposition, BS-factored policies (Sections II-B
and III-A, Figure 2), Assumption 2, Lemma 1, Lemma 2, Theorem 1
(Optimality Preservation), and the exogenous CSI per-step reduction (Section III-C1) of
Cuong Le, Thang X. Vu, Stefano Andrenacci, and Symeon Chatzinotas, *"Constrained MARL for
Coexisting TN-NTN Resource Allocation: Scalability and Flexibility"* (`arXiv:2601.13883v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All probabilistic and MDP objects use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`PMF`, `ProbabilityTheory.prodPMF`, `ProbabilityTheory.optValue`,
`ProbabilityTheory.policyOccupancyFlow`, and `ProbabilityTheory.bellman_strong_lp_duality`.

## Main declarations

- `prodPMF_pure`: point-mass specialization of `ProbabilityTheory.prodPMF`.
- `PrefixAction`, `FullAction`, `takePrefix`, `dropLastPrefix`, `snocPrefix`, `SeqGroupPolicy`,
  `prefixJointPMF`, `composedJointPolicy`, `marginalGroupPolicy`,
  `map_takePrefix_composedJointPolicy`, `map_eval_composedJointPolicy`, `groupStageReward`,
  `groupStageReward_eq_marginal`, `sum_composedJointPolicy_mul_groupReward_eq`.
- `BSAction`, `BSFactoredRL1Policy`, `bsFactoredJointPolicy`, `toReal_bsFactoredJointPolicy_apply`,
  `LocalSeqAgentPolicy`, `factoredGroupPolicy`,
  `composedJointPolicy_factoredGroupPolicy_eq_bsFactored`.
- `SatisfiesRewardDecomposition`, `lemma1_obj_decomposition_general`, `exoKernel`,
  `exoStateDistAt`, `stateDistAt_exoKernel_eq`, `rl1Objective`, `rl2Objective`,
  `rl2Objective_eq_tsum_groupStageReward`, `lemma1_obj_decomposition`.
- `rl2OptimalValue`, `rl2OptimalValue_eq_tsum_max`, `rl2Objective_le_rl2OptimalValue`,
  `exists_optimal_seqGroupPolicy`, `IsOptimalRL2`, `IsOptimalRL1Seq`, `IsOptimalRL1All`,
  `IsOptimalRL1BSFactored`, `lemma2_invariant_optimal_value`,
  `lemma2_optimal_value_unique_across_prefixes`, `theorem1_optimality_preservation`,
  `theorem1_optimality_preservation_all_policies`, `theorem1_optimality_preservation_bsFactored`,
  `theorem1_optimality_preservation_bsFactored_all_policies`, `IsConstrainedOptimalRL1All`,
  `theorem1_constrained_of_feasible`.

## Formalization Notes

See `README.md#formalization-notes`:
1. **Exogenous state transitions**: Lemma 2 and Theorem 1 (Section III-B,
   `Mainfile.tex:121, 159, 203–210`) require action-independent (exogenous) state transitions
   `P(s, a) = P_env(s)` (Section III-C1, `Mainfile.tex:237`); counterexamples for general
   action-dependent kernels are proved in `Papers/arxiv_2601_13883/EndToEndWitness.lean`.
2. **Unconstrained Section III-B predicates**: `IsOptimalRL2`, `IsOptimalRL1Seq`,
   `IsOptimalRL1All`, and `IsOptimalRL1BSFactored` are formalized unconstrained, matching
   `Mainfile.tex:189, 235` (where the Section III-B derivation omits QoS constraints) rather than
   enforcing coupled constraint (8) (`Mainfile.tex:170–174, 209`), which breaks Lemma 2 and
   Theorem 1 even under exogenous transitions (proved in `ContinuousChannelWitness.lean`); QoS
   constraints are handled via Lagrangian relaxation in `OccupancyAndLagrangian.lean`, and
   `theorem1_constrained_of_feasible` below shows that any feasible unconstrained optimum remains
   constrained-optimal.
3. **Stationary state-conditioned policies and general state spaces**: Policies match the formal
   state-conditioned equations (`Mainfile.tex:127, 169, 207–209`), and this module uses
   `[Fintype S]` via `PaperLib.Probability.Decision.MarkovDecisionProcess`; the general
   measurable-state extension (covering continuous complex channel states `ChannelState`) is
   proved in `Papers/arxiv_2601_13883/ContinuousStateMDP.lean`.
-/

public section
noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_13883

/-! ### 1. Product PMF Deterministic Helper -/

section ProductPMFHelper

/-- The product of point-mass PMFs `PMF.pure (a₀ i)` equals the joint point mass `PMF.pure a₀`. -/
theorem prodPMF_pure {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (a₀ : ∀ i, α i) :
    ProbabilityTheory.prodPMF (fun i ↦ PMF.pure (a₀ i)) = PMF.pure a₀ := by
  classical
  ext a
  rw [ProbabilityTheory.prodPMF_apply, PMF.pure_apply]
  by_cases h : a = a₀
  · subst h; simp [PMF.pure_apply]
  · simp only [h, ↓reduceIte]
    have hne : ∃ i, a i ≠ a₀ i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private lemma sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hmap : ∀ b : β, ((p.map f) b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    · intro a _; split_ifs
      · exact PMF.apply_ne_top p a
      · simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (f a)) hmem

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end ProductPMFHelper

/-! ### 2. Dependent Sequential Action Spaces and Sequential Group Policies -/

section SequentialPolicies

variable {S : Type*} {M : ℕ} {A : Fin M → Type*}

/-- Joint action prefix of the first `k` agent groups (`k ≤ M`). -/
abbrev PrefixAction (A : Fin M → Type*) {k : ℕ} (hk : k ≤ M) : Type _ :=
  ∀ i : Fin k, A (Fin.castLE hk i)

/-- Full joint action across all `M` agent groups. -/
abbrev FullAction (A : Fin M → Type*) : Type _ :=
  ∀ m : Fin M, A m

/-- Restrict a full joint action to its prefix of length `k ≤ M`. -/
def takePrefix {k : ℕ} (hk : k ≤ M) (a : FullAction A) : PrefixAction A hk :=
  fun i ↦ a (Fin.castLE hk i)

/-- Coordinate evaluation of `takePrefix`. -/
@[simp]
theorem takePrefix_apply {k : ℕ} (hk : k ≤ M) (a : FullAction A) (i : Fin k) :
    takePrefix hk a i = a (Fin.castLE hk i) := by rfl

/-- Drop the last coordinate from a length-`k + 1` prefix action. -/
def dropLastPrefix {k : ℕ} (hk : k + 1 ≤ M) (a : PrefixAction A hk) :
    PrefixAction A (Nat.le_of_succ_le hk) :=
  fun i ↦ a (Fin.castSucc i)

/-- Coordinate evaluation of `dropLastPrefix`. -/
@[simp]
theorem dropLastPrefix_apply {k : ℕ} (hk : k + 1 ≤ M) (a : PrefixAction A hk) (i : Fin k) :
    dropLastPrefix hk a i = a (Fin.castSucc i) := by rfl

/-- Append group `k`'s action `a_k` to a prefix action `a_prev` of the first `k` groups. -/
def snocPrefix {k : ℕ} (hk : k + 1 ≤ M) (a_prev : PrefixAction A (Nat.le_of_succ_le hk))
    (a_k : A ⟨k, hk⟩) : PrefixAction A hk :=
  fun i ↦
    if h : i.1 < k then a_prev ⟨i.1, h⟩
    else cast (congrArg A (Fin.ext (show k = i.1 by omega))) a_k

/-- Evaluation of `snocPrefix` at any index strictly less than `k`. -/
@[simp]
theorem snocPrefix_of_lt {k : ℕ} (hk : k + 1 ≤ M) (a_prev : PrefixAction A (Nat.le_of_succ_le hk))
    (a_k : A ⟨k, hk⟩) (i : Fin (k + 1)) (h : i.1 < k) :
    snocPrefix hk a_prev a_k i = a_prev ⟨i.1, h⟩ := by
  change (if h' : i.1 < k then a_prev ⟨i.1, h'⟩ else _) = a_prev ⟨i.1, h⟩; simp [h]

/-- Evaluation of `snocPrefix` at `Fin.castSucc i`. -/
theorem snocPrefix_castSucc {k : ℕ} (hk : k + 1 ≤ M)
    (a_prev : PrefixAction A (Nat.le_of_succ_le hk)) (a_k : A ⟨k, hk⟩) (i : Fin k) :
    snocPrefix hk a_prev a_k (Fin.castSucc i) = a_prev i :=
  snocPrefix_of_lt hk a_prev a_k (Fin.castSucc i) i.2

/-- Evaluation of `snocPrefix` at `Fin.last k`. -/
@[simp]
theorem snocPrefix_last {k : ℕ} (hk : k + 1 ≤ M)
    (a_prev : PrefixAction A (Nat.le_of_succ_le hk)) (a_k : A ⟨k, hk⟩) :
    snocPrefix hk a_prev a_k (Fin.last k) = a_k := by
  change (if h : (Fin.last k).1 < k then _ else _) = a_k; simp

/-- Dropping the last coordinate of `snocPrefix` recovers `a_prev`. -/
@[simp]
theorem dropLastPrefix_snocPrefix {k : ℕ} (hk : k + 1 ≤ M)
    (a_prev : PrefixAction A (Nat.le_of_succ_le hk)) (a_k : A ⟨k, hk⟩) :
    dropLastPrefix hk (snocPrefix hk a_prev a_k) = a_prev :=
  funext fun i ↦ snocPrefix_castSucc hk a_prev a_k i

/-- Re-appending the last coordinate after `dropLastPrefix` reconstructs the prefix action. -/
@[simp]
theorem snocPrefix_dropLastPrefix_last {k : ℕ} (hk : k + 1 ≤ M) (a : PrefixAction A hk) :
    snocPrefix hk (dropLastPrefix hk a) (a (Fin.last k)) = a := by
  funext i
  by_cases h : i.1 < k
  · rw [snocPrefix_of_lt hk _ _ i h, dropLastPrefix_apply]; rfl
  · have hi : i = Fin.last k := Fin.ext (by
      simpa [Fin.val_last] using Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp h))
    subst hi; exact snocPrefix_last hk _ _

/-- Sequential policy of agent group `m`, conditioning on `s` and preceding group actions. -/
abbrev SeqGroupPolicy (S : Type*) (A : Fin M → Type*) (m : Fin M) : Type _ :=
  S → PrefixAction A m.2.le → PMF (A m)

/-- Joint distribution over the first `k` group actions induced by sequential group policies. -/
def prefixJointPMF (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) :
    ∀ (k : ℕ) (hk : k ≤ M), S → PMF (PrefixAction A hk)
  | 0, _, _ => PMF.pure (fun i ↦ Fin.elim0 i)
  | k + 1, hk, s =>
      (prefixJointPMF πBar k (Nat.le_of_succ_le hk) s).bind fun a_prev ↦
        (πBar ⟨k, hk⟩ s a_prev).map fun a_k ↦ snocPrefix hk a_prev a_k

/-- Base case of `prefixJointPMF` at length zero. -/
@[simp]
theorem prefixJointPMF_zero (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (s : S) :
    prefixJointPMF πBar 0 (Nat.zero_le M) s = PMF.pure (fun i ↦ Fin.elim0 i) := by rfl

/-- Recursive step of `prefixJointPMF` at length `k + 1`. -/
@[simp]
theorem prefixJointPMF_succ (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) {k : ℕ} (hk : k + 1 ≤ M)
    (s : S) :
    prefixJointPMF πBar (k + 1) hk s =
      (prefixJointPMF πBar k (Nat.le_of_succ_le hk) s).bind fun a_prev ↦
        (πBar ⟨k, hk⟩ s a_prev).map fun a_k ↦ snocPrefix hk a_prev a_k := by rfl

/-- Pointwise chain-rule factorization of `prefixJointPMF` at step `k + 1`. -/
theorem prefixJointPMF_succ_apply (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) {k : ℕ}
    (hk : k + 1 ≤ M) (s : S) (a : PrefixAction A hk) :
    prefixJointPMF πBar (k + 1) hk s a =
      prefixJointPMF πBar k (Nat.le_of_succ_le hk) s (dropLastPrefix hk a) *
        πBar ⟨k, hk⟩ s (dropLastPrefix hk a) (a (Fin.last k)) := by
  classical
  rw [prefixJointPMF_succ, PMF.bind_apply, tsum_eq_single (dropLastPrefix hk a)]
  · congr 1
    let a_last : A ⟨k, hk⟩ := a (Fin.last k)
    rw [PMF.map_apply, tsum_eq_single a_last]
    · simp [a_last]
    · intro a_k hne
      have hneq : a ≠ snocPrefix hk (dropLastPrefix hk a) a_k := fun heq ↦
        hne (by simpa [a_last] using (congr_fun heq (Fin.last k)).symm)
      simp [hneq]
  · intro a_prev hne
    have hzero : ((πBar ⟨k, hk⟩ s a_prev).map fun a_k ↦ snocPrefix hk a_prev a_k) a = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun a_k ↦ ?_
      have hneq : a ≠ snocPrefix hk a_prev a_k := fun heq ↦
        hne (by simpa using (congrArg (dropLastPrefix hk) heq).symm)
      simp [hneq]
    simp [hzero]

/-- Full joint policy composed sequentially from the `M` group policies `πBar`. -/
def composedJointPolicy (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (s : S) :
    PMF (FullAction A) :=
  prefixJointPMF πBar M le_rfl s

/-- State-level evaluation of `composedJointPolicy`. -/
theorem composedJointPolicy_apply (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (s : S) :
    composedJointPolicy πBar s = prefixJointPMF πBar M le_rfl s := by rfl

/-- Marginal distribution of group `m`'s action induced by `p_prev` and `π_m`. -/
def marginalGroupPolicy {m : Fin M} (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) (s : S) : PMF (A m) :=
  (p_prev s).bind (π_m s)

/-- State-level evaluation of `marginalGroupPolicy`. -/
@[simp]
theorem marginalGroupPolicy_apply {m : Fin M} (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) (s : S) :
    marginalGroupPolicy p_prev π_m s = (p_prev s).bind (π_m s) := by rfl

private lemma map_dropLastPrefix_prefixJointPMF (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    {k : ℕ} (hk : k + 1 ≤ M) (s : S) :
    (prefixJointPMF πBar (k + 1) hk s).map (dropLastPrefix hk) =
      prefixJointPMF πBar k (Nat.le_of_succ_le hk) s := by
  rw [prefixJointPMF_succ, PMF.map_bind]
  have hinner : ∀ a_prev : PrefixAction A (Nat.le_of_succ_le hk),
      ((πBar ⟨k, hk⟩ s a_prev).map fun a_k ↦ snocPrefix hk a_prev a_k).map (dropLastPrefix hk) =
        PMF.pure a_prev := fun a_prev ↦ by
    rw [PMF.map_comp]
    have hcomp : dropLastPrefix hk ∘ (fun a_k ↦ snocPrefix hk a_prev a_k) =
        Function.const _ a_prev := funext fun a_k ↦ dropLastPrefix_snocPrefix hk a_prev a_k
    rw [hcomp, PMF.map_const]
  simp_rw [hinner]
  exact PMF.bind_pure _

private lemma map_restrictPrefix_prefixJointPMF (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ M) (s : S) :
    (prefixJointPMF πBar k hk s).map
        (fun a : PrefixAction A hk ↦
          (fun i : Fin j ↦ a (Fin.castLE hjk i) : PrefixAction A (hjk.trans hk))) =
      prefixJointPMF πBar j (hjk.trans hk) s := by
  induction k, hjk using Nat.le_induction with
  | base =>
      have hid : (fun a : PrefixAction A hk ↦
          (fun i : Fin j ↦ a (Fin.castLE le_rfl i) : PrefixAction A hk)) = id := rfl
      rw [hid, PMF.map_id]
  | succ k hjk ih =>
      have hcomp :
          (fun a : PrefixAction A hk ↦
            (fun i : Fin j ↦ a (Fin.castLE (Nat.le_succ_of_le hjk) i) :
              PrefixAction A ((Nat.le_succ_of_le hjk).trans hk))) =
          (fun b : PrefixAction A (Nat.le_of_succ_le hk) ↦
            (fun i : Fin j ↦ b (Fin.castLE hjk i) :
              PrefixAction A (hjk.trans (Nat.le_of_succ_le hk)))) ∘ dropLastPrefix hk := rfl
      rw [hcomp, ← PMF.map_comp, map_dropLastPrefix_prefixJointPMF, ih (Nat.le_of_succ_le hk)]

/-- Marginalizing `composedJointPolicy πBar s` to the first `k ≤ M` groups yields
`prefixJointPMF πBar k hk s`. -/
theorem map_takePrefix_composedJointPolicy (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    {k : ℕ} (hk : k ≤ M) (s : S) :
    (composedJointPolicy πBar s).map (takePrefix hk) = prefixJointPMF πBar k hk s :=
  map_restrictPrefix_prefixJointPMF πBar hk le_rfl s

/-- The `m`-th coordinate marginal of `composedJointPolicy πBar s` equals
`marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s`. -/
theorem map_eval_composedJointPolicy (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (m : Fin M)
    (s : S) :
    (composedJointPolicy πBar s).map (fun a ↦ a m) =
      marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s := by
  have hcomp : (fun a : FullAction A ↦ a m) =
      (fun b : PrefixAction A m.2 ↦ b (Fin.last m.1)) ∘ takePrefix m.2 := rfl
  rw [hcomp, ← PMF.map_comp, map_takePrefix_composedJointPolicy, prefixJointPMF_succ,
    PMF.map_bind, marginalGroupPolicy_apply]
  congr 1; funext a_prev
  rw [PMF.map_comp]
  have hid : (fun b : PrefixAction A m.2 ↦ b (Fin.last m.1)) ∘
      (fun a_k ↦ snocPrefix m.2 a_prev a_k) = id := funext fun a_k ↦ snocPrefix_last m.2 a_prev a_k
  rw [hid, PMF.map_id]

/-- Expected single-stage reward of group `m` in state `s` under `p_prev` and `π_m`. -/
def groupStageReward [∀ m, Fintype (A m)] {m : Fin M}
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m)
    (rBar_m : S → A m → ℝ) (s : S) : ℝ :=
  ∑ a_prev : PrefixAction A m.2.le, ∑ a_m : A m,
    (p_prev s a_prev).toReal * (π_m s a_prev a_m).toReal * rBar_m s a_m

/-- Definitional equality for `groupStageReward`. -/
theorem groupStageReward_def [∀ m, Fintype (A m)] {m : Fin M}
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m)
    (rBar_m : S → A m → ℝ) :
    groupStageReward p_prev π_m rBar_m =
      fun s ↦ ∑ a_prev : PrefixAction A m.2.le, ∑ a_m : A m,
        (p_prev s a_prev).toReal * (π_m s a_prev a_m).toReal * rBar_m s a_m := by rfl

/-- `groupStageReward` equals the expectation of `rBar_m s` under `marginalGroupPolicy`. -/
theorem groupStageReward_eq_marginal [∀ m, Fintype (A m)] {m : Fin M}
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m)
    (rBar_m : S → A m → ℝ) (s : S) :
    groupStageReward p_prev π_m rBar_m s =
      ∑ a_m : A m, (marginalGroupPolicy p_prev π_m s a_m).toReal * rBar_m s a_m := by
  rw [groupStageReward_def]; dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a_m _ ↦ ?_
  rw [marginalGroupPolicy_apply, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a_prev _ ↦ by rw [ENNReal.toReal_mul]
  · intro a_prev _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Expectation of group `m`'s reward under `composedJointPolicy` equals its expectation under
the `m`-th marginal group policy. -/
theorem sum_composedJointPolicy_mul_groupReward_eq [∀ m, Fintype (A m)]
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (m : Fin M) (rBar_m : S → A m → ℝ) (s : S) :
    ∑ a : FullAction A, (composedJointPolicy πBar s a).toReal * rBar_m s (a m) =
      ∑ a_m : A m,
        (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s a_m).toReal *
          rBar_m s a_m := by
  rw [← map_eval_composedJointPolicy πBar m s, sum_map_toReal_mul]

end SequentialPolicies

/-! ### 3. BS-Factored Policies (Sections II-B, III-A, and Figure 2) -/

section BSFactoredPolicies

variable {S BS : Type*} [Fintype BS] {M : ℕ} {A_loc : BS → Fin M → Type*}

/-- Joint action of a single base station `n` across all `M` SRB groups. -/
abbrev BSAction (A_loc : BS → Fin M → Type*) (n : BS) : Type _ :=
  ∀ m : Fin M, A_loc n m

/-- Base-station-factored RL1 policy assigning each BS `n` a policy over `BSAction A_loc n`. -/
abbrev BSFactoredRL1Policy (S : Type*) (A_loc : BS → Fin M → Type*) : Type _ :=
  ∀ n : BS, S → PMF (BSAction A_loc n)

/-- Local sequential policy of agent `(n, m)` at BS `n` and group `m` (Figure 2). -/
abbrev LocalSeqAgentPolicy (S : Type*) (A_loc : BS → Fin M → Type*) (n : BS) (m : Fin M) :
    Type _ :=
  SeqGroupPolicy S (A_loc n) m

variable [∀ n m, Fintype (A_loc n m)]

/-- Joint policy on `FullAction (fun m ↦ ∀ n, A_loc n m)` formed by multiplying independent BS
policies across `n : BS` (Section II-B). -/
def bsFactoredJointPolicy (π_bs : BSFactoredRL1Policy S A_loc) (s : S) :
    PMF (FullAction (fun m ↦ ∀ n, A_loc n m)) :=
  (ProbabilityTheory.prodPMF fun n ↦ π_bs n s).map (fun f m n ↦ f n m)

/-- Definitional equality for `bsFactoredJointPolicy`. -/
theorem bsFactoredJointPolicy_def (π_bs : BSFactoredRL1Policy S A_loc) :
    bsFactoredJointPolicy π_bs =
      fun s ↦ (ProbabilityTheory.prodPMF fun n ↦ π_bs n s).map (fun f m n ↦ f n m) := by rfl

/-- Real-valued probability mass formula for `bsFactoredJointPolicy`. -/
theorem toReal_bsFactoredJointPolicy_apply (π_bs : BSFactoredRL1Policy S A_loc) (s : S)
    (a : FullAction (fun m ↦ ∀ n, A_loc n m)) :
    (bsFactoredJointPolicy π_bs s a).toReal =
      ∏ n : BS, (π_bs n s (fun m ↦ a m n)).toReal := by
  classical
  have hval : bsFactoredJointPolicy π_bs s a =
      ProbabilityTheory.prodPMF (fun n ↦ π_bs n s) (fun n m ↦ a m n) := by
    rw [bsFactoredJointPolicy_def, PMF.map_apply, tsum_eq_single (fun n m ↦ a m n)]
    · simp
    · intro f hne
      have hneq : a ≠ fun m n ↦ f n m := fun heq ↦
        hne (funext fun n ↦ funext fun m ↦ (congr_fun (congr_fun heq m) n).symm)
      simp [hneq]
  rw [hval, ProbabilityTheory.toReal_prodPMF_apply]

/-- Group-level sequential policy for group `m` factored across all base stations
(Section III-A). -/
def factoredGroupPolicy {m : Fin M} (π_agent : ∀ n : BS, LocalSeqAgentPolicy S A_loc n m) :
    SeqGroupPolicy S (fun m ↦ ∀ n, A_loc n m) m :=
  fun s a_prev ↦ ProbabilityTheory.prodPMF fun n ↦ π_agent n s (fun i ↦ a_prev i n)

/-- Evaluation of `factoredGroupPolicy` at state `s` and group prefix `a_prev`. -/
@[simp]
theorem factoredGroupPolicy_apply {m : Fin M}
    (π_agent : ∀ n : BS, LocalSeqAgentPolicy S A_loc n m) (s : S)
    (a_prev : PrefixAction (fun m ↦ ∀ n, A_loc n m) m.2.le) :
    factoredGroupPolicy π_agent s a_prev =
      ProbabilityTheory.prodPMF fun n ↦ π_agent n s (fun i ↦ a_prev i n) := by rfl

private lemma prefixJointPMF_factoredGroupPolicy_apply
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m) :
    ∀ (k : ℕ) (hk : k ≤ M) (s : S) (a : PrefixAction (fun m ↦ ∀ n, A_loc n m) hk),
      prefixJointPMF (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) k hk s a =
        ∏ n : BS, prefixJointPMF (π_agent n) k hk s (fun i ↦ a i n)
  | 0, _, _, a => by
      have ha : a = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      have han : ∀ n : BS, (fun i : Fin 0 ↦ a i n) = fun i ↦ Fin.elim0 i :=
        fun _ ↦ funext fun i ↦ Fin.elim0 i
      simp_rw [prefixJointPMF_zero, han, ha, PMF.pure_apply]; simp
  | k + 1, hk, s, a => by
      rw [prefixJointPMF_succ_apply,
        prefixJointPMF_factoredGroupPolicy_apply π_agent k (Nat.le_of_succ_le hk) s
          (dropLastPrefix hk a),
        factoredGroupPolicy_apply, ProbabilityTheory.prodPMF_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [prefixJointPMF_succ_apply]; rfl

/-- Sequential composition of BS-factored group policies equals the BS-factored joint policy whose
`n`-th factor is the local sequential composition of BS `n`'s `M` agents (Figure 2). -/
theorem composedJointPolicy_factoredGroupPolicy_eq_bsFactored
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m) :
    composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) =
      bsFactoredJointPolicy (fun n ↦ composedJointPolicy (π_agent n)) := by
  classical
  funext s; ext a
  rw [composedJointPolicy_apply,
    prefixJointPMF_factoredGroupPolicy_apply π_agent M le_rfl s a,
    bsFactoredJointPolicy_def, PMF.map_apply, tsum_eq_single (fun n m ↦ a m n)]
  · simp [ProbabilityTheory.prodPMF_apply, composedJointPolicy_apply]
  · intro f hne
    have hneq : a ≠ fun m n ↦ f n m := fun heq ↦
      hne (funext fun n ↦ funext fun m ↦ (congr_fun (congr_fun heq m) n).symm)
    simp [hneq]

end BSFactoredPolicies

/-! ### 4. Reward Decomposition (Assumption 2), Lemma 1, and Exogenous CSI Dynamics -/

section RewardDecompositionAndExogenous

variable {S : Type*} {M : ℕ} {A : Fin M → Type*}

/-- Assumption 2: the global reward `r s a` decomposes
additively as the sum of the `M` group rewards `rBar m s (a m)`. -/
def SatisfiesRewardDecomposition (r : S → FullAction A → ℝ)
    (rBar : ∀ m : Fin M, S → A m → ℝ) : Prop :=
  ∀ (s : S) (a : FullAction A), r s a = ∑ m : Fin M, rBar m s (a m)

/-- Definitional equality for `SatisfiesRewardDecomposition`. -/
theorem satisfiesRewardDecomposition_def (r : S → FullAction A → ℝ)
    (rBar : ∀ m : Fin M, S → A m → ℝ) :
    SatisfiesRewardDecomposition r rBar =
      ∀ (s : S) (a : FullAction A), r s a = ∑ m : Fin M, rBar m s (a m) := by rfl

/-- Characterization of `SatisfiesRewardDecomposition`. -/
theorem satisfiesRewardDecomposition_iff {r : S → FullAction A → ℝ}
    {rBar : ∀ m : Fin M, S → A m → ℝ} :
    SatisfiesRewardDecomposition r rBar ↔
      ∀ (s : S) (a : FullAction A), r s a = ∑ m : Fin M, rBar m s (a m) := by rfl

/-- General-kernel Lemma 1: under Assumption 2, for any
action-dependent transition kernel `P` and joint policy `π`, the discounted expected return
decomposes as the sum of the discounted expected group rewards. -/
theorem lemma1_obj_decomposition_general [Fintype S] [∀ m, Fintype (A m)]
    (P : S → FullAction A → PMF S) (μ : PMF S) (π : S → PMF (FullAction A))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → FullAction A → ℝ)
    (rBar : ∀ m : Fin M, S → A m → ℝ) (hr : SatisfiesRewardDecomposition r rBar) :
    discountedExpect P μ π γ r =
      ∑ m : Fin M, discountedExpect P μ π γ (fun s a ↦ rBar m s (a m)) := by
  let ν : S × FullAction A → ℝ := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μ.toProbDist π
  rw [discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ r]
  have hgroup : ∀ m : Fin M,
      discountedExpect P μ π γ (fun s a ↦ rBar m s (a m)) =
        ∑ s : S, ∑ a : FullAction A, ν (s, a) * rBar m s (a m) :=
    fun m ↦ discountedExpect_eq_sum_policyOccupancyFlow P μ π hγ₀ hγ₁ (fun s a ↦ rBar m s (a m))
  simp_rw [hgroup]
  calc
    ∑ s : S, ∑ a : FullAction A, ν (s, a) * r s a
        = ∑ s : S, ∑ a : FullAction A, ∑ m : Fin M, ν (s, a) * rBar m s (a m) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
            rw [hr s a, Finset.mul_sum]
    _ = ∑ s : S, ∑ m : Fin M, ∑ a : FullAction A, ν (s, a) * rBar m s (a m) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : Fin M, ∑ s : S, ∑ a : FullAction A, ν (s, a) * rBar m s (a m) := Finset.sum_comm

/-- Exogenous state transition kernel ignoring the action argument (Section III-C1). -/
def exoKernel {α : Type*} (P_env : S → PMF S) : S → α → PMF S :=
  fun s _ ↦ P_env s

/-- Evaluation of `exoKernel`. -/
@[simp]
theorem exoKernel_apply {α : Type*} (P_env : S → PMF S) (s : S) (a : α) :
    exoKernel P_env s a = P_env s := by rfl

/-- Policy-independent marginal state distribution at step `t` under exogenous kernel `P_env`. -/
def exoStateDistAt (P_env : S → PMF S) (μ : PMF S) : ℕ → PMF S
  | 0 => μ
  | t + 1 => (exoStateDistAt P_env μ t).bind P_env

/-- Step-zero evaluation of `exoStateDistAt`. -/
@[simp]
theorem exoStateDistAt_zero (P_env : S → PMF S) (μ : PMF S) :
    exoStateDistAt P_env μ 0 = μ := by rfl

/-- One-step recursion for `exoStateDistAt`. -/
@[simp]
theorem exoStateDistAt_succ (P_env : S → PMF S) (μ : PMF S) (t : ℕ) :
    exoStateDistAt P_env μ (t + 1) = (exoStateDistAt P_env μ t).bind P_env := by rfl

/-- Under `exoKernel P_env`, `stateDistAt` is policy-independent and equals `exoStateDistAt`. -/
theorem stateDistAt_exoKernel_eq {α : Type*} (P_env : S → PMF S) (μ : PMF S)
    (π : S → PMF α) : ∀ t : ℕ, stateDistAt (exoKernel P_env) μ π t = exoStateDistAt P_env μ t
  | 0 => by rw [stateDistAt_zero, exoStateDistAt_zero]
  | t + 1 => by
      rw [stateDistAt_succ, exoStateDistAt_succ, stateDistAt_exoKernel_eq P_env μ π t]
      congr 1; funext s; exact pmf_bind_const (π s) (P_env s)

variable [Fintype S] [∀ m, Fintype (A m)]

/-- Objective value of the joint problem (RL1) under exogenous CSI dynamics `P_env`. -/
def rl1Objective (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (r : S → FullAction A → ℝ)
    (π : S → PMF (FullAction A)) : ℝ :=
  discountedExpect (exoKernel P_env) μ π γ r

/-- Evaluation formula for `rl1Objective`. -/
theorem rl1Objective_apply (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (r : S → FullAction A → ℝ)
    (π : S → PMF (FullAction A)) :
    rl1Objective P_env μ γ r π = discountedExpect (exoKernel P_env) μ π γ r := by rfl

/-- Objective value of subproblem `m` (RL2) given `p_prev` and sequential group policy `π_m`. -/
def rl2Objective (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M) (rBar_m : S → A m → ℝ)
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m) : ℝ :=
  discountedExpect (exoKernel P_env) μ (marginalGroupPolicy p_prev π_m) γ rBar_m

/-- Evaluation formula for `rl2Objective`. -/
theorem rl2Objective_apply (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M)
    (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) :
    rl2Objective P_env μ γ m rBar_m p_prev π_m =
      discountedExpect (exoKernel P_env) μ (marginalGroupPolicy p_prev π_m) γ rBar_m := by rfl

/-- Series expansion of `rl2Objective` in terms of `exoStateDistAt` and `groupStageReward`. -/
theorem rl2Objective_eq_tsum_groupStageReward (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M)
    (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) :
    rl2Objective P_env μ γ m rBar_m p_prev π_m =
      ∑' t : ℕ, γ ^ t * ∑ s : S,
        (exoStateDistAt P_env μ t s).toReal * groupStageReward p_prev π_m rBar_m s := by
  rw [rl2Objective_apply, discountedExpect_apply]
  refine tsum_congr fun t ↦ ?_
  congr 1; rw [stageExpect_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateDistAt_exoKernel_eq, groupStageReward_eq_marginal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a_m _ ↦ mul_assoc _ _ _

private lemma discountedExpect_exoKernel_map_eval (P_env : S → PMF S) (μ : PMF S)
    (π : S → PMF (FullAction A)) (γ : ℝ) (m : Fin M) (rBar_m : S → A m → ℝ) :
    discountedExpect (exoKernel P_env) μ π γ (fun s a ↦ rBar_m s (a m)) =
      discountedExpect (exoKernel P_env) μ (fun s ↦ (π s).map (fun a ↦ a m)) γ rBar_m := by
  rw [discountedExpect_apply, discountedExpect_apply]
  refine tsum_congr fun t ↦ ?_
  congr 1; rw [stageExpect_apply, stageExpect_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [stateDistAt_exoKernel_eq, mul_assoc, ← Finset.mul_sum]
  congr 1; exact (sum_map_toReal_mul (π s) (fun a ↦ a m) (rBar_m s)).symm

/-- Lemma 1 for exogenous CSI dynamics: under Assumption 2,
the joint RL1 objective of `composedJointPolicy πBar` equals the sum of the `M` subproblem RL2
objectives. -/
theorem lemma1_obj_decomposition (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) :
    rl1Objective P_env μ γ r (composedJointPolicy πBar) =
      ∑ m : Fin M,
        rl2Objective P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m) := by
  rw [rl1Objective_apply,
    lemma1_obj_decomposition_general (exoKernel P_env) μ (composedJointPolicy πBar)
      hγ₀ hγ₁ r rBar hr]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [discountedExpect_exoKernel_map_eval, rl2Objective_apply]
  have hmarg : (fun s ↦ (composedJointPolicy πBar s).map (fun a ↦ a m)) =
      marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) :=
    funext fun s ↦ map_eval_composedJointPolicy πBar m s
  rw [hmarg]

end RewardDecompositionAndExogenous

/-! ### 5. Lemma 2 via MDP LP Strong Duality and Theorem 1 (Optimality Preservation) -/

section Lemma2AndTheorem1

variable {S : Type*} [Fintype S] {M : ℕ} {A : Fin M → Type*}

/-- Canonical LP-optimal value of subproblem `m` under exogenous CSI dynamics `P_env`. -/
def rl2OptimalValue {A_m : Type*} [Fintype A_m] [Nonempty A_m] (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rBar_m : S → A_m → ℝ) : ℝ :=
  ∑ s : S, μ.toProbDist s * ProbabilityTheory.optValue (exoKernel P_env) rBar_m hγ₀ hγ₁ s

/-- Definitional equality for `rl2OptimalValue`. -/
theorem rl2OptimalValue_def {A_m : Type*} [Fintype A_m] [Nonempty A_m] (P_env : S → PMF S)
    (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rBar_m : S → A_m → ℝ) :
    rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m =
      ∑ s : S, μ.toProbDist s * ProbabilityTheory.optValue (exoKernel P_env) rBar_m hγ₀ hγ₁ s := by
  rfl

/-- Section III-C1 per-step reduction: because exogenous CSI evolution is action-independent,
`rl2OptimalValue` equals the discounted sum of per-step expected pointwise maxima. -/
theorem rl2OptimalValue_eq_tsum_max {A_m : Type*} [Fintype A_m] [Nonempty A_m] (P_env : S → PMF S)
    (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (rBar_m : S → A_m → ℝ) :
    rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m =
      ∑' t : ℕ, γ ^ t * ∑ s : S,
        (exoStateDistAt P_env μ t s).toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m) := by
  classical
  have hmax : ∀ s : S, ∃ a_m : A_m,
      rBar_m s a_m = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ rBar_m s a) := fun s ↦ by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ rBar_m s a) with ⟨a_m, _, ha⟩
    exact ⟨a_m, ha.symm⟩
  choose d hd using hmax
  have hgreedy : ProbabilityTheory.IsGreedyPolicy (exoKernel P_env) rBar_m γ
      (ProbabilityTheory.optValue (exoKernel P_env) rBar_m hγ₀ hγ₁) d := by
    rw [ProbabilityTheory.isGreedyPolicy_iff_forall]
    intro s a
    rw [ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def,
      exoKernel_apply, exoKernel_apply, hd s]
    linarith [Finset.le_sup' (fun a_m ↦ rBar_m s a_m) (Finset.mem_univ a)]
  have hval : ProbabilityTheory.optValue (exoKernel P_env) rBar_m hγ₀ hγ₁ =
      ProbabilityTheory.randPolicyValue (exoKernel P_env) rBar_m hγ₀ hγ₁
        (fun s ↦ PMF.pure (d s)) := by
    rw [ProbabilityTheory.randPolicyValue_pure,
      ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy _ _ hγ₀ hγ₁ hgreedy]
  rw [rl2OptimalValue_def, hval, ← discountedExpect_eq_sum_randPolicyValue, discountedExpect_apply]
  refine tsum_congr fun t ↦ ?_
  congr 1; rw [stageExpect_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateDistAt_exoKernel_eq, Finset.sum_eq_single (d s)]
  · simp [PMF.pure_apply, hd s]
  · intro a _ hne; simp [PMF.pure_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ (d s)) hmem

private lemma discountedExpect_exoKernel_le_rl2OptimalValue {A_m : Type*} [Fintype A_m]
    [Nonempty A_m] (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (rBar_m : S → A_m → ℝ) (π : S → PMF A_m) :
    discountedExpect (exoKernel P_env) μ π γ rBar_m ≤ rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m := by
  have hduality := ProbabilityTheory.bellman_strong_lp_duality
    (exoKernel P_env) rBar_m hγ₀ hγ₁ μ.toProbDist_nonneg
  have hflow := ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow
    (exoKernel P_env) hγ₀ hγ₁ μ.toProbDist_nonneg π
  rw [discountedExpect_eq_sum_policyOccupancyFlow (exoKernel P_env) μ π hγ₀ hγ₁ rBar_m,
    rl2OptimalValue_def]
  exact hduality.1.2 ⟨_, hflow, rfl⟩

/-- Upper bound for every RL2 policy via Bellman LP strong duality
(`ProbabilityTheory.bellman_strong_lp_duality`). -/
theorem rl2Objective_le_rl2OptimalValue [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : Fin M) [Nonempty (A m)] (rBar_m : S → A m → ℝ)
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m) :
    rl2Objective P_env μ γ m rBar_m p_prev π_m ≤ rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m := by
  rw [rl2Objective_apply]
  exact discountedExpect_exoKernel_le_rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m
    (marginalGroupPolicy p_prev π_m)

/-- Existence of a deterministic, prefix-independent sequential group policy attaining
`rl2OptimalValue` uniformly across all preceding-group distributions `p_prev`. -/
theorem exists_optimal_seqGroupPolicy [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : Fin M) [Nonempty (A m)] (rBar_m : S → A m → ℝ) :
    ∃ π_star : SeqGroupPolicy S A m,
      ∀ p_prev : S → PMF (PrefixAction A m.2.le),
        rl2Objective P_env μ γ m rBar_m p_prev π_star =
          rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m := by
  rcases ProbabilityTheory.exists_policyValue_eq_optValue (exoKernel P_env) rBar_m hγ₀ hγ₁ with
    ⟨d, hd⟩
  refine ⟨fun s _ ↦ PMF.pure (d s), fun p_prev ↦ ?_⟩
  have hmarg : marginalGroupPolicy p_prev (fun s _ ↦ PMF.pure (d s)) =
      fun s ↦ PMF.pure (d s) := funext fun s ↦ pmf_bind_const (p_prev s) (PMF.pure (d s))
  rw [rl2Objective_apply, hmarg,
    discountedExpect_eq_sum_randPolicyValue (exoKernel P_env) μ _ hγ₀ hγ₁ rBar_m,
    ProbabilityTheory.randPolicyValue_pure, hd, rl2OptimalValue_def]

/-- Optimality of `π_m` for subproblem `m` (RL2) given preceding-group distribution `p_prev`. -/
def IsOptimalRL2 [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (m : Fin M)
    (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) : Prop :=
  ∀ π'_m : SeqGroupPolicy S A m,
    rl2Objective P_env μ γ m rBar_m p_prev π'_m ≤ rl2Objective P_env μ γ m rBar_m p_prev π_m

/-- Characterization of `IsOptimalRL2`. -/
theorem isOptimalRL2_iff [∀ m, Fintype (A m)] {P_env : S → PMF S} {μ : PMF S} {γ : ℝ} {m : Fin M}
    {rBar_m : S → A m → ℝ} {p_prev : S → PMF (PrefixAction A m.2.le)}
    {π_m : SeqGroupPolicy S A m} :
    IsOptimalRL2 P_env μ γ m rBar_m p_prev π_m ↔
      ∀ π'_m : SeqGroupPolicy S A m,
        rl2Objective P_env μ γ m rBar_m p_prev π'_m ≤
          rl2Objective P_env μ γ m rBar_m p_prev π_m := by rfl

/-- Optimality of `πBar` for RL1 over all sequentially composed policies. -/
def IsOptimalRL1Seq [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) : Prop :=
  ∀ πBar' : ∀ m : Fin M, SeqGroupPolicy S A m,
    rl1Objective P_env μ γ r (composedJointPolicy πBar') ≤
      rl1Objective P_env μ γ r (composedJointPolicy πBar)

/-- Characterization of `IsOptimalRL1Seq`. -/
theorem isOptimalRL1Seq_iff [∀ m, Fintype (A m)] {P_env : S → PMF S} {μ : PMF S} {γ : ℝ}
    {r : S → FullAction A → ℝ} {πBar : ∀ m : Fin M, SeqGroupPolicy S A m} :
    IsOptimalRL1Seq P_env μ γ r πBar ↔
      ∀ πBar' : ∀ m : Fin M, SeqGroupPolicy S A m,
        rl1Objective P_env μ γ r (composedJointPolicy πBar') ≤
          rl1Objective P_env μ γ r (composedJointPolicy πBar) := by rfl

/-- Optimality of a joint policy `π` for RL1 over all stationary randomized joint policies. -/
def IsOptimalRL1All [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (π : S → PMF (FullAction A)) : Prop :=
  ∀ π' : S → PMF (FullAction A), rl1Objective P_env μ γ r π' ≤ rl1Objective P_env μ γ r π

/-- Characterization of `IsOptimalRL1All`. -/
theorem isOptimalRL1All_iff [∀ m, Fintype (A m)] {P_env : S → PMF S} {μ : PMF S} {γ : ℝ}
    {r : S → FullAction A → ℝ} {π : S → PMF (FullAction A)} :
    IsOptimalRL1All P_env μ γ r π ↔
      ∀ π' : S → PMF (FullAction A),
        rl1Objective P_env μ γ r π' ≤ rl1Objective P_env μ γ r π := by rfl

/-- Optimality of a BS-factored policy `π_bs` for RL1 over all BS-factored joint policies. -/
def IsOptimalRL1BSFactored {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    (P_env : S → PMF S) (μ : PMF S) (γ : ℝ) (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (π_bs : BSFactoredRL1Policy S A_loc) : Prop :=
  ∀ π_bs' : BSFactoredRL1Policy S A_loc,
    rl1Objective P_env μ γ r (bsFactoredJointPolicy π_bs') ≤
      rl1Objective P_env μ γ r (bsFactoredJointPolicy π_bs)

/-- Characterization of `IsOptimalRL1BSFactored`. -/
theorem isOptimalRL1BSFactored_iff {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    {P_env : S → PMF S} {μ : PMF S} {γ : ℝ}
    {r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ} {π_bs : BSFactoredRL1Policy S A_loc} :
    IsOptimalRL1BSFactored P_env μ γ r π_bs ↔
      ∀ π_bs' : BSFactoredRL1Policy S A_loc,
        rl1Objective P_env μ γ r (bsFactoredJointPolicy π_bs') ≤
          rl1Objective P_env μ γ r (bsFactoredJointPolicy π_bs) := by rfl

/-- Lemma 2: `π_m` is optimal for subproblem `m` given `p_prev`
iff its RL2 objective equals the prefix-independent LP-optimal value `rl2OptimalValue`. -/
theorem lemma2_invariant_optimal_value [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : Fin M) [Nonempty (A m)] (rBar_m : S → A m → ℝ)
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m) :
    IsOptimalRL2 P_env μ γ m rBar_m p_prev π_m ↔
      rl2Objective P_env μ γ m rBar_m p_prev π_m = rl2OptimalValue P_env μ hγ₀ hγ₁ rBar_m := by
  constructor
  · intro hopt
    rcases exists_optimal_seqGroupPolicy P_env μ hγ₀ hγ₁ m rBar_m with ⟨π_star, hstar⟩
    exact le_antisymm
      (rl2Objective_le_rl2OptimalValue P_env μ hγ₀ hγ₁ m rBar_m p_prev π_m)
      (hstar p_prev ▸ hopt π_star)
  · intro heq π'_m
    rw [heq]
    exact rl2Objective_le_rl2OptimalValue P_env μ hγ₀ hγ₁ m rBar_m p_prev π'_m

/-- Uniqueness of the optimal RL2 value across any two preceding-group action distributions
`p_prev₁` and `p_prev₂` (Lemma 2). -/
theorem lemma2_optimal_value_unique_across_prefixes [∀ m, Fintype (A m)] (P_env : S → PMF S)
    (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : Fin M) [Nonempty (A m)]
    (rBar_m : S → A m → ℝ) (p_prev₁ p_prev₂ : S → PMF (PrefixAction A m.2.le))
    (π_m₁ π_m₂ : SeqGroupPolicy S A m)
    (h₁ : IsOptimalRL2 P_env μ γ m rBar_m p_prev₁ π_m₁)
    (h₂ : IsOptimalRL2 P_env μ γ m rBar_m p_prev₂ π_m₂) :
    rl2Objective P_env μ γ m rBar_m p_prev₁ π_m₁ =
      rl2Objective P_env μ γ m rBar_m p_prev₂ π_m₂ := by
  rw [(lemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m rBar_m p_prev₁ π_m₁).mp h₁,
    (lemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m rBar_m p_prev₂ π_m₂).mp h₂]

private lemma rl1Objective_le_sum_rl2OptimalValue [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar) (π : S → PMF (FullAction A)) :
    rl1Objective P_env μ γ r π ≤ ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m) := by
  rw [rl1Objective_apply,
    lemma1_obj_decomposition_general (exoKernel P_env) μ π hγ₀ hγ₁ r rBar hr]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [discountedExpect_exoKernel_map_eval]
  exact discountedExpect_exoKernel_le_rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m)
    (fun s ↦ (π s).map (fun a ↦ a m))

private lemma forall_isOptimalRL2_of_sum_ge [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hge : ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m) ≤
      rl1Objective P_env μ γ r (composedJointPolicy πBar)) :
    ∀ m : Fin M,
      IsOptimalRL2 P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m) := by
  rw [lemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr πBar] at hge
  have hle : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      rl2Objective P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m) ≤
        rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m) := fun m _ ↦
    rl2Objective_le_rl2OptimalValue P_env μ hγ₀ hγ₁ m (rBar m)
      (prefixJointPMF πBar m.1 m.2.le) (πBar m)
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hge)
  exact fun m ↦ (lemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m (rBar m)
    (prefixJointPMF πBar m.1 m.2.le) (πBar m)).mpr (hall m (Finset.mem_univ m))

/-- Theorem 1 (Optimality Preservation) over all stationary joint policies: `πBar` solves every
subproblem RL2 iff `composedJointPolicy πBar` is globally optimal for RL1. -/
theorem theorem1_optimality_preservation_all_policies [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsOptimalRL1All P_env μ γ r (composedJointPolicy πBar) := by
  constructor
  · intro hall π'
    calc
      rl1Objective P_env μ γ r π'
          ≤ ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m) :=
            rl1Objective_le_sum_rl2OptimalValue P_env μ hγ₀ hγ₁ r rBar hr π'
      _ = ∑ m : Fin M,
            rl2Objective P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m) :=
          Finset.sum_congr rfl fun m _ ↦ ((lemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m
            (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m)).mp (hall m)).symm
      _ = rl1Objective P_env μ γ r (composedJointPolicy πBar) :=
          (lemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr πBar).symm
  · intro hopt
    choose π_star hstar using fun m : Fin M ↦
      exists_optimal_seqGroupPolicy (A := A) P_env μ hγ₀ hγ₁ m (rBar m)
    refine forall_isOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr πBar ?_
    calc
      ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m)
          = ∑ m : Fin M, rl2Objective P_env μ γ m (rBar m)
              (prefixJointPMF π_star m.1 m.2.le) (π_star m) :=
            Finset.sum_congr rfl fun m _ ↦ (hstar m _).symm
      _ = rl1Objective P_env μ γ r (composedJointPolicy π_star) :=
            (lemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr π_star).symm
      _ ≤ rl1Objective P_env μ γ r (composedJointPolicy πBar) := hopt (composedJointPolicy π_star)

/-- Theorem 1 (Optimality Preservation) over sequentially composed policies: `πBar` solves every
subproblem RL2 iff `πBar` is optimal for RL1 over sequential policies. -/
theorem theorem1_optimality_preservation [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsOptimalRL1Seq P_env μ γ r πBar := by
  constructor
  · intro hall πBar'
    exact (theorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr πBar).mp hall
      (composedJointPolicy πBar')
  · intro hopt
    choose π_star hstar using fun m : Fin M ↦
      exists_optimal_seqGroupPolicy (A := A) P_env μ hγ₀ hγ₁ m (rBar m)
    refine forall_isOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr πBar ?_
    calc
      ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m)
          = ∑ m : Fin M, rl2Objective P_env μ γ m (rBar m)
              (prefixJointPMF π_star m.1 m.2.le) (π_star m) :=
            Finset.sum_congr rfl fun m _ ↦ (hstar m _).symm
      _ = rl1Objective P_env μ γ r (composedJointPolicy π_star) :=
            (lemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr π_star).symm
      _ ≤ rl1Objective P_env μ γ r (composedJointPolicy πBar) := hopt π_star

/-- Theorem 1 (Optimality Preservation) for BS-factored sequential agents: local sequential
agent policies `π_agent` induce optimal group policies in every RL2 subproblem iff their per-BS
sequential compositions are optimal for RL1 among BS-factored policies. -/
theorem theorem1_optimality_preservation_bsFactored {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)] [∀ n m, Nonempty (A_loc n m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (rBar : ∀ m : Fin M, S → (∀ n : BS, A_loc n m) → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m (rBar m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsOptimalRL1BSFactored P_env μ γ r (fun n ↦ composedJointPolicy (π_agent n)) := by
  let πBar : ∀ m : Fin M, SeqGroupPolicy S (fun m ↦ ∀ n, A_loc n m) m :=
    fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)
  have hcomp : composedJointPolicy πBar =
      bsFactoredJointPolicy (fun n ↦ composedJointPolicy (π_agent n)) :=
    composedJointPolicy_factoredGroupPolicy_eq_bsFactored π_agent
  constructor
  · intro hall π_bs'
    rw [← hcomp]
    exact (theorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr πBar).mp hall
      (bsFactoredJointPolicy π_bs')
  · intro hopt
    choose d hd using fun m : Fin M ↦
      ProbabilityTheory.exists_policyValue_eq_optValue (exoKernel P_env) (rBar m) hγ₀ hγ₁
    let π_bs_star : BSFactoredRL1Policy S A_loc := fun n s ↦ PMF.pure (fun m ↦ d m s n)
    have hpure : bsFactoredJointPolicy π_bs_star = fun s ↦ PMF.pure (fun m ↦ d m s) := by
      funext s; rw [bsFactoredJointPolicy_def]; dsimp only [π_bs_star]
      rw [prodPMF_pure, PMF.pure_map]
    have hstar_val : rl1Objective P_env μ γ r (bsFactoredJointPolicy π_bs_star) =
        ∑ m : Fin M, rl2OptimalValue P_env μ hγ₀ hγ₁ (rBar m) := by
      rw [rl1Objective_apply,
        lemma1_obj_decomposition_general (exoKernel P_env) μ (bsFactoredJointPolicy π_bs_star)
          hγ₀ hγ₁ r rBar hr]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [discountedExpect_exoKernel_map_eval, hpure]
      have hmap : (fun s : S ↦ (PMF.pure (fun m' ↦ d m' s)).map (fun a ↦ a m)) =
          fun s ↦ PMF.pure (d m s) := funext fun s ↦ PMF.pure_map _ _
      rw [hmap, discountedExpect_eq_sum_randPolicyValue (exoKernel P_env) μ _ hγ₀ hγ₁ (rBar m),
        ProbabilityTheory.randPolicyValue_pure, hd m, rl2OptimalValue_def]
    refine forall_isOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr πBar ?_
    rw [hcomp, ← hstar_val]; exact hopt π_bs_star

/-- Companion equivalence of Theorem 1 for BS-factored sequential agents against all stationary
randomized joint policies. -/
theorem theorem1_optimality_preservation_bsFactored_all_policies {BS : Type*} [Fintype BS]
    [DecidableEq BS] {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    [∀ n m, Nonempty (A_loc n m)] (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (rBar : ∀ m : Fin M, S → (∀ n : BS, A_loc n m) → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m) :
    (∀ m : Fin M,
        IsOptimalRL2 P_env μ γ m (rBar m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsOptimalRL1All P_env μ γ r
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) :=
  theorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr
    (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))

/-- Constrained optimality of a joint policy `π` for RL1 over all stationary randomized joint
policies satisfying a feasibility predicate `IsFeasible` (e.g., Eq. (8) or (13)). -/
def IsConstrainedOptimalRL1All [∀ m, Fintype (A m)] (P_env : S → PMF S) (μ : PMF S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (IsFeasible : (S → PMF (FullAction A)) → Prop)
    (π : S → PMF (FullAction A)) : Prop :=
  IsFeasible π ∧
    ∀ π' : S → PMF (FullAction A), IsFeasible π' →
      rl1Objective P_env μ γ r π' ≤ rl1Objective P_env μ γ r π

/-- Characterization of `IsConstrainedOptimalRL1All`. -/
theorem isConstrainedOptimalRL1All_iff [∀ m, Fintype (A m)] {P_env : S → PMF S} {μ : PMF S}
    {γ : ℝ} {r : S → FullAction A → ℝ} {IsFeasible : (S → PMF (FullAction A)) → Prop}
    {π : S → PMF (FullAction A)} :
    IsConstrainedOptimalRL1All P_env μ γ r IsFeasible π ↔
      IsFeasible π ∧
        ∀ π' : S → PMF (FullAction A), IsFeasible π' →
          rl1Objective P_env μ γ r π' ≤ rl1Objective P_env μ γ r π := by rfl

/-- If an unconstrained RL2-optimal sequential policy profile `πBar` satisfies `IsFeasible`, then
its sequential composition is constrained-optimal for RL1 over all feasible policies. -/
theorem theorem1_constrained_of_feasible [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : S → PMF S) (μ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (IsFeasible : (S → PMF (FullAction A)) → Prop)
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hopt : ∀ m : Fin M,
      IsOptimalRL2 P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m))
    (hfeas : IsFeasible (composedJointPolicy πBar)) :
    IsConstrainedOptimalRL1All P_env μ γ r IsFeasible (composedJointPolicy πBar) :=
  ⟨hfeas, fun π' _ ↦
    (theorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr πBar).mp hopt π'⟩

end Lemma2AndTheorem1

end Papers.arxiv_2601_13883
