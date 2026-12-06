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

public import Papers.arxiv_2601_13883.ContinuousStateMDP
public import Papers.arxiv_2601_13883.EndToEndWitness

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Direct Continuous-Channel TN-NTN Specializations and Atomless Witness

Specializes the general measurable-state framework (`ContinuousStateMDP`) directly to the
continuous complex channel-state space `S = ChannelState BS User Subchannel` (without any
`[Fintype S]` restriction or `stateMap` surrogate), and constructs an explicit atomless
continuous probability distribution on `ChannelState (Fin 2) (Fin 2) (Fin 2)` witnessing joint
RL2/RL1 optimality preservation, integrability, strictly positive return, and almost-everywhere
zero QoS cost (`Mainfile.tex:96, 127, 169–210, 237, 262`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Direct continuous-channel TN-NTN specializations**:
  `channelState_tnNtn_lemma1_obj_decomposition`,
  `channelState_tnNtn_theorem1_optimality_preservation`,
  `channelState_tnNtn_theorem1_optimality_preservation_all_policies`,
  `channelState_tnNtn_theorem1_optimality_preservation_bsFactored`.
- **Atomless continuous CSI witness**: `continuousChannelState`, `continuousChannelMeasure`,
  `continuousEnvKernel`, `exists_continuous_channelState_tn_ntn_witness`.
- **Coupled-constraint exogenous counterexample (Section III-B)**: `coupledExoKernel`,
  `coupledGroupReward`, `coupledGlobalReward`, `coupledCost`,
  `counterexample_constrained_lemma2_theorem1_exogenous`.
-/

public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_13883

/-! ### 1. Direct Continuous-Channel TN-NTN Specializations -/

section ContinuousChannelTNNTN

variable {BS User Subchannel : Type*} [Fintype BS] [DecidableEq BS]
variable [DecidableEq User] [DecidableEq Subchannel] {M : ℕ}
variable {sys : DownlinkSystem BS User Subchannel}

/-- Direct continuous-state specialization of Lemma 1 on `S = ChannelState BS User Subchannel`
(no finite-state surrogate or `stateMap`). -/
theorem channelState_tnNtn_lemma1_obj_decomposition (decomp : SRBDecomposition sys (Fin M))
    (P_env : Kernel (ChannelState BS User Subchannel) (ChannelState BS User Subchannel))
    (μ : Measure (ChannelState BS User Subchannel)) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hint : ∀ (m : Fin M) (a_m : GroupSRBAction decomp m),
      Integrable (fun s ↦ onlyGroupReward decomp m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy (ChannelState BS User Subchannel) (GroupSRBAction decomp) m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    measRL1Objective P_env μ γ (globalReward decomp) (composedJointPolicy πBar) =
      ∑ m : Fin M, measRL2Objective P_env μ γ m (onlyGroupReward decomp m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m) :=
  measLemma1_obj_decomposition P_env μ hγ₀ hγ₁ (globalReward decomp)
    (onlyGroupReward decomp)
    (satisfiesRewardDecomposition_iff.mpr (claim1_reward_decomposition decomp))
    (fun m a_m ↦ measurable_onlyGroupReward_channelState decomp m a_m)
    hint πBar hπBar

/-- Direct continuous-state specialization of Theorem 1 (sequential policies) on
`S = ChannelState BS User Subchannel`. -/
theorem channelState_tnNtn_theorem1_optimality_preservation
    (decomp : SRBDecomposition sys (Fin M))
    (P_env : Kernel (ChannelState BS User Subchannel) (ChannelState BS User Subchannel))
    (μ : Measure (ChannelState BS User Subchannel))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hint : ∀ (m : Fin M) (a_m : GroupSRBAction decomp m),
      Integrable (fun s ↦ onlyGroupReward decomp m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy (ChannelState BS User Subchannel) (GroupSRBAction decomp) m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    (∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (onlyGroupReward decomp m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsMeasurableOptimalRL1Seq P_env μ γ (globalReward decomp) πBar :=
  measTheorem1_optimality_preservation P_env μ hγ₀ hγ₁ (globalReward decomp)
    (onlyGroupReward decomp)
    (satisfiesRewardDecomposition_iff.mpr (claim1_reward_decomposition decomp))
    (fun m a_m ↦ measurable_onlyGroupReward_channelState decomp m a_m)
    hint πBar hπBar

/-- Direct continuous-state specialization of Theorem 1 (all measurable stationary policies) on
`S = ChannelState BS User Subchannel`. -/
theorem channelState_tnNtn_theorem1_optimality_preservation_all_policies
    (decomp : SRBDecomposition sys (Fin M))
    (P_env : Kernel (ChannelState BS User Subchannel) (ChannelState BS User Subchannel))
    (μ : Measure (ChannelState BS User Subchannel))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hint : ∀ (m : Fin M) (a_m : GroupSRBAction decomp m),
      Integrable (fun s ↦ onlyGroupReward decomp m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy (ChannelState BS User Subchannel) (GroupSRBAction decomp) m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    (∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (onlyGroupReward decomp m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsMeasurableOptimalRL1All P_env μ γ (globalReward decomp) (composedJointPolicy πBar) :=
  measTheorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ (globalReward decomp)
    (onlyGroupReward decomp)
    (satisfiesRewardDecomposition_iff.mpr (claim1_reward_decomposition decomp))
    (fun m a_m ↦ measurable_onlyGroupReward_channelState decomp m a_m)
    hint πBar hπBar

/-- Direct continuous-state specialization of Theorem 1 (BS-factored sequential agents) on
`S = ChannelState BS User Subchannel`. -/
theorem channelState_tnNtn_theorem1_optimality_preservation_bsFactored
    (decomp : SRBDecomposition sys (Fin M))
    (P_env : Kernel (ChannelState BS User Subchannel) (ChannelState BS User Subchannel))
    (μ : Measure (ChannelState BS User Subchannel))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hint : ∀ (m : Fin M) (a_m : GroupSRBAction decomp m),
      Integrable (fun s ↦ onlyGroupReward decomp m s a_m) (measExoOccupancy P_env μ γ))
    (π_agent : ∀ (n : BS) (m : Fin M),
      LocalSeqAgentPolicy (ChannelState BS User Subchannel) (LocalSRBAction decomp) n m)
    (hπ_agent : ∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m)) :
    (∀ m : Fin M,
        IsMeasurableOptimalRL2 P_env μ γ m (onlyGroupReward decomp m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsMeasurableOptimalRL1BSFactored P_env μ γ (globalReward decomp)
        (fun n ↦ composedJointPolicy (π_agent n)) :=
  measTheorem1_optimality_preservation_bsFactored P_env μ hγ₀ hγ₁ (globalReward decomp)
    (onlyGroupReward decomp)
    (satisfiesRewardDecomposition_iff.mpr (claim1_reward_decomposition decomp))
    (fun m a_m ↦ measurable_onlyGroupReward_channelState decomp m a_m)
    hint π_agent hπ_agent

end ContinuousChannelTNNTN

/-! ### 2. Atomless Continuous Channel-State Witness -/

section ContinuousChannelWitness

/-- Continuous embedding of `t : ℝ` into `ChannelState (Fin 2) (Fin 2) (Fin 2)` with uniform
complex channel coefficient `(t : ℂ)` and unit pathloss. -/
def continuousChannelState (t : ℝ) : ChannelState (Fin 2) (Fin 2) (Fin 2) where
  channelCoeff _ _ _ := (t : ℂ)
  pathloss _ _ := 1

theorem continuousChannelState_def (t : ℝ) :
    continuousChannelState t = ⟨fun _ _ _ ↦ (t : ℂ), fun _ _ ↦ 1⟩ := by rfl

theorem continuousChannelState_channelCoeff (t : ℝ) (k n f : Fin 2) :
    (continuousChannelState t).channelCoeff k n f = (t : ℂ) := by rfl

theorem continuousChannelState_pathloss (t : ℝ) (k n : Fin 2) :
    (continuousChannelState t).pathloss k n = 1 := by rfl

theorem measurable_continuousChannelState : Measurable continuousChannelState := by
  refine measurable_of_comp_channelStateEquiv ?_
  simp_rw [channelStateEquiv_apply]
  refine Measurable.prodMk ?_ measurable_const
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_pi_iff.mpr fun _ ↦ Complex.continuous_ofReal.measurable

/-- Atomless continuous probability distribution on `ChannelState (Fin 2) (Fin 2) (Fin 2)`
pushing forward Lebesgue measure on `[2, 3]` along `continuousChannelState`. -/
def continuousChannelMeasure : Measure (ChannelState (Fin 2) (Fin 2) (Fin 2)) :=
  (volume.restrict (Set.Icc (2 : ℝ) 3)).map continuousChannelState

theorem continuousChannelMeasure_def :
    continuousChannelMeasure =
      (volume.restrict (Set.Icc (2 : ℝ) 3)).map continuousChannelState := by
  rfl

theorem continuousChannelMeasure_apply {U : Set (ChannelState (Fin 2) (Fin 2) (Fin 2))}
    (hU : MeasurableSet U) :
    continuousChannelMeasure U = volume (Set.Icc (2 : ℝ) 3 ∩ continuousChannelState ⁻¹' U) := by
  rw [continuousChannelMeasure, Measure.map_apply measurable_continuousChannelState hU,
    Measure.restrict_apply (measurable_continuousChannelState hU), Set.inter_comm]

/-- Exogenous i.i.d. continuous CSI Markov transition kernel on
`ChannelState (Fin 2) (Fin 2) (Fin 2)` drawing each next state from `continuousChannelMeasure`. -/
def continuousEnvKernel :
    Kernel (ChannelState (Fin 2) (Fin 2) (Fin 2)) (ChannelState (Fin 2) (Fin 2) (Fin 2)) :=
  Kernel.const _ continuousChannelMeasure

theorem continuousEnvKernel_def :
    continuousEnvKernel = Kernel.const _ continuousChannelMeasure := by rfl

theorem continuousEnvKernel_apply (s : ChannelState (Fin 2) (Fin 2) (Fin 2)) :
    continuousEnvKernel s = continuousChannelMeasure := by rfl

/-- `continuousChannelMeasure` is a probability measure. -/
theorem isProbabilityMeasure_continuousChannelMeasure :
    IsProbabilityMeasure continuousChannelMeasure := by
  refine ⟨?_⟩
  rw [continuousChannelMeasure,
    Measure.map_apply measurable_continuousChannelState MeasurableSet.univ]
  simp [Real.volume_Icc]
  norm_num

/-- `continuousEnvKernel` is a Markov kernel. -/
theorem isMarkovKernel_continuousEnvKernel : IsMarkovKernel continuousEnvKernel :=
  ⟨fun _ ↦ isProbabilityMeasure_continuousChannelMeasure⟩

private lemma continuousChannelMeasure_singleton (s₀ : ChannelState (Fin 2) (Fin 2) (Fin 2)) :
    continuousChannelMeasure {s₀} = 0 := by
  have hs₀ : MeasurableSet ({s₀} : Set (ChannelState (Fin 2) (Fin 2) (Fin 2))) := by
    have hpre : ({s₀} : Set (ChannelState (Fin 2) (Fin 2) (Fin 2))) =
        channelStateEquiv (Fin 2) (Fin 2) (Fin 2) ⁻¹'
          {channelStateEquiv (Fin 2) (Fin 2) (Fin 2) s₀} := by
      ext s; simp
    rw [hpre]
    exact measurable_channelStateEquiv (MeasurableSet.singleton _)
  rw [continuousChannelMeasure, Measure.map_apply measurable_continuousChannelState hs₀]
  have hsub : continuousChannelState ⁻¹' {s₀} ⊆ {(s₀.channelCoeff 0 0 0).re} := by
    intro t ht
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ht
    rw [Set.mem_singleton_iff, ← ht]
    simp [continuousChannelState]
  exact measure_mono_null hsub (by simp)

private lemma continuousEnvKernel_exoStateDistAt (t : ℕ) :
    measExoStateDistAt continuousEnvKernel continuousChannelMeasure t =
      continuousChannelMeasure := by
  have hμ_prob : IsProbabilityMeasure continuousChannelMeasure :=
    isProbabilityMeasure_continuousChannelMeasure
  induction t with
  | zero => exact measExoStateDistAt_zero _ _
  | succ t ih =>
      rw [measExoStateDistAt_succ, ih]
      change continuousChannelMeasure.bind (fun _ ↦ continuousChannelMeasure) =
        continuousChannelMeasure
      rw [Measure.bind_const, measure_univ, one_smul]

private lemma continuousEnvKernel_exoOccupancy :
    measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2) =
      continuousChannelMeasure := by
  refine Measure.ext fun U _ ↦ ?_
  rw [measExoOccupancy_apply]
  simp_rw [continuousEnvKernel_exoStateDistAt]
  rw [ENNReal.tsum_mul_right]
  have hsum : ∑' t : ℕ, ENNReal.ofReal ((1 - (1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ t) = 1 := by
    have hs : Summable fun t : ℕ ↦ (1 - (1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ t :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hnn : ∀ t : ℕ, 0 ≤ (1 - (1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ t := fun t ↦
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) t)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hsum, one_mul]

private lemma ccw_mem_srb (n m : Fin 2) : m ∈ benchmarkSRBDecomposition.srb n m := by
  rw [benchmarkSRBDecomposition_srb]
  exact Finset.mem_singleton_self m

private lemma ccw_mem_users (n : Fin 2) : n ∈ benchmarkTNNTNSystem.users n := by
  rw [benchmarkTNNTNSystem_users]
  exact Finset.mem_singleton_self n

private lemma ccw_integrable_policyAvg {S α : Type*} [MeasurableSpace S] [Fintype α]
    (d : Measure S) (π : S → PMF α) (hπ : IsMeasurablePolicy π) {f : S → α → ℝ}
    (hf_int : ∀ a : α, Integrable (fun s ↦ f s a) d) :
    Integrable (fun s ↦ ∑ a : α, (π s a).toReal * f s a) d := by
  classical
  have hterm : ∀ a : α, Integrable (fun s ↦ (π s a).toReal * f s a) d := fun a ↦ by
    refine Integrable.bdd_mul (hf_int a) (isMeasurablePolicy_iff.mp hπ a).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π s) a)
  have hfin : ∀ S₀ : Finset α, Integrable (fun s ↦ ∑ a ∈ S₀, (π s a).toReal * f s a) d := by
    intro S₀
    induction S₀ using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
  exact hfin Finset.univ

private lemma continuous_srbPower_eval {m : Fin 2}
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) (n : Fin 2) :
    srbPower benchmarkSRBDecomposition a_m n n m =
      if (a_m n ⟨m, ccw_mem_srb n m⟩).isSome then (1 : ℝ) else 0 := by
  have hm_mem : m ∈ benchmarkSRBDecomposition.srb n m := ccw_mem_srb n m
  cases ha : a_m n ⟨m, hm_mem⟩ with
  | none =>
      have hact : activeSubchannels benchmarkSRBDecomposition a_m n = ∅ := by
        ext f
        simp only [mem_activeSubchannels_iff, Finset.notMem_empty, iff_false, not_exists]
        intro hf
        rw [benchmarkSRBDecomposition_srb] at hf
        obtain rfl := Finset.mem_singleton.mp hf
        simp [ha]
      have hc : activeCount benchmarkSRBDecomposition a_m n = 0 := by
        rw [activeCount_def, hact, Finset.card_empty]
      simp [srbPower_def, hc]
  | some u =>
      have hu : u = ⟨n, ccw_mem_users n⟩ := by
        refine Subtype.ext ?_
        have hu' : (u : Fin 2) ∈ ({n} : Finset (Fin 2)) := by
          rw [← benchmarkTNNTNSystem_users n]
          exact u.2
        exact Finset.mem_singleton.mp hu'
      subst hu
      have hact : activeSubchannels benchmarkSRBDecomposition a_m n = {m} := by
        ext f; simp only [mem_activeSubchannels_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hf, _⟩
          rw [benchmarkSRBDecomposition_srb] at hf
          exact Finset.mem_singleton.mp hf
        · rintro rfl; exact ⟨hm_mem, by simp [ha]⟩
      have hc : activeCount benchmarkSRBDecomposition a_m n = 1 := by
        rw [activeCount_def, hact, Finset.card_singleton]
      have hassign : srbAssign benchmarkSRBDecomposition a_m n n m = 1 := by
        rw [srbAssign_def]
        have hn : n ∈ benchmarkTNNTNSystem.users n := ccw_mem_users n
        simp [hm_mem, hn, ha]
      rw [srbPower_def, benchmarkTNNTNSystem_maxPower]
      simp only [hc, one_ne_zero, ↓reduceIte, hassign, one_mul, Nat.cast_one, mul_one,
        Fintype.card_fin]
      norm_num

private lemma continuous_rate_on_real (t : ℝ) (n : Fin 2)
    {m : Fin 2} (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    achievableRate benchmarkTNNTNSystem (continuousChannelState t)
      (fun k' l f' ↦ srbPower benchmarkSRBDecomposition a_m k' l f') n n m =
      Real.logb 2 (1 +
        (t ^ 2 * (if (a_m n ⟨m, ccw_mem_srb n m⟩).isSome then (1 : ℝ) else 0)) /
        (t ^ 2 * (if (a_m (1 - n) ⟨m, ccw_mem_srb (1 - n) m⟩).isSome then (1 : ℝ)
          else 0) + 1)) := by
  have hg : ∀ k' l f', (continuousChannelState t).gain k' l f' = t ^ 2 := fun k' l f' ↦ by
    simp [ChannelState.gain_def, continuousChannelState, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hnp : benchmarkTNNTNSystem.noisePower = 1 := benchmarkTNNTNSystem_noisePower
  rw [achievableRate_def, benchmarkTNNTNSystem_bandwidth, interBSInterference_def, hg, hnp,
    continuous_srbPower_eval]
  have herase : (Finset.univ : Finset (Fin 2)).erase n = {1 - n} := by fin_cases n <;> decide
  rw [herase, Finset.sum_singleton]
  have hsum_k : ∑ k' ∈ benchmarkTNNTNSystem.users (1 - n),
      (continuousChannelState t).gain n (1 - n) m *
        srbPower benchmarkSRBDecomposition a_m k' (1 - n) m =
      (continuousChannelState t).gain n (1 - n) m *
        srbPower benchmarkSRBDecomposition a_m (1 - n) (1 - n) m := by
    rw [benchmarkTNNTNSystem_users, Finset.sum_singleton]
  rw [hsum_k, hg, continuous_srbPower_eval, one_mul]

private lemma continuous_onlyGroupReward_cases (m : Fin 2) (t : ℝ)
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    let g : ℝ := t ^ 2
    let b₀ : Bool := (a_m 0 ⟨m, ccw_mem_srb 0 m⟩).isSome
    let b₁ : Bool := (a_m 1 ⟨m, ccw_mem_srb 1 m⟩).isSome
    onlyGroupReward benchmarkSRBDecomposition m (continuousChannelState t) a_m =
      if b₀ ∧ b₁ then Real.logb 2 (1 + g / (g + 1))
      else if b₀ ∨ b₁ then (1 / 2) * Real.logb 2 (1 + g)
      else 0 := by
  dsimp only
  have hall : benchmarkTNNTNSystem.allUsers.card = 2 := benchmarkTNNTNSystem_allUsers_card
  rw [onlyGroupReward_def, hall, Fin.sum_univ_two]
  have hsrb : ∀ n : Fin 2, benchmarkSRBDecomposition.srb n m = {m} := fun n ↦
    benchmarkSRBDecomposition_srb n m
  have husr : ∀ n : Fin 2, benchmarkTNNTNSystem.users n = {n} := fun n ↦
    benchmarkTNNTNSystem_users n
  simp_rw [hsrb, husr, Finset.sum_singleton, continuous_rate_on_real]
  have h10 : (1 : Fin 2) - 0 = 1 := by decide
  have h11 : (1 : Fin 2) - 1 = 0 := by decide
  rw [h10, h11]
  cases (a_m 0 ⟨m, ccw_mem_srb 0 m⟩).isSome <;>
    cases (a_m 1 ⟨m, ccw_mem_srb 1 m⟩).isSome <;>
    simp only [Bool.false_eq_true, and_self, and_false, or_self, or_false, false_or, and_true,
      ↓reduceIte, mul_zero, mul_one, zero_div, add_zero, zero_add, div_one, Real.logb_one] <;>
    ring

private lemma continuous_onlyGroupReward_mem_Icc {m : Fin 2} {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3)
    (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    onlyGroupReward benchmarkSRBDecomposition m (continuousChannelState t) a_m ∈
      Set.Icc 0 (Real.logb 2 10) := by
  rw [continuous_onlyGroupReward_cases]
  have hg4 : 4 ≤ t ^ 2 := by nlinarith [ht.1]
  have hg9 : t ^ 2 ≤ 9 := by nlinarith [ht.1, ht.2]
  have hlog1 : 0 ≤ Real.logb 2 (1 + t ^ 2 / (t ^ 2 + 1)) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hlog1_le : Real.logb 2 (1 + t ^ 2 / (t ^ 2 + 1)) ≤ Real.logb 2 10 := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have hdiv : t ^ 2 / (t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hlog2 : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + t ^ 2) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith))
  have hlog2_le : (1 / 2 : ℝ) * Real.logb 2 (1 + t ^ 2) ≤ Real.logb 2 10 := by
    have hle1 : Real.logb 2 (1 + t ^ 2) ≤ Real.logb 2 10 :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    linarith [Real.logb_nonneg (b := 2) (x := 1 + t ^ 2) (by norm_num) (by linarith)]
  have h0le : (0 : ℝ) ≤ Real.logb 2 10 := Real.logb_nonneg (by norm_num) (by norm_num)
  split_ifs <;> refine ⟨by linarith, by linarith⟩

private lemma continuous_onlyGroupReward_le_decomposed {m : Fin 2} {t : ℝ}
    (ht : t ∈ Set.Icc (2 : ℝ) 3) (a_m : GroupSRBAction benchmarkSRBDecomposition m) :
    onlyGroupReward benchmarkSRBDecomposition m (continuousChannelState t) a_m ≤
      onlyGroupReward benchmarkSRBDecomposition m (continuousChannelState t)
        (benchmarkDecomposedAction m) := by
  have hval := continuous_onlyGroupReward_cases m t a_m
  have hopt := continuous_onlyGroupReward_cases m t (benchmarkDecomposedAction m)
  have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
  have hopt_eq : onlyGroupReward benchmarkSRBDecomposition m (continuousChannelState t)
      (benchmarkDecomposedAction m) = (1 / 2) * Real.logb 2 (1 + t ^ 2) := by
    rcases hm with rfl | rfl
    · rw [hopt, benchmarkDecomposedAction_self 0 (ccw_mem_srb 0 0),
        benchmarkDecomposedAction_ne (by decide : (1 : Fin 2) ≠ 0) (ccw_mem_srb 1 0)]
      simp
    · rw [hopt, benchmarkDecomposedAction_self 1 (ccw_mem_srb 1 1),
        benchmarkDecomposedAction_ne (by decide : (0 : Fin 2) ≠ 1) (ccw_mem_srb 0 1)]
      simp
  rw [hval, hopt_eq]
  have hg4 : 4 ≤ t ^ 2 := by nlinarith [ht.1]
  have hlog_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + t ^ 2) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith))
  have hboth_le :
      Real.logb 2 (1 + t ^ 2 / (t ^ 2 + 1)) ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + t ^ 2) := by
    have hsq : Real.logb 2 ((1 + t ^ 2 / (t ^ 2 + 1)) ^ 2) =
        2 * Real.logb 2 (1 + t ^ 2 / (t ^ 2 + 1)) := by
      rw [Real.logb_pow]; norm_num
    have hpos : 0 < (1 + t ^ 2 / (t ^ 2 + 1)) ^ 2 := by positivity
    have hpoly : (1 + t ^ 2 / (t ^ 2 + 1)) ^ 2 ≤ 1 + t ^ 2 := by
      have heq : 1 + t ^ 2 / (t ^ 2 + 1) = (2 * t ^ 2 + 1) / (t ^ 2 + 1) := by
        field_simp; ring
      rw [heq, div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have hle : 2 * Real.logb 2 (1 + t ^ 2 / (t ^ 2 + 1)) ≤ Real.logb 2 (1 + t ^ 2) := by
      rw [← hsq]
      exact Real.logb_le_logb_of_le (by norm_num) hpos hpoly
    linarith
  split_ifs <;> linarith

/-- Joint non-vacuity witness on the genuinely continuous atomless complex channel state space
`ChannelState (Fin 2) (Fin 2) (Fin 2)`:
1. `continuousChannelMeasure` is a probability measure assigning measure `0` to every singleton
   (atomless continuous CSI distribution),
2. Every group reward `onlyGroupReward benchmarkSRBDecomposition m · a_m` is integrable under the
   exogenous occupancy `measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2)`,
3. There exists a measurable BS-factored sequential policy profile satisfying simultaneously
   per-group `IsMeasurableOptimalRL2`, `IsMeasurableOptimalRL1BSFactored`,
   `IsMeasurableOptimalRL1All`, strictly positive `measRL1Objective`, zero occupancy QoS cost,
   and almost-everywhere zero stepwise QoS cost on supported actions under
   `continuousChannelMeasure`. -/
theorem exists_continuous_channelState_tn_ntn_witness :
    (∀ s₀ : ChannelState (Fin 2) (Fin 2) (Fin 2), continuousChannelMeasure {s₀} = 0) ∧
    (∀ (m : Fin 2) (a_m : GroupSRBAction benchmarkSRBDecomposition m),
      Integrable (fun s ↦ onlyGroupReward benchmarkSRBDecomposition m s a_m)
        (measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2))) ∧
    ∃ π_agent : ∀ (n : Fin 2) (m : Fin 2),
        LocalSeqAgentPolicy (ChannelState (Fin 2) (Fin 2) (Fin 2))
          (LocalSRBAction benchmarkSRBDecomposition) n m,
      (∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m)) ∧
      (∀ m : Fin 2,
        IsMeasurableOptimalRL2 continuousEnvKernel continuousChannelMeasure (1 / 2) m
          (onlyGroupReward benchmarkSRBDecomposition m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      IsMeasurableOptimalRL1BSFactored continuousEnvKernel continuousChannelMeasure (1 / 2)
        (globalReward benchmarkSRBDecomposition) (fun n ↦ composedJointPolicy (π_agent n)) ∧
      IsMeasurableOptimalRL1All continuousEnvKernel continuousChannelMeasure (1 / 2)
        (globalReward benchmarkSRBDecomposition)
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      0 < measRL1Objective continuousEnvKernel continuousChannelMeasure (1 / 2)
            (globalReward benchmarkSRBDecomposition)
            (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) ∧
      (∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
        measOccupancyExpect
          (measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2))
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
          (fun s a ↦ qosCost benchmarkSRBDecomposition s a k n) = 0) ∧
      (∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
        ∀ᵐ s ∂continuousChannelMeasure, ∀ a,
          0 < (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
            s a).toReal →
          qosCost benchmarkSRBDecomposition s a k n = 0) := by
  have hint : ∀ (m : Fin 2) (a_m : GroupSRBAction benchmarkSRBDecomposition m),
      Integrable (fun s ↦ onlyGroupReward benchmarkSRBDecomposition m s a_m)
        (measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2)) := by
    intro m a_m
    rw [continuousEnvKernel_exoOccupancy, continuousChannelMeasure,
      integrable_map_measure
        (measurable_onlyGroupReward_channelState benchmarkSRBDecomposition m
          a_m).aestronglyMeasurable
        measurable_continuousChannelState.aemeasurable]
    have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (2 : ℝ) 3)) :=
      ⟨by simp [Real.volume_Icc]⟩
    refine Integrable.of_mem_Icc 0 (Real.logb 2 10)
      ((measurable_onlyGroupReward_channelState benchmarkSRBDecomposition m a_m).comp
        measurable_continuousChannelState).aemeasurable ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      continuous_onlyGroupReward_mem_Icc ht a_m
  let π_agent : ∀ (n : Fin 2) (m : Fin 2),
      LocalSeqAgentPolicy (ChannelState (Fin 2) (Fin 2) (Fin 2))
        (LocalSRBAction benchmarkSRBDecomposition) n m :=
    fun n m _ _ ↦ PMF.pure (benchmarkDecomposedAction m n)
  have hπ_agent : ∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m) := fun n m ↦ by
    rw [isMeasurableLocalSeqPolicy_iff, isMeasurableSeqPolicy_iff]
    intro _ _; dsimp only [π_agent]; exact measurable_const
  have hfact_pure : ∀ m : Fin 2,
      factoredGroupPolicy (fun n ↦ π_agent n m) =
        fun _ _ ↦ PMF.pure (benchmarkDecomposedAction m) := by
    intro m; funext s a_prev
    rw [factoredGroupPolicy_apply]
    simpa [π_agent] using prodPMF_pure (fun n ↦ benchmarkDecomposedAction m n)
  have hcomp_pure :
      composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) =
        fun _ ↦ PMF.pure benchmarkDecomposedAction := by
    funext s
    rw [composedJointPolicy_apply, prefixJointPMF_succ, prefixJointPMF_succ, prefixJointPMF_zero,
      PMF.pure_bind]
    simp only [hfact_pure, PMF.pure_map, PMF.pure_bind]
    congr 1; funext m
    have hm : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    rcases hm with rfl | rfl
    · rw [snocPrefix_of_lt (by decide : 1 + 1 ≤ 2) _ _ 0 (by decide)]
      exact snocPrefix_last (by decide : 0 + 1 ≤ 2) (fun i ↦ Fin.elim0 i)
        (benchmarkDecomposedAction 0)
    · exact snocPrefix_last (by decide : 1 + 1 ≤ 2) _ (benchmarkDecomposedAction 1)
  have hopt_rl2 : ∀ m : Fin 2,
      IsMeasurableOptimalRL2 continuousEnvKernel continuousChannelMeasure (1 / 2) m
        (onlyGroupReward benchmarkSRBDecomposition m)
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
        (factoredGroupPolicy (fun n ↦ π_agent n m)) := by
    intro m
    have hm_meas : IsMeasurableSeqPolicy (factoredGroupPolicy (fun n ↦ π_agent n m)) :=
      isMeasurableSeqPolicy_factoredGroupPolicy _ (fun n ↦ hπ_agent n m)
    have hp_meas : IsMeasurablePolicy
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le) :=
      isMeasurablePolicy_prefixJointPMF _ (fun m' ↦
        isMeasurableSeqPolicy_factoredGroupPolicy _ (fun n ↦ hπ_agent n m')) m.1 m.2.le
    rw [measLemma2_invariant_optimal_value continuousEnvKernel continuousChannelMeasure
      (by norm_num) (by norm_num) m (onlyGroupReward benchmarkSRBDecomposition m)
      (fun a_m ↦ measurable_onlyGroupReward_channelState benchmarkSRBDecomposition m a_m)
      (hint m) _ hp_meas _ hm_meas]
    have hmarg : marginalGroupPolicy
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
        (factoredGroupPolicy (fun n ↦ π_agent n m)) =
        fun _ ↦ PMF.pure (benchmarkDecomposedAction m) := by
      funext s; rw [marginalGroupPolicy_apply, hfact_pure, PMF.bind_const]
    have hmarg_meas : IsMeasurablePolicy (marginalGroupPolicy
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
        (factoredGroupPolicy (fun n ↦ π_agent n m))) := by
      rw [hmarg]; exact isMeasurablePolicy_const _
    let _ : MeasurableSpace (GroupSRBAction benchmarkSRBDecomposition m) := ⊤
    have hint_marg : Integrable (fun s ↦ ∑ a_m : GroupSRBAction benchmarkSRBDecomposition m,
        (marginalGroupPolicy (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m'))
          m.1 m.2.le) (factoredGroupPolicy (fun n ↦ π_agent n m)) s a_m).toReal *
          onlyGroupReward benchmarkSRBDecomposition m s a_m)
        (measDiscountedOccupancy (measExoKernel _ continuousEnvKernel) continuousChannelMeasure
          (marginalGroupPolicy (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m'))
            m.1 m.2.le) (factoredGroupPolicy (fun n ↦ π_agent n m))) (1 / 2)) := by
      rw [measDiscountedOccupancy_exoKernel_eq]
      exact ccw_integrable_policyAvg _ _ hmarg_meas (hint m)
    rw [measRL2Objective_def, measProposition1_discounted_to_avg _ _ _ (by norm_num) (by norm_num) _
      hint_marg, measDiscountedOccupancy_exoKernel_eq, measRL2OptimalValue_def,
      measOccupancyExpect_def, continuousEnvKernel_exoOccupancy]
    congr 1
    rw [continuousChannelMeasure,
      integral_map measurable_continuousChannelState.aemeasurable
        (measurable_policyAvg _ hmarg_meas
          (fun a_m ↦ measurable_onlyGroupReward_channelState benchmarkSRBDecomposition m a_m)
          ).aestronglyMeasurable,
      integral_map measurable_continuousChannelState.aemeasurable ?_]
    · refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
      dsimp only
      rw [hmarg, Finset.sum_eq_single (benchmarkDecomposedAction m)]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        refine le_antisymm ?_ ?_
        · exact Finset.le_sup' (fun a_m ↦ onlyGroupReward benchmarkSRBDecomposition m
            (continuousChannelState t) a_m) (Finset.mem_univ _)
        · exact Finset.sup'_le _ _ fun a_m _ ↦ continuous_onlyGroupReward_le_decomposed ht a_m
      · intro a_m _ hne; simp [PMF.pure_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · classical
      have hsup_eq : (fun s : ChannelState (Fin 2) (Fin 2) (Fin 2) ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun a_m ↦ onlyGroupReward benchmarkSRBDecomposition m s a_m)) =
          fun s ↦ ⨆ a_m : GroupSRBAction benchmarkSRBDecomposition m,
            onlyGroupReward benchmarkSRBDecomposition m s a_m := by
        funext s
        exact (Finset.sup'_eq_csSup_image _ _ _).trans (by
          rw [Finset.coe_univ, Set.image_univ]; rfl)
      rw [hsup_eq]
      exact (Measurable.iSup fun a_m ↦ measurable_onlyGroupReward_channelState
        benchmarkSRBDecomposition m a_m).aestronglyMeasurable
  have hopt_bs := (channelState_tnNtn_theorem1_optimality_preservation_bsFactored
    benchmarkSRBDecomposition continuousEnvKernel continuousChannelMeasure (by norm_num)
    (by norm_num) hint π_agent hπ_agent).mp hopt_rl2
  have hopt_all := (channelState_tnNtn_theorem1_optimality_preservation_all_policies
    benchmarkSRBDecomposition continuousEnvKernel continuousChannelMeasure (by norm_num)
    (by norm_num) hint (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
    (fun m ↦ isMeasurableSeqPolicy_factoredGroupPolicy _ (fun n ↦ hπ_agent n m))).mp hopt_rl2
  have hobj_pos : 0 < measRL1Objective continuousEnvKernel continuousChannelMeasure (1 / 2)
      (globalReward benchmarkSRBDecomposition)
      (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) := by
    have hcomp_meas : IsMeasurablePolicy
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) := by
      rw [hcomp_pure]; exact isMeasurablePolicy_const _
    let _ : MeasurableSpace (FullAction (GroupSRBAction benchmarkSRBDecomposition)) := ⊤
    have hint_g : Integrable (fun s ↦ ∑ a : FullAction (GroupSRBAction benchmarkSRBDecomposition),
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) s a).toReal *
          globalReward benchmarkSRBDecomposition s a)
        (measDiscountedOccupancy (measExoKernel _ continuousEnvKernel) continuousChannelMeasure
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) (1 / 2)) := by
      rw [measDiscountedOccupancy_exoKernel_eq]
      exact ccw_integrable_policyAvg _ _ hcomp_meas
        (fun a ↦ by
          have heq : (fun s ↦ globalReward benchmarkSRBDecomposition s a) =
              fun s ↦ onlyGroupReward benchmarkSRBDecomposition 0 s (a 0) +
                onlyGroupReward benchmarkSRBDecomposition 1 s (a 1) :=
            funext fun s ↦ by
              rw [claim1_reward_decomposition benchmarkSRBDecomposition s a, Fin.sum_univ_two]
          rw [heq]; exact (hint 0 (a 0)).add (hint 1 (a 1)))
    rw [measRL1Objective_def, measProposition1_discounted_to_avg _ _ _ (by norm_num) (by norm_num) _
      hint_g, measDiscountedOccupancy_exoKernel_eq, measOccupancyExpect_def,
      continuousEnvKernel_exoOccupancy]
    refine mul_pos (by norm_num) ?_
    rw [continuousChannelMeasure,
      integral_map measurable_continuousChannelState.aemeasurable
        (measurable_policyAvg _ hcomp_meas
          (fun a ↦ measurable_globalReward_channelState benchmarkSRBDecomposition a)
          ).aestronglyMeasurable]
    have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (2 : ℝ) 3)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hge : ∀ t ∈ Set.Icc (2 : ℝ) 3, Real.logb 2 5 ≤
        ∑ a : FullAction (GroupSRBAction benchmarkSRBDecomposition),
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
            (continuousChannelState t) a).toReal *
            globalReward benchmarkSRBDecomposition (continuousChannelState t) a := by
      intro t ht
      rw [hcomp_pure, Finset.sum_eq_single benchmarkDecomposedAction]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
          claim1_reward_decomposition, Fin.sum_univ_two]
        have h0 : onlyGroupReward benchmarkSRBDecomposition 0 (continuousChannelState t)
            (benchmarkDecomposedAction 0) = (1 / 2) * Real.logb 2 (1 + t ^ 2) := by
          rw [continuous_onlyGroupReward_cases, benchmarkDecomposedAction_self 0 (ccw_mem_srb 0 0),
            benchmarkDecomposedAction_ne (by decide : (1 : Fin 2) ≠ 0) (ccw_mem_srb 1 0)]
          simp
        have h1 : onlyGroupReward benchmarkSRBDecomposition 1 (continuousChannelState t)
            (benchmarkDecomposedAction 1) = (1 / 2) * Real.logb 2 (1 + t ^ 2) := by
          rw [continuous_onlyGroupReward_cases, benchmarkDecomposedAction_self 1 (ccw_mem_srb 1 1),
            benchmarkDecomposedAction_ne (by decide : (0 : Fin 2) ≠ 1) (ccw_mem_srb 0 1)]
          simp
        rw [h0, h1]
        have hg4 : 4 ≤ t ^ 2 := by nlinarith [ht.1]
        have hlog : Real.logb 2 5 ≤ Real.logb 2 (1 + t ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
        linarith
      · intro a _ hne; simp [PMF.pure_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hint_comp : Integrable (fun t ↦ ∑ a,
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
          (continuousChannelState t) a).toReal *
          globalReward benchmarkSRBDecomposition (continuousChannelState t) a)
        (volume.restrict (Set.Icc (2 : ℝ) 3)) := by
      have hint_g' := hint_g
      rw [measDiscountedOccupancy_exoKernel_eq, continuousEnvKernel_exoOccupancy,
        continuousChannelMeasure] at hint_g'
      change Integrable ((fun s ↦ ∑ a,
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)) s a).toReal *
          globalReward benchmarkSRBDecomposition s a) ∘ continuousChannelState)
        (volume.restrict (Set.Icc (2 : ℝ) 3))
      rw [← integrable_map_measure
        (measurable_policyAvg _ hcomp_meas
          (fun a ↦ measurable_globalReward_channelState benchmarkSRBDecomposition a)
          ).aestronglyMeasurable
        measurable_continuousChannelState.aemeasurable]
      exact hint_g'
    have hconst_int : Integrable (fun _ : ℝ ↦ Real.logb 2 5)
        (volume.restrict (Set.Icc (2 : ℝ) 3)) := integrable_const _
    have hint_le : ∫ _ : ℝ, Real.logb 2 5 ∂(volume.restrict (Set.Icc (2 : ℝ) 3)) ≤
        ∫ t : ℝ, ∑ a,
          (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
            (continuousChannelState t) a).toReal *
            globalReward benchmarkSRBDecomposition (continuousChannelState t) a
          ∂(volume.restrict (Set.Icc (2 : ℝ) 3)) :=
      integral_mono_ae hconst_int hint_comp ((ae_restrict_mem measurableSet_Icc).mono hge)
    have hpos5 : 0 < ∫ _ : ℝ, Real.logb 2 5 ∂(volume.restrict (Set.Icc (2 : ℝ) 3)) := by
      rw [integral_const, smul_eq_mul, Measure.real_def]
      simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, Real.volume_Icc,
        show (3 : ℝ) - 2 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
      exact Real.logb_pos (by norm_num) (by norm_num)
    exact lt_of_lt_of_le hpos5 hint_le
  have hqos_ae : ∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
      ∀ᵐ s ∂continuousChannelMeasure,
        qosCost benchmarkSRBDecomposition s benchmarkDecomposedAction k n = 0 := by
    intro n k hk
    rw [benchmarkTNNTNSystem_users] at hk
    rcases Finset.mem_singleton.mp hk with rfl
    change ∀ᵐ s ∂continuousChannelMeasure,
      qosCost benchmarkSRBDecomposition s benchmarkDecomposedAction k k ∈ ({0} : Set ℝ)
    rw [continuousChannelMeasure,
      ae_map_iff measurable_continuousChannelState.aemeasurable
        (measurable_qosCost_channelState benchmarkSRBDecomposition
          benchmarkDecomposedAction k k (MeasurableSet.singleton 0))]
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_
    change qosCost benchmarkSRBDecomposition (continuousChannelState t)
      benchmarkDecomposedAction k k = 0
    rw [qosCost_eq_zero_iff, userTotalRate_def, benchmarkTNNTNSystem_qosThreshold,
      benchmarkTNNTNSystem_subchannels]
    have hge : achievableRate benchmarkTNNTNSystem (continuousChannelState t)
        (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) k k k ≤
        ∑ f ∈ (Finset.univ : Finset (Fin 2)),
          achievableRate benchmarkTNNTNSystem (continuousChannelState t)
            (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) k k f :=
      Finset.single_le_sum
        (fun f _ ↦ achievableRate_nonneg benchmarkTNNTNSystem (continuousChannelState t)
          (fun k' l f' ↦ by
            rw [inducedPower_def]
            exact Finset.sum_nonneg fun m _ ↦
              srbPower_nonneg benchmarkSRBDecomposition (benchmarkDecomposedAction m) k' l f')
          k k f)
        (Finset.mem_univ k)
    have hmem : k ∈ benchmarkSRBDecomposition.srb k k := ccw_mem_srb k k
    have hrate_eq : achievableRate benchmarkTNNTNSystem (continuousChannelState t)
        (inducedPower benchmarkSRBDecomposition benchmarkDecomposedAction) k k k =
        Real.logb 2 (1 + t ^ 2) := by
      rw [achievableRate_srb_eq_of_mem_srb benchmarkSRBDecomposition _ _ hmem k,
        continuous_rate_on_real]
      have hself : (benchmarkDecomposedAction k k ⟨k, hmem⟩).isSome = true := by
        rw [benchmarkDecomposedAction_self k hmem]; rfl
      have hother : (benchmarkDecomposedAction k (1 - k)
          ⟨k, ccw_mem_srb (1 - k) k⟩).isSome = false := by
        have hne : (1 - k : Fin 2) ≠ k := by fin_cases k <;> decide
        rw [benchmarkDecomposedAction_ne hne]; rfl
      simp [hself, hother]
    have hg4 : 4 ≤ t ^ 2 := by nlinarith [ht.1]
    have hlog : (1 / 2 : ℝ) ≤ Real.logb 2 (1 + t ^ 2) := by
      have h1 : Real.logb 2 2 ≤ Real.logb 2 (1 + t ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      rw [Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    linarith
  have hqos_occ : ∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
      measOccupancyExpect
        (measExoOccupancy continuousEnvKernel continuousChannelMeasure (1 / 2))
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)))
        (fun s a ↦ qosCost benchmarkSRBDecomposition s a k n) = 0 := by
    intro n k hk
    rw [measOccupancyExpect_def, continuousEnvKernel_exoOccupancy, hcomp_pure]
    refine integral_eq_zero_of_ae ((hqos_ae n k hk).mono fun s hs ↦ ?_)
    dsimp only
    rw [Finset.sum_eq_single benchmarkDecomposedAction]
    · simp [hs]
    · intro a _ hne; simp [PMF.pure_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hqos_supp : ∀ n : Fin 2, ∀ k ∈ benchmarkTNNTNSystem.users n,
      ∀ᵐ s ∂continuousChannelMeasure, ∀ a,
        0 < (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
          s a).toReal →
        qosCost benchmarkSRBDecomposition s a k n = 0 := by
    intro n k hk
    refine (hqos_ae n k hk).mono fun s hs a ha ↦ ?_
    rw [hcomp_pure, PMF.pure_apply] at ha
    by_cases heq : a = benchmarkDecomposedAction
    · rwa [heq]
    · simp [heq] at ha
  exact ⟨continuousChannelMeasure_singleton, hint, ⟨π_agent, hπ_agent, hopt_rl2, hopt_bs,
    hopt_all, hobj_pos, hqos_occ, hqos_supp⟩⟩

end ContinuousChannelWitness

/-! ### 3. Coupled-Constraint Counterexample for Lemma 2 and Theorem 1 (Exogenous Transitions) -/

section CoupledConstraintCounterexample

private abbrev BoolSeqA : Fin 2 → Type := fun _ ↦ Bool

private lemma ccw_tsum_half_pow : (∑' t : ℕ, ((1 : ℝ) / 2) ^ t) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Exogenous uniform `Bool` transition kernel for the coupled-constraint counterexample. -/
def coupledExoKernel : Bool → PMF Bool :=
  fun _ ↦ PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem coupledExoKernel_def (s : Bool) :
    coupledExoKernel s = PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      rw [Fintype.sum_bool, ← two_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := by rfl

theorem coupledExoKernel_apply (s b : Bool) : coupledExoKernel s b = (2 : ℝ≥0∞)⁻¹ := by rfl

/-- Decoupled group rewards for the coupled-constraint counterexample: group `0` earns `1` for
action `true` and group `1` earns `2` for action `true`. -/
def coupledGroupReward : Fin 2 → Bool → Bool → ℝ
  | ⟨0, _⟩ => fun _ a₀ ↦ if a₀ then 1 else 0
  | ⟨1, _⟩ => fun _ a₁ ↦ if a₁ then 2 else 0

theorem coupledGroupReward_zero (s a₀ : Bool) :
    coupledGroupReward 0 s a₀ = if a₀ then 1 else 0 := by rfl

theorem coupledGroupReward_one (s a₁ : Bool) :
    coupledGroupReward 1 s a₁ = if a₁ then 2 else 0 := by rfl

theorem coupledGroupReward_def (m : Fin 2) (s a : Bool) :
    coupledGroupReward m s a = if a then (if m = 0 then (1 : ℝ) else 2) else 0 := by
  fin_cases m <;> rfl

/-- Additive global reward for the coupled-constraint counterexample. -/
def coupledGlobalReward (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) : ℝ :=
  ∑ m : Fin 2, coupledGroupReward m s (a m)

theorem coupledGlobalReward_def (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    coupledGlobalReward s a = ∑ m : Fin 2, coupledGroupReward m s (a m) := by rfl

/-- Coupled stepwise constraint cost `1{a 0 ∧ a 1}` forbidding both groups from playing `true`. -/
def coupledCost (_ : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) : ℝ :=
  if a 0 && a 1 then 1 else 0

theorem coupledCost_def (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    coupledCost s a = if a 0 && a 1 then 1 else 0 := by rfl

theorem coupledCost_apply (s : Bool) (a : FullAction (fun _ : Fin 2 ↦ Bool)) :
    coupledCost s a = if a 0 && a 1 then 1 else 0 := by rfl

private lemma ccw_pairSeq_zero (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) {h : 0 < 2} :
    pairSeqPolicy π₀ π₁ ⟨0, h⟩ = π₀ :=
  pairSeqPolicy_zero π₀ π₁

private lemma ccw_pairSeq_one (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) {h : 1 < 2} :
    pairSeqPolicy π₀ π₁ ⟨1, h⟩ = π₁ :=
  pairSeqPolicy_one π₀ π₁

private lemma ccw_prefix1 (π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0)
    (π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1) (b₀ : Bool)
    (hπ₀ : ∀ s a, π₀ s a = PMF.pure b₀) (s : Bool) :
    prefixJointPMF (pairSeqPolicy π₀ π₁) 1 (by decide) s =
      PMF.pure (fun _ ↦ b₀ : PrefixAction BoolSeqA (by decide : 1 ≤ 2)) := by
  rw [prefixJointPMF_succ, prefixJointPMF_zero, PMF.pure_bind, ccw_pairSeq_zero, hπ₀,
    PMF.pure_map]
  congr 1; funext i
  have hi : i = 0 := by fin_cases i; rfl
  subst hi
  exact snocPrefix_last (A := BoolSeqA) (by decide : 0 + 1 ≤ 2) (fun j ↦ Fin.elim0 j) b₀

private lemma coupled_eval_pure (b₀ b₁ : Bool) :
    rl1Objective coupledExoKernel (PMF.pure false) (1 / 2) coupledGlobalReward
        (composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁))) =
      2 * ((if b₀ then (1 : ℝ) else 0) + (if b₁ then 2 else 0)) := by
  have hcomp : composedJointPolicy (pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁)) =
      fun _ ↦ PMF.pure (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁) := by
    funext s; ext a
    simp only [composedJointPolicy_apply]
    rw [prefixJointPMF_succ_apply]
    have h0 : prefixJointPMF (pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁)) 1
        (by decide) s = PMF.pure (fun _ ↦ b₀ : PrefixAction BoolSeqA (by decide : 1 ≤ 2)) :=
      ccw_prefix1 _ _ b₀ (fun _ _ ↦ rfl) s
    rw [h0, ccw_pairSeq_one, PMF.pure_apply, PMF.pure_apply, PMF.pure_apply]
    by_cases ha : a = fun m : Fin 2 ↦ if m = 0 then b₀ else b₁
    · subst ha
      have hd : dropLastPrefix (A := BoolSeqA) (by decide : 1 + 1 ≤ 2)
          (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁) = fun _ ↦ b₀ := by
        funext i; rw [dropLastPrefix_apply]; fin_cases i; rfl
      simp [hd, Fin.last]
    · simp only [ha, ↓reduceIte]
      by_cases hd : dropLastPrefix (A := BoolSeqA) (by decide : 1 + 1 ≤ 2) a = fun _ ↦ b₀
      · have h1 : a 1 ≠ b₁ := by
          intro h1eq; apply ha; funext m; fin_cases m
          · have h0' := congrFun hd 0; rw [dropLastPrefix_apply] at h0'; exact h0'
          · exact h1eq
        simp [hd, Fin.last, h1]
      · simp [hd]
  rw [rl1Objective_apply, hcomp, discountedExpect_apply]
  have hst : ∀ t : ℕ, stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
      (fun _ ↦ PMF.pure (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁)) coupledGlobalReward t =
      (if b₀ then (1 : ℝ) else 0) + (if b₁ then 2 else 0) := by
    intro t
    rw [stageExpect_apply]
    have hsum1 : ∀ s : Bool, ∑ a : FullAction (fun _ : Fin 2 ↦ Bool),
        (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
          (fun _ ↦ PMF.pure (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁)) t s).toReal *
          ((PMF.pure (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁)) a).toReal *
          coupledGlobalReward s a =
        (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
          (fun _ ↦ PMF.pure (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁)) t s).toReal *
          ((if b₀ then (1 : ℝ) else 0) + (if b₁ then 2 else 0)) := by
      intro s
      rw [Finset.sum_eq_single (fun m : Fin 2 ↦ if m = 0 then b₀ else b₁)]
      · simp [coupledGlobalReward, coupledGroupReward, Fin.sum_univ_two]
      · intro a _ hne; simp [PMF.pure_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum1, ← Finset.sum_mul]
    rw [PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hst]
  rw [tsum_mul_right, ccw_tsum_half_pow]

private lemma coupled_rl2_pure (b₀ b₁ : Bool) (m : Fin 2) :
    rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) m (coupledGroupReward m)
        (prefixJointPMF (pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁))
          m.1 m.2.le)
        ((pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁)) m) =
      2 * (if (if m = 0 then b₀ else b₁) then (if m = 0 then (1 : ℝ) else 2) else 0) := by
  let πBar := pairSeqPolicy (fun _ _ ↦ PMF.pure b₀) (fun _ _ ↦ PMF.pure b₁)
  change rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) m (coupledGroupReward m)
      (prefixJointPMF πBar m.1 m.2.le) (πBar m) = _
  rw [rl2Objective_apply, discountedExpect_apply]
  have hm : ∀ s : Bool, marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s =
      PMF.pure (if m = 0 then b₀ else b₁) := by
    intro s; fin_cases m
    · simp [marginalGroupPolicy_apply, πBar]
    · have hp1 : prefixJointPMF πBar 1 (by decide) s =
          PMF.pure (fun _ ↦ b₀ : PrefixAction BoolSeqA (by decide : 1 ≤ 2)) :=
        ccw_prefix1 _ _ b₀ (fun _ _ ↦ rfl) s
      rw [marginalGroupPolicy_apply]
      dsimp only [Fin.isValue]
      rw [hp1, PMF.pure_bind]
      simp [πBar]
  have hst : ∀ t : ℕ, stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
      (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m))
      (coupledGroupReward m) t =
      if (if m = 0 then b₀ else b₁) then (if m = 0 then (1 : ℝ) else 2) else 0 := by
    intro t
    rw [stageExpect_apply]
    have hs1 : ∀ s : Bool, ∑ a : Bool,
        (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
          (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m)) t s).toReal *
          (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s a).toReal *
          coupledGroupReward m s a =
        (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
          (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m)) t s).toReal *
          (if (if m = 0 then b₀ else b₁) then (if m = 0 then (1 : ℝ) else 2) else 0) := by
      intro s; rw [hm s, Fintype.sum_bool]
      fin_cases m <;> cases b₀ <;> cases b₁ <;> simp [coupledGroupReward, PMF.pure_apply]
    simp_rw [hs1, ← Finset.sum_mul]
    rw [PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hst]
  rw [tsum_mul_right, ccw_tsum_half_pow]

/-- **Coupled-constraint counterexample for Lemma 2 and Theorem 1 under exogenous transitions**:
even with an exogenous transition kernel `coupledExoKernel`, `μ = PMF.pure false`, `γ = 1 / 2`,
and decoupled group rewards `coupledGroupReward` satisfying Assumptions 1 and 2, enforcing the
coupled stepwise constraint `coupledCost s a ≤ 0` (`¬ (a 0 ∧ a 1)`) breaks both Lemma 2 and
Theorem 1:
1. **Constrained Lemma 2 fails**: group `1`'s constrained-optimal RL2 value is `4` given
   `π₀ ≡ false` versus `0` given `π₀ ≡ true` (`4 ≠ 0`).
2. **Constrained Theorem 1 fails (under both coordinatewise/Nash and sequential/Stackelberg
   readings)**: `(π₀ ≡ true, π₁ ≡ false)` is feasible (`RL1 = 2`), `π₁ ≡ false` is
   constrained-optimal for group `1` given `π₀ ≡ true`, and `π₀ ≡ true` maximizes group `0`'s
   RL2 objective over **all** feasible profiles `(π₀, π₁)` (in particular given `π₁ ≡ false`), yet
   `(π₀ ≡ false, π₁ ≡ true)` is also feasible and achieves strictly higher RL1 value (`4 > 2`). -/
theorem counterexample_constrained_lemma2_theorem1_exogenous :
    let IsStepFeas : (Bool → PMF (FullAction (fun _ : Fin 2 ↦ Bool))) → Prop :=
      fun π ↦ ∀ s a, 0 < (π s a).toReal → coupledCost s a ≤ 0
    let π₀_zero : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0 := fun _ _ ↦ PMF.pure false
    let π₀_one : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0 := fun _ _ ↦ PMF.pure true
    let π₁_zero : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1 := fun _ _ ↦ PMF.pure false
    let π₁_one : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1 := fun _ _ ↦ PMF.pure true
    SatisfiesRewardDecomposition coupledGlobalReward coupledGroupReward ∧
    IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_zero π₁_one)) ∧
    IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_one π₁_zero)) ∧
    (∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
      IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_zero π₁)) →
      rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁ ≤
        rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_zero π₁_one) 1 (by decide)) π₁_one) ∧
    (∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
      IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_one π₁)) →
      rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_one π₁) 1 (by decide)) π₁ ≤
        rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_one π₁_zero) 1 (by decide)) π₁_zero) ∧
    rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
        (prefixJointPMF (pairSeqPolicy π₀_zero π₁_one) 1 (by decide)) π₁_one = 4 ∧
    rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
        (prefixJointPMF (pairSeqPolicy π₀_one π₁_zero) 1 (by decide)) π₁_zero = 0 ∧
    (∀ π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0,
      ∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
        IsStepFeas (composedJointPolicy (pairSeqPolicy π₀ π₁)) →
        rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 0 (coupledGroupReward 0)
            (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀ ≤
          rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 0 (coupledGroupReward 0)
            (prefixJointPMF (pairSeqPolicy π₀_one π₁_zero) 0 (by decide)) π₀_one) ∧
    rl1Objective coupledExoKernel (PMF.pure false) (1 / 2) coupledGlobalReward
        (composedJointPolicy (pairSeqPolicy π₀_one π₁_zero)) <
      rl1Objective coupledExoKernel (PMF.pure false) (1 / 2) coupledGlobalReward
        (composedJointPolicy (pairSeqPolicy π₀_zero π₁_one)) := by
  intro IsStepFeas π₀_zero π₀_one π₁_zero π₁_one
  have hdec : SatisfiesRewardDecomposition coupledGlobalReward coupledGroupReward :=
    satisfiesRewardDecomposition_iff.mpr fun _ _ ↦ rfl
  have hfeas01 : IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_zero π₁_one)) := by
    intro s a hpos
    rw [composedJointPolicy_apply, prefixJointPMF_succ_apply] at hpos
    have h0 : prefixJointPMF (pairSeqPolicy π₀_zero π₁_one) 1 (by decide) s =
        PMF.pure (fun _ ↦ false : PrefixAction BoolSeqA (by decide : 1 ≤ 2)) :=
      ccw_prefix1 π₀_zero π₁_one false (fun _ _ ↦ rfl) s
    rw [h0, PMF.pure_apply] at hpos
    by_cases hd : dropLastPrefix (A := BoolSeqA) (by decide : 1 + 1 ≤ 2) a = fun _ ↦ false
    · have ha0 : a 0 = false := by
        have h0' := congrFun hd 0
        rw [dropLastPrefix_apply] at h0'
        exact h0'
      simp [coupledCost, ha0]
    · simp [hd] at hpos
  have hfeas10 : IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_one π₁_zero)) := by
    intro s a hpos
    rw [composedJointPolicy_apply, prefixJointPMF_succ_apply] at hpos
    have h1 : pairSeqPolicy π₀_one π₁_zero ⟨1, by decide⟩ s (dropLastPrefix (by decide) a)
        (a (Fin.last 1)) = PMF.pure false (a 1) := by
      rw [ccw_pairSeq_one]; rfl
    rw [h1, PMF.pure_apply] at hpos
    by_cases ha1 : a 1 = false
    · simp [coupledCost, ha1]
    · simp [ha1] at hpos
  have hval01_1 : rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
      (prefixJointPMF (pairSeqPolicy π₀_zero π₁_one) 1 (by decide)) π₁_one = 4 := by
    simpa [π₀_zero, π₁_one] using (coupled_rl2_pure false true 1).trans (by norm_num)
  have hval10_1 : rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
      (prefixJointPMF (pairSeqPolicy π₀_one π₁_zero) 1 (by decide)) π₁_zero = 0 := by
    simpa [π₀_one, π₁_zero] using coupled_rl2_pure true false 1
  have hval10_0 : rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 0 (coupledGroupReward 0)
      (prefixJointPMF (pairSeqPolicy π₀_one π₁_zero) 0 (by decide)) π₀_one = 2 := by
    simpa [π₀_one, π₁_zero] using coupled_rl2_pure true false 0
  have hopt1_under_0 : ∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
      IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_zero π₁)) →
      rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁ ≤ 4 := by
    intro π₁ _
    rw [rl2Objective_apply, discountedExpect_apply]
    have hstage : ∀ t : ℕ, stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
        (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁)
        (coupledGroupReward 1) t ≤ 2 := by
      intro t; rw [stageExpect_apply]
      have hs : ∀ s : Bool, ∑ a : Bool,
          (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁)
            t s).toReal *
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide))
              π₁ s a).toReal * coupledGroupReward 1 s a ≤
          2 * (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁)
            t s).toReal := by
        intro s; rw [Fintype.sum_bool]
        have hsum_p : (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
            (by decide)) π₁ s false).toReal +
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
              (by decide)) π₁ s true).toReal = 1 := by
          have h := PMF.sum_toReal_eq_one (marginalGroupPolicy (prefixJointPMF
            (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁ s)
          rwa [Fintype.sum_bool, add_comm] at h
        simp only [coupledGroupReward, Bool.false_eq_true, ↓reduceIte, mul_zero]
        have hf_nn : 0 ≤ (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
            (by decide)) π₁ s false).toReal := ENNReal.toReal_nonneg
        have hle : (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
            (by decide)) π₁ s true).toReal ≤ 1 := by linarith
        have hs_nn : 0 ≤ (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁)
            t s).toReal := ENNReal.toReal_nonneg
        nlinarith
      calc
        ∑ s : Bool, ∑ a : Bool, _ ≤ ∑ s : Bool, 2 * (stateDistAt (exoKernel coupledExoKernel)
            (PMF.pure false) (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
              (by decide)) π₁) t s).toReal := Finset.sum_le_sum fun s _ ↦ hs s
        _ = 2 * ∑ s : Bool, (stateDistAt (exoKernel coupledExoKernel)
            (PMF.pure false) (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1
              (by decide)) π₁) t s).toReal := (Finset.mul_sum _ _ _).symm
        _ = 2 := by rw [PMF.sum_toReal_eq_one, mul_one]
    calc
      ∑' t : ℕ, ((1 : ℝ) / 2) ^ t * stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
          (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_zero π₁) 1 (by decide)) π₁)
          (coupledGroupReward 1) t
        ≤ ∑' t : ℕ, ((1 : ℝ) / 2) ^ t * 2 := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_)
            (summable_pow_mul_stageExpect _ _ _ (by norm_num) (by norm_num) _)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right 2)
          exact mul_le_mul_of_nonneg_left (hstage t)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t)
      _ = 4 := by rw [tsum_mul_right, ccw_tsum_half_pow]; norm_num
  have hopt1_under_1 : ∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
      IsStepFeas (composedJointPolicy (pairSeqPolicy π₀_one π₁)) →
      rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 1 (coupledGroupReward 1)
          (prefixJointPMF (pairSeqPolicy π₀_one π₁) 1 (by decide)) π₁ ≤ 0 := by
    intro π₁ hfeas
    have hzero : ∀ s : Bool,
        marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_one π₁) 1 (by decide)) π₁ s true =
          0 := by
      intro s
      have hp1 : prefixJointPMF (pairSeqPolicy π₀_one π₁) 1 (by decide) s =
          PMF.pure (fun _ ↦ true : PrefixAction BoolSeqA (by decide : 1 ≤ 2)) :=
        ccw_prefix1 π₀_one π₁ true (fun _ _ ↦ rfl) s
      rw [marginalGroupPolicy_apply, hp1, PMF.pure_bind]
      by_contra hne
      have hpos_m : 0 < (π₁ s (fun _ ↦ true) true).toReal :=
        ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
      let a_bad : FullAction (fun _ : Fin 2 ↦ Bool) := fun _ ↦ true
      have hpos_j : 0 < (composedJointPolicy (pairSeqPolicy π₀_one π₁) s a_bad).toReal := by
        rw [composedJointPolicy_apply, prefixJointPMF_succ_apply, hp1, ccw_pairSeq_one]
        have hd : dropLastPrefix (A := BoolSeqA) (by decide : 1 + 1 ≤ 2) a_bad =
            fun _ ↦ true := by
          funext i; rw [dropLastPrefix_apply]
        have hlast : a_bad (Fin.last 1) = true := rfl
        rw [hd, hlast, PMF.pure_apply_self, one_mul]
        exact hpos_m
      have hbad := hfeas s a_bad hpos_j
      simp [coupledCost, a_bad] at hbad
      norm_num at hbad
    rw [rl2Objective_apply, discountedExpect_apply]
    have h0 : ∀ t : ℕ, stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
        (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀_one π₁) 1 (by decide)) π₁)
        (coupledGroupReward 1) t = 0 := by
      intro t; rw [stageExpect_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Fintype.sum_bool, hzero s]
      simp [coupledGroupReward]
    simp_rw [h0]
    simp
  have hopt0_all : ∀ π₀ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 0,
      ∀ π₁ : SeqGroupPolicy Bool (fun _ : Fin 2 ↦ Bool) 1,
        IsStepFeas (composedJointPolicy (pairSeqPolicy π₀ π₁)) →
        rl2Objective coupledExoKernel (PMF.pure false) (1 / 2) 0 (coupledGroupReward 0)
            (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀ ≤ 2 := by
    intro π₀ π₁ _
    rw [rl2Objective_apply, discountedExpect_apply]
    have hstage : ∀ t : ℕ, stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
        (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀)
        (coupledGroupReward 0) t ≤ 1 := by
      intro t; rw [stageExpect_apply]
      have hs : ∀ s : Bool, ∑ a : Bool,
          (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀)
            t s).toReal *
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide))
              π₀ s a).toReal * coupledGroupReward 0 s a ≤
          (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀)
            t s).toReal := by
        intro s; rw [Fintype.sum_bool]
        have hsum_p : (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0
            (by decide)) π₀ s false).toReal +
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0
              (by decide)) π₀ s true).toReal = 1 := by
          have h := PMF.sum_toReal_eq_one (marginalGroupPolicy (prefixJointPMF
            (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀ s)
          rwa [Fintype.sum_bool, add_comm] at h
        simp only [coupledGroupReward, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one]
        have hf_nn : 0 ≤ (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0
            (by decide)) π₀ s false).toReal := ENNReal.toReal_nonneg
        have hle : (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0
            (by decide)) π₀ s true).toReal ≤ 1 := by linarith
        have hs_nn : 0 ≤ (stateDistAt (exoKernel coupledExoKernel) (PMF.pure false)
            (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀)
            t s).toReal := ENNReal.toReal_nonneg
        nlinarith
      calc
        ∑ s : Bool, ∑ a : Bool, _ ≤ ∑ s : Bool, (stateDistAt (exoKernel coupledExoKernel)
            (PMF.pure false) (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0
              (by decide)) π₀) t s).toReal := Finset.sum_le_sum fun s _ ↦ hs s
        _ = 1 := PMF.sum_toReal_eq_one _
    calc
      ∑' t : ℕ, ((1 : ℝ) / 2) ^ t * stageExpect (exoKernel coupledExoKernel) (PMF.pure false)
          (marginalGroupPolicy (prefixJointPMF (pairSeqPolicy π₀ π₁) 0 (by decide)) π₀)
          (coupledGroupReward 0) t
        ≤ ∑' t : ℕ, ((1 : ℝ) / 2) ^ t := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_)
            (summable_pow_mul_stageExpect _ _ _ (by norm_num) (by norm_num) _)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          simpa using mul_le_mul_of_nonneg_left (hstage t)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t)
      _ = 2 := ccw_tsum_half_pow
  have hlt : rl1Objective coupledExoKernel (PMF.pure false) (1 / 2) coupledGlobalReward
      (composedJointPolicy (pairSeqPolicy π₀_one π₁_zero)) <
      rl1Objective coupledExoKernel (PMF.pure false) (1 / 2) coupledGlobalReward
        (composedJointPolicy (pairSeqPolicy π₀_zero π₁_one)) := by
    rw [coupled_eval_pure true false, coupled_eval_pure false true]
    norm_num
  refine ⟨hdec, hfeas01, hfeas10, ?_, ?_, hval01_1, hval10_1, ?_, hlt⟩
  · intro π₁ hfeas; rw [hval01_1]; exact hopt1_under_0 π₁ hfeas
  · intro π₁ hfeas; rw [hval10_1]; exact hopt1_under_1 π₁ hfeas
  · intro π₀ π₁ hfeas; rw [hval10_0]; exact hopt0_all π₀ π₁ hfeas

end CoupledConstraintCounterexample

end Papers.arxiv_2601_13883
