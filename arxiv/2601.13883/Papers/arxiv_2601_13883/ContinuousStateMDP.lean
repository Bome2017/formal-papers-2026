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
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# General Measurable-State Extension (Continuous Channel State Spaces)

Extends Proposition 1, Lagrangian relaxation, Lemma 1, Lemma 2, and Theorem 1 (Optimality
Preservation) from finite state spaces (`[Fintype S]`) to general measurable state spaces
(`[MeasurableSpace S]`) using `MeasureTheory.Measure` and `ProbabilityTheory.Kernel`
(`Mainfile.tex:96, 121–132, 169–210, 237, 262, 273–311`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Direct specializations to `ChannelState` and an atomless
continuous CSI witness are established in `Papers/arxiv_2601_13883/ContinuousChannelWitness.lean`.

## Main declarations

- **Measurable structure on continuous `ChannelState`**: `channelStateEquiv`,
  `instMeasurableSpaceChannelState`, `measurable_channelStateEquiv`, `measurable_channelCoeff`,
  `measurable_channelState_gain`, `measurable_interBSInterference_channelState`,
  `measurable_subchannelSINR_channelState`, `measurable_achievableRate_channelState`,
  `measurable_userTotalRate_channelState`, `measurable_globalReward_channelState`,
  `measurable_onlyGroupReward_channelState`, `measurable_qosCost_channelState`.
- **Measurable-state MDP occupancy and Proposition 1**: `IsMeasurablePolicy`,
  `measStepMeasure`, `measStateDistAt`, `measDiscountedOccupancy`, `measStageExpect`,
  `measDiscountedExpect`, `measOccupancyExpect`, `measProposition1_discounted_to_avg`,
  `measProposition1_lintegral`, `measAvgCostConstraint_iff_discountedCostConstraint`,
  `measLagrangianObj`, `measLagrangianObj_eq_discountedExpect_penalizedReward`,
  `measStepwise_ae_qos_of_avgCost_le_zero`.
- **Measurable-state Lemma 1, Lemma 2, Theorem 1**: `IsMeasurableSeqPolicy`,
  `IsMeasurableBSFactoredPolicy`, `IsMeasurableLocalSeqPolicy`, `measExoKernel`,
  `measExoStateDistAt`, `measExoOccupancy`, `measRL1Objective`, `measRL2Objective`,
  `measRL2OptimalValue`, `measLemma1_obj_decomposition_general`, `measLemma1_obj_decomposition`,
  `IsMeasurableOptimalRL2`, `IsMeasurableOptimalRL1Seq`, `IsMeasurableOptimalRL1All`,
  `IsMeasurableOptimalRL1BSFactored`, `measLemma2_invariant_optimal_value`,
  `measLemma2_optimal_value_unique_across_prefixes`, `measTheorem1_optimality_preservation`,
  `measTheorem1_optimality_preservation_all_policies`,
  `measTheorem1_optimality_preservation_bsFactored`,
  `measTheorem1_optimality_preservation_bsFactored_all_policies`,
  `measTheorem1_constrained_of_feasible`.

## Formalization Notes

- Removes the `[Fintype S]` domain restriction of `OccupancyAndLagrangian.lean` and
  `OptimalityPreservation.lean`, matching the continuous complex channel-state space
  (`ChannelState`) in `Mainfile.tex:96, 262`.
- Policies remain stationary state-conditioned distributions matching the formal equations in
  `Mainfile.tex:127, 169, 207–209, 277–309`; Section III-B optimality predicates remain
  unconstrained matching `Mainfile.tex:189, 235`, and Lemma 2 / Theorem 1 use exogenous state
  evolution `P_env : Kernel S S` (`Mainfile.tex:237`).
-/

public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_13883

/-! ### 1. Measurable Structure on Continuous Complex `ChannelState` -/

section ChannelStateMeasurable

/-- Canonical equivalence decomposing `ChannelState BS User Subchannel` into its complex channel
coefficients `h_{k,n,f} ∈ ℂ` and large-scale pathloss coordinates. -/
def channelStateEquiv (BS User Subchannel : Type*) :
    ChannelState BS User Subchannel ≃ (User → BS → Subchannel → ℂ) × (User → BS → ℝ) where
  toFun s := (s.channelCoeff, s.pathloss)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by cases p; rfl

theorem channelStateEquiv_apply {BS User Subchannel : Type*}
    (s : ChannelState BS User Subchannel) :
    channelStateEquiv BS User Subchannel s = (s.channelCoeff, s.pathloss) := by rfl

/-- Canonical Borel measurable space on `ChannelState BS User Subchannel` induced by
`channelStateEquiv`. -/
scoped instance instMeasurableSpaceChannelState {BS User Subchannel : Type*} :
    MeasurableSpace (ChannelState BS User Subchannel) :=
  MeasurableSpace.comap (channelStateEquiv BS User Subchannel) inferInstance

theorem measurable_channelStateEquiv {BS User Subchannel : Type*} :
    Measurable (channelStateEquiv BS User Subchannel) :=
  measurable_iff_comap_le.mpr le_rfl

/-- Pullback measurability criterion for maps into `ChannelState BS User Subchannel`. -/
theorem measurable_of_comp_channelStateEquiv {α BS User Subchannel : Type*} [MeasurableSpace α]
    {f : α → ChannelState BS User Subchannel}
    (hf : Measurable fun x ↦ channelStateEquiv BS User Subchannel (f x)) :
    Measurable f := by
  intro U hU
  rcases hU with ⟨V, hV, rfl⟩
  exact hf hV

/-- Each complex channel fading coordinate `s ↦ s.channelCoeff k n f` is measurable. -/
theorem measurable_channelCoeff {BS User Subchannel : Type*}
    (k : User) (n : BS) (f : Subchannel) :
    Measurable fun s : ChannelState BS User Subchannel ↦ s.channelCoeff k n f :=
  (measurable_pi_apply f).comp ((measurable_pi_apply n).comp
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_channelStateEquiv)))

/-- Each channel power gain `s ↦ s.gain k n f = ‖s.channelCoeff k n f‖ ^ 2` is measurable. -/
theorem measurable_channelState_gain {BS User Subchannel : Type*}
    (k : User) (n : BS) (f : Subchannel) :
    Measurable fun s : ChannelState BS User Subchannel ↦ s.gain k n f := by
  simp_rw [ChannelState.gain_def]
  exact ((continuous_norm.pow 2).measurable).comp (measurable_channelCoeff k n f)

/-- For any fixed power profile `p`, inter-BS interference is measurable in `ChannelState`. -/
theorem measurable_interBSInterference_channelState {BS User Subchannel : Type*}
    [Fintype BS] [DecidableEq BS] (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    Measurable fun s : ChannelState BS User Subchannel ↦
      interBSInterference sys s p k n f := by
  simp_rw [interBSInterference_def sys]
  exact Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun _ _ ↦
    (measurable_channelState_gain k l f).mul measurable_const

/-- For any fixed power profile `p`, `subchannelSINR` is measurable in `ChannelState`. -/
theorem measurable_subchannelSINR_channelState {BS User Subchannel : Type*}
    [Fintype BS] [DecidableEq BS] (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    Measurable fun s : ChannelState BS User Subchannel ↦ subchannelSINR sys s p k n f := by
  simp_rw [subchannelSINR_def]
  exact ((measurable_channelState_gain k n f).mul measurable_const).div
    ((measurable_interBSInterference_channelState sys p k n f).add measurable_const)

/-- For any fixed power profile `p`, `achievableRate` is measurable in `ChannelState`. -/
theorem measurable_achievableRate_channelState {BS User Subchannel : Type*}
    [Fintype BS] [DecidableEq BS] (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    Measurable fun s : ChannelState BS User Subchannel ↦ achievableRate sys s p k n f := by
  simp_rw [achievableRate_def, Real.logb]
  have h1 : Measurable fun s : ChannelState BS User Subchannel ↦
      Real.log (1 + subchannelSINR sys s p k n f) / Real.log 2 :=
    (Real.measurable_log.comp
      (measurable_const.add (measurable_subchannelSINR_channelState sys p k n f))).div
      measurable_const
  simp_rw [subchannelSINR_def] at h1
  exact measurable_const.mul h1

/-- For any fixed power profile `p`, `userTotalRate` is measurable in `ChannelState`. -/
theorem measurable_userTotalRate_channelState {BS User Subchannel : Type*}
    [Fintype BS] [DecidableEq BS] (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) :
    Measurable fun s : ChannelState BS User Subchannel ↦ userTotalRate sys s p k n := by
  simp_rw [userTotalRate_def]
  exact Finset.measurable_sum _ fun f _ ↦ measurable_achievableRate_channelState sys p k n f

/-- For any decomposed action `a`, `globalReward decomp · a` is measurable in `ChannelState`. -/
theorem measurable_globalReward_channelState {BS User Subchannel Group : Type*}
    [Fintype BS] [DecidableEq BS] [DecidableEq User] [DecidableEq Subchannel] [Fintype Group]
    {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)
    (a : DecomposedSRBAction decomp) :
    Measurable fun s : ChannelState BS User Subchannel ↦ globalReward decomp s a := by
  simp_rw [globalReward_def]
  exact measurable_const.mul <|
    Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun f _ ↦
      Finset.measurable_sum _ fun k _ ↦
        measurable_achievableRate_channelState sys (inducedPower decomp a) k n f

/-- For any group-`m` action `a_m`, `onlyGroupReward decomp m · a_m` is measurable in
`ChannelState`. -/
theorem measurable_onlyGroupReward_channelState {BS User Subchannel Group : Type*}
    [Fintype BS] [DecidableEq BS] [DecidableEq User] [DecidableEq Subchannel] [Fintype Group]
    {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)
    (m : Group) (a_m : GroupSRBAction decomp m) :
    Measurable fun s : ChannelState BS User Subchannel ↦ onlyGroupReward decomp m s a_m := by
  simp_rw [onlyGroupReward_def]
  exact measurable_const.mul <|
    Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun f _ ↦
      Finset.measurable_sum _ fun k _ ↦
        measurable_achievableRate_channelState sys
          (fun k' l f' ↦ srbPower decomp a_m k' l f') k n f

/-- For any decomposed action `a`, user `k`, and BS `n`, `qosCost decomp · a k n` is measurable in
`ChannelState`. -/
theorem measurable_qosCost_channelState {BS User Subchannel Group : Type*}
    [Fintype BS] [DecidableEq BS] [DecidableEq User] [DecidableEq Subchannel] [Fintype Group]
    {sys : DownlinkSystem BS User Subchannel} (decomp : SRBDecomposition sys Group)
    (a : DecomposedSRBAction decomp) (k : User) (n : BS) :
    Measurable fun s : ChannelState BS User Subchannel ↦ qosCost decomp s a k n := by
  simp_rw [qosCost_def]
  exact (measurable_const.sub
    (measurable_userTotalRate_channelState sys (inducedPower decomp a) k n)).max measurable_const

end ChannelStateMeasurable

/-! ### 2. General Measurable-State MDP Occupancy and Proposition 1 -/

section MeasurableOccupancyAndLagrangian

variable {S A : Type*} [MeasurableSpace S]

/-- A stationary state-conditioned policy `π : S → PMF A` is measurable when every action
probability `s ↦ (π s a).toReal` is measurable. -/
def IsMeasurablePolicy (π : S → PMF A) : Prop :=
  ∀ a : A, Measurable fun s ↦ (π s a).toReal

theorem isMeasurablePolicy_iff {π : S → PMF A} :
    IsMeasurablePolicy π ↔ ∀ a : A, Measurable fun s ↦ (π s a).toReal := Iff.rfl

theorem isMeasurablePolicy_const (p : PMF A) : IsMeasurablePolicy (fun _ : S ↦ p) :=
  fun _ ↦ measurable_const

private lemma isMeasurablePolicy_ennreal {π : S → PMF A} (hπ : IsMeasurablePolicy π) (a : A) :
    Measurable fun s ↦ π s a := by
  have heq : (fun s ↦ π s a) = fun s ↦ ENNReal.ofReal (π s a).toReal := by
    funext s; exact (ENNReal.ofReal_toReal (PMF.apply_ne_top (π s) a)).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (hπ a)

private lemma tsum_ofReal_one_sub_mul_pow {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t)) = 1 := by
  have hsum : Summable fun t : ℕ ↦ (1 - γ) * γ ^ t :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
  have hnn : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t :=
    fun t ↦ mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hγ₀ hγ₁, mul_inv_cancel₀ (sub_ne_zero.mpr hγ₁.ne'), ENNReal.ofReal_one]

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
          (integrable_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

section WithMeasurableActionOnly

variable [MeasurableSpace A]

/-- One-step state transition distribution at `s` induced by Markov kernel `P : Kernel (S × A) S`
and stationary policy `π : S → PMF A`. -/
def measStepMeasure (P : Kernel (S × A) S) (π : S → PMF A) (s : S) : Measure S :=
  Measure.sum fun a : A ↦ (π s a) • P (s, a)

theorem measStepMeasure_def (P : Kernel (S × A) S) (π : S → PMF A) (s : S) :
    measStepMeasure P π s = Measure.sum fun a : A ↦ (π s a) • P (s, a) := by rfl

/-- Marginal state probability measure at step `t` on a general measurable state space `S`. -/
def measStateDistAt (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A) : ℕ → Measure S
  | 0 => μ
  | t + 1 => (measStateDistAt P μ π t).bind (measStepMeasure P π)

@[simp]
theorem measStateDistAt_zero (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A) :
    measStateDistAt P μ π 0 = μ := by rfl

@[simp]
theorem measStateDistAt_succ (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A) (t : ℕ) :
    measStateDistAt P μ π (t + 1) = (measStateDistAt P μ π t).bind (measStepMeasure P π) := by rfl

section WithFiniteAction

variable [Finite A]

omit [Finite A] in
theorem measStepMeasure_apply [Fintype A] (P : Kernel (S × A) S) (π : S → PMF A) (s : S)
    (U : Set S) :
    measStepMeasure P π s U = ∑ a : A, π s a * P (s, a) U := by
  rw [measStepMeasure, Measure.sum_apply_of_countable]
  simp [smul_eq_mul, tsum_fintype]

private lemma measurable_measStepMeasure
    (P : Kernel (S × A) S) (π : S → PMF A) (hπ : IsMeasurablePolicy π) :
    Measurable (measStepMeasure P π) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  have heq : (fun s ↦ measStepMeasure P π s U) = fun s ↦ ∑ a : A, π s a * P (s, a) U :=
    funext fun s ↦ measStepMeasure_apply P π s U
  rw [heq]
  refine Finset.measurable_sum _ fun a _ ↦ (isMeasurablePolicy_ennreal hπ a).mul ?_
  exact (P.measurable_coe hU).comp (measurable_id.prodMk measurable_const)

private lemma measStepMeasure_univ (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : S → PMF A) (s : S) : measStepMeasure P π s Set.univ = 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [measStepMeasure_apply]
  simp_rw [measure_univ, mul_one]
  have htsum := PMF.tsum_coe (π s); rwa [tsum_fintype] at htsum

private lemma isProbabilityMeasure_bind {μ : Measure S} (hμ : IsProbabilityMeasure μ)
    {K : S → Measure S} (hK : Measurable K) (hprob : ∀ s, IsProbabilityMeasure (K s)) :
    IsProbabilityMeasure (μ.bind K) := by
  refine ⟨?_⟩; rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
  simp_rw [fun s ↦ (hprob s).measure_univ]; simp [hμ.measure_univ]

/-- Every finite-step marginal `measStateDistAt P μ π t` is a probability measure. -/
theorem isProbabilityMeasure_measStateDistAt (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (π : S → PMF A) (hπ : IsMeasurablePolicy π) :
    ∀ t : ℕ, IsProbabilityMeasure (measStateDistAt P μ π t)
  | 0 => by simpa [measStateDistAt_zero] using ‹IsProbabilityMeasure μ›
  | t + 1 => isProbabilityMeasure_bind (isProbabilityMeasure_measStateDistAt P μ π hπ t)
      (measurable_measStepMeasure P π hπ) (fun s ↦ ⟨measStepMeasure_univ P π s⟩)

/-- Normalized discounted state-occupancy probability measure
$d_{\pi, \mu} = (1 - \gamma) \sum_{t=0}^\infty \gamma^t \mu_t$ on `[MeasurableSpace S]`. -/
def measDiscountedOccupancy (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) : Measure S :=
  Measure.sum fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • measStateDistAt P μ π t

omit [Finite A] in
theorem measDiscountedOccupancy_def (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) :
    measDiscountedOccupancy P μ π γ =
      Measure.sum fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • measStateDistAt P μ π t := by
  rfl

omit [Finite A] in
theorem measDiscountedOccupancy_apply (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) (U : Set S) :
    measDiscountedOccupancy P μ π γ U =
      ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * measStateDistAt P μ π t U := by
  rw [measDiscountedOccupancy, Measure.sum_apply_of_countable]; simp [smul_apply, smul_eq_mul]

/-- For `0 ≤ γ < 1` and probability measure `μ`, `measDiscountedOccupancy` is a probability
measure. -/
theorem isProbabilityMeasure_measDiscountedOccupancy
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (π : S → PMF A) (hπ : IsMeasurablePolicy π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsProbabilityMeasure (measDiscountedOccupancy P μ π γ) := by
  refine ⟨?_⟩; rw [measDiscountedOccupancy_apply]
  simp_rw [(isProbabilityMeasure_measStateDistAt P μ π hπ _).measure_univ, mul_one]
  exact tsum_ofReal_one_sub_mul_pow hγ₀ hγ₁

end WithFiniteAction

end WithMeasurableActionOnly

section WithFintypeAction

variable [Fintype A]

/-- Expectation of `f` under state measure `d` and policy `π`. -/
def measOccupancyExpect (d : Measure S) (π : S → PMF A) (f : S → A → ℝ) : ℝ :=
  ∫ s, (∑ a : A, (π s a).toReal * f s a) ∂d

theorem measOccupancyExpect_def (d : Measure S) (π : S → PMF A) (f : S → A → ℝ) :
    measOccupancyExpect d π f = ∫ s, (∑ a : A, (π s a).toReal * f s a) ∂d := by rfl

lemma measOccupancyExpect_nonneg (d : Measure S) (π : S → PMF A) {f : S → A → ℝ}
    (hf : ∀ s a, 0 ≤ f s a) : 0 ≤ measOccupancyExpect d π f := by
  refine integral_nonneg fun s ↦ Finset.sum_nonneg fun a _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (hf s a)

/-- Measurability of the policy-averaged stage integrand `s ↦ ∑ a, (π s a).toReal * f s a`. -/
theorem measurable_policyAvg (π : S → PMF A) (hπ : IsMeasurablePolicy π)
    {f : S → A → ℝ} (hf : ∀ a : A, Measurable fun s ↦ f s a) :
    Measurable fun s ↦ ∑ a : A, (π s a).toReal * f s a :=
  Finset.measurable_sum _ fun a _ ↦ (hπ a).mul (hf a)

/-- If `f` is bounded and measurable, its policy-averaged integrand is integrable with respect to
any finite measure `d`. -/
theorem integrable_policyAvg_of_bounded (d : Measure S) [IsFiniteMeasure d]
    (π : S → PMF A) (hπ : IsMeasurablePolicy π) {f : S → A → ℝ}
    (hf : ∀ a : A, Measurable fun s ↦ f s a) {C : ℝ} (hC : ∀ s a, |f s a| ≤ C) :
    Integrable (fun s ↦ ∑ a : A, (π s a).toReal * f s a) d := by
  refine Integrable.of_mem_Icc (-C) C (measurable_policyAvg π hπ hf).aemeasurable ?_
  refine ae_of_all _ fun s ↦ ?_
  have habs : |∑ a : A, (π s a).toReal * f s a| ≤ C := by
    calc
      |∑ a : A, (π s a).toReal * f s a|
        ≤ ∑ a : A, |(π s a).toReal * f s a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, (π s a).toReal * |f s a| := Finset.sum_congr rfl fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ a : A, (π s a).toReal * C := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hC s a) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact abs_le.mp habs

section WithMeasurableAction

variable [MeasurableSpace A]

/-- Single-stage expectation of `f : S → A → ℝ` at step `t` over a general measurable state
space. -/
def measStageExpect (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (f : S → A → ℝ) (t : ℕ) : ℝ :=
  ∫ s, (∑ a : A, (π s a).toReal * f s a) ∂(measStateDistAt P μ π t)

theorem measStageExpect_def (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (f : S → A → ℝ) :
    measStageExpect P μ π f =
      fun t ↦ ∫ s, (∑ a : A, (π s a).toReal * f s a) ∂(measStateDistAt P μ π t) := by rfl

theorem measStageExpect_apply (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (f : S → A → ℝ) (t : ℕ) :
    measStageExpect P μ π f t =
      ∫ s, (∑ a : A, (π s a).toReal * f s a) ∂(measStateDistAt P μ π t) := by rfl

/-- Infinite-horizon `γ`-discounted expectation of `f` over a general measurable state space. -/
def measDiscountedExpect (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) (f : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * measStageExpect P μ π f t

theorem measDiscountedExpect_def (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) :
    measDiscountedExpect P μ π γ = fun f ↦ ∑' t : ℕ, γ ^ t * measStageExpect P μ π f t := by rfl

theorem measDiscountedExpect_apply (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    (γ : ℝ) (f : S → A → ℝ) :
    measDiscountedExpect P μ π γ f = ∑' t : ℕ, γ ^ t * measStageExpect P μ π f t := by rfl

/-- **General-state Proposition 1 (Eq. (12))**:
for any measurable state space `S`, Markov kernel `P`, measurable policy `π`, `0 ≤ γ < 1`, and
occupancy-integrable observable `f`,
`measDiscountedExpect P μ π γ f = (1 / (1 - γ)) * measOccupancyExpect d_{π,μ} π f`. -/
theorem measProposition1_discounted_to_avg (P : Kernel (S × A) S)
    (μ : Measure S) (π : S → PMF A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : S → A → ℝ)
    (hint : Integrable (fun s ↦ ∑ a : A, (π s a).toReal * f s a)
      (measDiscountedOccupancy P μ π γ)) :
    measDiscountedExpect P μ π γ f =
      (1 / (1 - γ)) * measOccupancyExpect (measDiscountedOccupancy P μ π γ) π f := by
  let g : S → ℝ := fun s ↦ ∑ a : A, (π s a).toReal * f s a
  have hsum : measOccupancyExpect (measDiscountedOccupancy P μ π γ) π f =
      (1 - γ) * measDiscountedExpect P μ π γ f := by
    rw [measOccupancyExpect, measDiscountedOccupancy, integral_sum_measure hint]
    have hterm : ∀ t : ℕ, ∫ s, g s ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
        measStateDistAt P μ π t) = (1 - γ) * (γ ^ t * measStageExpect P μ π f t) := fun t ↦ by
      rw [integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ t)), mul_assoc]
      rfl
    change (∑' t : ℕ, ∫ s, g s ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
        measStateDistAt P μ π t)) = (1 - γ) * measDiscountedExpect P μ π γ f
    simp_rw [hterm]; rw [measDiscountedExpect, tsum_mul_left]
  rw [hsum, one_div, inv_mul_cancel_left₀ (sub_ne_zero.mpr hγ₁.ne')]

/-- **Unconditional nonnegative `ℝ≥0∞` Proposition 1** on arbitrary measurable state spaces `S`
without any integrability or boundedness hypotheses. -/
theorem measProposition1_lintegral (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    {γ : ℝ} (_hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : S → A → ℝ≥0∞) :
    (∑' t : ℕ, ENNReal.ofReal (γ ^ t) *
        ∫⁻ s, (∑ a : A, π s a * f s a) ∂(measStateDistAt P μ π t)) =
      ENNReal.ofReal (1 / (1 - γ)) *
        ∫⁻ s, (∑ a : A, π s a * f s a) ∂(measDiscountedOccupancy P μ π γ) := by
  let g : S → ℝ≥0∞ := fun s ↦ ∑ a : A, π s a * f s a
  have hocc : ∫⁻ s, g s ∂(measDiscountedOccupancy P μ π γ) =
      ENNReal.ofReal (1 - γ) * ∑' t : ℕ, ENNReal.ofReal (γ ^ t) *
        ∫⁻ s, g s ∂(measStateDistAt P μ π t) := by
    rw [measDiscountedOccupancy, lintegral_sum_measure]
    have hterm : ∀ t : ℕ,
        ∫⁻ s, g s ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) • measStateDistAt P μ π t) =
          ENNReal.ofReal (1 - γ) * (ENNReal.ofReal (γ ^ t) *
            ∫⁻ s, g s ∂(measStateDistAt P μ π t)) := fun t ↦ by
      rw [lintegral_smul_measure, smul_eq_mul,
        ENNReal.ofReal_mul (sub_nonneg.mpr hγ₁.le), mul_assoc]
    simp_rw [hterm, ENNReal.tsum_mul_left]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hinv : ENNReal.ofReal (1 / (1 - γ)) * ENNReal.ofReal (1 - γ) = 1 := by
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr h1γ.le), one_div_mul_cancel h1γ.ne',
      ENNReal.ofReal_one]
  rw [hocc, ← mul_assoc, hinv, one_mul]

/-- General-state equivalence of average cost constraint (13) and discounted cost constraint (14).
-/
theorem measAvgCostConstraint_iff_discountedCostConstraint {K : Type*} (P : Kernel (S × A) S)
    (μ : Measure S) (π : S → PMF A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (c : K → S → A → ℝ) (k : K)
    (hint : Integrable (fun s ↦ ∑ a : A, (π s a).toReal * c k s a)
      (measDiscountedOccupancy P μ π γ)) :
    measOccupancyExpect (measDiscountedOccupancy P μ π γ) π (c k) ≤ 0 ↔
      (1 - γ) * measDiscountedExpect P μ π γ (c k) ≤ 0 := by
  have h := measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ (c k) hint
  rw [h, ← mul_assoc, mul_one_div_cancel (sub_ne_zero.mpr hγ₁.ne'), one_mul]

/-- General-state Lagrangian objective (Eq. (15)) on `[MeasurableSpace S]`. -/
def measLagrangianObj {K : Type*} [Fintype K] (P : Kernel (S × A) S) (μ : Measure S)
    (π : S → PMF A) (γ : ℝ) (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) : ℝ :=
  measDiscountedExpect P μ π γ r -
    ∑ k : K, lam k * (1 - γ) * measDiscountedExpect P μ π γ (c k)

theorem measLagrangianObj_def {K : Type*} [Fintype K] (P : Kernel (S × A) S) (μ : Measure S)
    (π : S → PMF A) (γ : ℝ) (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ) :
    measLagrangianObj P μ π γ r c lam =
      measDiscountedExpect P μ π γ r -
        ∑ k : K, lam k * (1 - γ) * measDiscountedExpect P μ π γ (c k) := by rfl

/-- General-state equivalence between Lagrangian objective (15) and unconstrained discounted
expectation of `penalizedReward` (Eq. (16)). -/
theorem measLagrangianObj_eq_discountedExpect_penalizedReward {K : Type*} [Fintype K]
    (P : Kernel (S × A) S) (μ : Measure S) (π : S → PMF A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → A → ℝ) (c : K → S → A → ℝ) (lam : K → ℝ)
    (hr : Integrable (fun s ↦ ∑ a : A, (π s a).toReal * r s a)
      (measDiscountedOccupancy P μ π γ))
    (hc : ∀ k : K, Integrable (fun s ↦ ∑ a : A, (π s a).toReal * c k s a)
      (measDiscountedOccupancy P μ π γ)) :
    measLagrangianObj P μ π γ r c lam =
      measDiscountedExpect P μ π γ (penalizedReward r c lam γ) := by
  let g_r : S → ℝ := fun s ↦ ∑ a : A, (π s a).toReal * r s a
  let g_c : K → S → ℝ := fun k s ↦ ∑ a : A, (π s a).toReal * c k s a
  let g_p : S → ℝ := fun s ↦ ∑ a : A, (π s a).toReal * penalizedReward r c lam γ s a
  have hgp_eq : g_p = fun s ↦ g_r s - ∑ k : K, lam k * (1 - γ) * g_c k s := funext fun s ↦ by
    simp only [g_p, g_r, g_c, penalizedReward_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hint_p : Integrable g_p (measDiscountedOccupancy P μ π γ) := by
    rw [hgp_eq]; exact hr.sub (integrable_sum Finset.univ fun k _ ↦ (hc k).const_mul _)
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hocc_p : measOccupancyExpect (measDiscountedOccupancy P μ π γ) π
      (penalizedReward r c lam γ) =
      measOccupancyExpect (measDiscountedOccupancy P μ π γ) π r -
        ∑ k : K, lam k * (1 - γ) *
          measOccupancyExpect (measDiscountedOccupancy P μ π γ) π (c k) := by
    change ∫ s, g_p s ∂(measDiscountedOccupancy P μ π γ) = _
    rw [hgp_eq, integral_sub hr (integrable_sum Finset.univ fun k _ ↦ (hc k).const_mul _),
      integral_sum Finset.univ fun k _ ↦ (hc k).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; rfl
  have hp_pen := measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ (penalizedReward r c lam γ) hint_p
  have hp_r := measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ r hr
  have hp_c := fun k ↦ measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ (c k) (hc k)
  rw [hp_pen, hocc_p, measLagrangianObj, hp_r]; simp_rw [hp_c]
  rw [mul_sub, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp [h1γ]

/-- General-state stepwise almost-everywhere QoS guarantee: for `0 < γ < 1` and nonnegative
cost `c_k`, a nonpositive occupancy cost forces `c_k s a = 0` for `measStateDistAt`-a.e. state `s`
and every action `a` with positive policy mass at step `t`. -/
theorem measStepwise_ae_qos_of_avgCost_le_zero (P : Kernel (S × A) S)
    (μ : Measure S) (π : S → PMF A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c_k : S → A → ℝ)
    (hc_nonneg : ∀ s a, 0 ≤ c_k s a)
    (hint : Integrable (fun s ↦ ∑ a : A, (π s a).toReal * c_k s a)
      (measDiscountedOccupancy P μ π γ))
    (havg : measOccupancyExpect (measDiscountedOccupancy P μ π γ) π c_k ≤ 0)
    (t : ℕ) :
    ∀ᵐ s ∂(measStateDistAt P μ π t), ∀ a : A, 0 < (π s a).toReal → c_k s a = 0 := by
  let g : S → ℝ := fun s ↦ ∑ a : A, (π s a).toReal * c_k s a
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hc_nonneg s a)
  have hg_zero_occ : ∫ s, g s ∂(measDiscountedOccupancy P μ π γ) = 0 :=
    le_antisymm havg (integral_nonneg hg_nonneg)
  have hae_occ : g =ᵐ[measDiscountedOccupancy P μ π γ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg) hint).mp hg_zero_occ
  obtain ⟨V, hsub, hV_meas, hV_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_occ)
  rw [measDiscountedOccupancy, Measure.sum_apply _ hV_meas] at hV_null
  have ht0 : ENNReal.ofReal ((1 - γ) * γ ^ t) * measStateDistAt P μ π t V = 0 := by
    rw [← le_zero_iff, ← hV_null]
    refine le_trans (le_of_eq ?_) (le_tsum _ t)
    rw [smul_apply, smul_eq_mul]
  have hVt : measStateDistAt P μ π t V = 0 :=
    (mul_eq_zero.mp ht0).resolve_left
      (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hγ₁) (pow_pos hγ₀ t))).ne'
  have hae : ∀ᵐ s ∂(measStateDistAt P μ π t), g s = 0 := by
    simpa [ae_iff] using measure_mono_null hsub hVt
  refine hae.mono fun s hs a ha ↦ ?_
  have hterm0 : (π s a).toReal * c_k s a = 0 := by
    have hle : (π s a).toReal * c_k s a ≤ g s :=
      Finset.single_le_sum (fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hc_nonneg s a'))
        (Finset.mem_univ a)
    have hge : 0 ≤ (π s a).toReal * c_k s a := mul_nonneg ENNReal.toReal_nonneg (hc_nonneg s a)
    linarith
  exact (mul_eq_zero.mp hterm0).resolve_left ha.ne'

end WithMeasurableAction

end WithFintypeAction

end MeasurableOccupancyAndLagrangian

/-! ### 3. General Measurable-State Lemma 1, Lemma 2, and Theorem 1 -/

section MeasurableLemma12Theorem1

variable {S : Type*} [MeasurableSpace S] {M : ℕ} {A : Fin M → Type*}

/-- Measurability of a sequential group policy `π_m : SeqGroupPolicy S A m`. -/
def IsMeasurableSeqPolicy {m : Fin M} (π_m : SeqGroupPolicy S A m) : Prop :=
  ∀ (a_prev : PrefixAction A m.2.le) (a_m : A m), Measurable fun s ↦ (π_m s a_prev a_m).toReal

theorem isMeasurableSeqPolicy_iff {m : Fin M} {π_m : SeqGroupPolicy S A m} :
    IsMeasurableSeqPolicy π_m ↔
      ∀ (a_prev : PrefixAction A m.2.le) (a_m : A m),
        Measurable fun s ↦ (π_m s a_prev a_m).toReal :=
  Iff.rfl

/-- Measurability of a BS-factored RL1 policy `π_bs : BSFactoredRL1Policy S A_loc`. -/
def IsMeasurableBSFactoredPolicy {BS : Type*} {A_loc : BS → Fin M → Type*}
    (π_bs : BSFactoredRL1Policy S A_loc) : Prop :=
  ∀ (n : BS) (a_n : BSAction A_loc n), Measurable fun s ↦ (π_bs n s a_n).toReal

theorem isMeasurableBSFactoredPolicy_iff {BS : Type*} {A_loc : BS → Fin M → Type*}
    {π_bs : BSFactoredRL1Policy S A_loc} :
    IsMeasurableBSFactoredPolicy π_bs ↔
      ∀ (n : BS) (a_n : BSAction A_loc n), Measurable fun s ↦ (π_bs n s a_n).toReal := Iff.rfl

/-- Measurability of a local sequential agent policy `π_nm : LocalSeqAgentPolicy S A_loc n m`. -/
def IsMeasurableLocalSeqPolicy {BS : Type*} {A_loc : BS → Fin M → Type*} {n : BS} {m : Fin M}
    (π_nm : LocalSeqAgentPolicy S A_loc n m) : Prop :=
  IsMeasurableSeqPolicy π_nm

theorem isMeasurableLocalSeqPolicy_iff {BS : Type*} {A_loc : BS → Fin M → Type*} {n : BS}
    {m : Fin M} {π_nm : LocalSeqAgentPolicy S A_loc n m} :
    IsMeasurableLocalSeqPolicy π_nm ↔ IsMeasurableSeqPolicy π_nm := Iff.rfl

private lemma toReal_pmf_bind_fintype {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b)

lemma isMeasurablePolicy_marginalGroupPolicy [∀ m, Finite (A m)] {m : Fin M}
    {p_prev : S → PMF (PrefixAction A m.2.le)} {π_m : SeqGroupPolicy S A m}
    (hp : IsMeasurablePolicy p_prev) (hπ : IsMeasurableSeqPolicy π_m) :
    IsMeasurablePolicy (marginalGroupPolicy p_prev π_m) := by
  classical
  let _ : ∀ m', Fintype (A m') := fun m' ↦ Fintype.ofFinite (A m')
  intro a_m
  have heq : (fun s ↦ (marginalGroupPolicy p_prev π_m s a_m).toReal) =
      fun s ↦ ∑ a_prev : PrefixAction A m.2.le,
        (p_prev s a_prev).toReal * (π_m s a_prev a_m).toReal :=
    funext fun s ↦ by rw [marginalGroupPolicy_apply]; exact toReal_pmf_bind_fintype _ _ _
  rw [heq]; exact Finset.measurable_sum _ fun a_prev _ ↦ (hp a_prev).mul (hπ a_prev a_m)

lemma isMeasurablePolicy_prefixJointPMF
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    ∀ (k : ℕ) (hk : k ≤ M), IsMeasurablePolicy (prefixJointPMF πBar k hk)
  | 0, _ => fun _ ↦ by
      have h0 : ∀ s, prefixJointPMF πBar 0 (Nat.zero_le M) s = PMF.pure (fun i ↦ Fin.elim0 i) :=
        fun s ↦ prefixJointPMF_zero πBar s
      simp [h0]
  | k + 1, hk => fun a ↦ by
      have hprev := isMeasurablePolicy_prefixJointPMF πBar hπBar k (Nat.le_of_succ_le hk)
        (dropLastPrefix hk a)
      have hcurr := hπBar ⟨k, hk⟩ (dropLastPrefix hk a) (a (Fin.last k))
      have heq : (fun s ↦ (prefixJointPMF πBar (k + 1) hk s a).toReal) =
          fun s ↦ (prefixJointPMF πBar k (Nat.le_of_succ_le hk) s (dropLastPrefix hk a)).toReal *
            (πBar ⟨k, hk⟩ s (dropLastPrefix hk a) (a (Fin.last k))).toReal :=
        funext fun s ↦ by rw [prefixJointPMF_succ_apply, ENNReal.toReal_mul]
      rw [heq]; exact hprev.mul hcurr

lemma isMeasurablePolicy_composedJointPolicy
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    IsMeasurablePolicy (composedJointPolicy πBar) := fun a ↦ by
  simp_rw [composedJointPolicy_apply]; exact isMeasurablePolicy_prefixJointPMF πBar hπBar M le_rfl a

lemma isMeasurablePolicy_bsFactoredJointPolicy {BS : Type*} [Fintype BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    (π_bs : BSFactoredRL1Policy S A_loc) (hπ : IsMeasurableBSFactoredPolicy π_bs) :
    IsMeasurablePolicy (bsFactoredJointPolicy π_bs) := fun a ↦ by
  have heq : (fun s ↦ (bsFactoredJointPolicy π_bs s a).toReal) =
      fun s ↦ ∏ n : BS, (π_bs n s (fun m ↦ a m n)).toReal :=
    funext fun s ↦ toReal_bsFactoredJointPolicy_apply π_bs s a
  rw [heq]; exact Finset.measurable_prod _ fun n _ ↦ hπ n (fun m ↦ a m n)

lemma isMeasurableSeqPolicy_factoredGroupPolicy {BS : Type*} [Fintype BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)] {m : Fin M}
    (π_agent : ∀ n : BS, LocalSeqAgentPolicy S A_loc n m)
    (hπ : ∀ n : BS, IsMeasurableLocalSeqPolicy (π_agent n)) :
    IsMeasurableSeqPolicy (factoredGroupPolicy π_agent) := fun a_prev a_m ↦ by
  have heq : (fun s ↦ (factoredGroupPolicy π_agent s a_prev a_m).toReal) =
      fun s ↦ ∏ n : BS, (π_agent n s (fun i ↦ a_prev i n) (a_m n)).toReal :=
    funext fun s ↦ by
      rw [factoredGroupPolicy_apply, ProbabilityTheory.prodPMF_apply, ENNReal.toReal_prod]
  rw [heq]; exact Finset.measurable_prod _ fun n _ ↦ hπ n (fun i ↦ a_prev i n) (a_m n)

lemma isMeasurableBSFactored_composed {BS : Type*}
    {A_loc : BS → Fin M → Type*}
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m)
    (hπ : ∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m)) :
    IsMeasurableBSFactoredPolicy (fun n ↦ composedJointPolicy (π_agent n)) :=
  fun n ↦ isMeasurablePolicy_composedJointPolicy (π_agent n) (hπ n)

/-- Exogenous Markov transition kernel `Kernel (S × α) S` ignoring the action coordinate. -/
def measExoKernel (α : Type*) [MeasurableSpace α] (P_env : Kernel S S) : Kernel (S × α) S :=
  P_env.comap Prod.fst measurable_fst

@[simp]
theorem measExoKernel_apply (α : Type*) [MeasurableSpace α] (P_env : Kernel S S)
    (s : S) (a : α) :
    measExoKernel α P_env (s, a) = P_env s := by rfl

instance instIsMarkovKernel_measExoKernel (α : Type*) [MeasurableSpace α] (P_env : Kernel S S)
    [IsMarkovKernel P_env] : IsMarkovKernel (measExoKernel α P_env) := by
  refine ⟨fun sa ↦ ?_⟩; rw [measExoKernel]; exact IsMarkovKernel.isProbabilityMeasure sa.1

/-- Policy-independent exogenous state distribution at step `t` on `[MeasurableSpace S]`. -/
def measExoStateDistAt (P_env : Kernel S S) (μ : Measure S) : ℕ → Measure S
  | 0 => μ
  | t + 1 => (measExoStateDistAt P_env μ t).bind P_env

@[simp]
theorem measExoStateDistAt_zero (P_env : Kernel S S) (μ : Measure S) :
    measExoStateDistAt P_env μ 0 = μ := by rfl

@[simp]
theorem measExoStateDistAt_succ (P_env : Kernel S S) (μ : Measure S) (t : ℕ) :
    measExoStateDistAt P_env μ (t + 1) = (measExoStateDistAt P_env μ t).bind P_env := by rfl

/-- Under `measExoKernel`, `measStateDistAt` is policy-independent and equals `measExoStateDistAt`.
-/
theorem measStateDistAt_exoKernel_eq {α : Type*} [Finite α] [MeasurableSpace α]
    (P_env : Kernel S S) (μ : Measure S) (π : S → PMF α) :
    ∀ t : ℕ, measStateDistAt (measExoKernel α P_env) μ π t = measExoStateDistAt P_env μ t
  | 0 => rfl
  | t + 1 => by
      classical
      let _ : Fintype α := Fintype.ofFinite α
      have hstep : measStepMeasure (measExoKernel α P_env) π = P_env := by
        funext s; refine Measure.ext fun U _ ↦ ?_
        rw [measStepMeasure_apply]; simp_rw [measExoKernel_apply]; rw [← Finset.sum_mul]
        have htsum := PMF.tsum_coe (π s); rw [tsum_fintype] at htsum; rw [htsum, one_mul]
      rw [measStateDistAt_succ, hstep, measStateDistAt_exoKernel_eq P_env μ π t,
        measExoStateDistAt]

/-- Normalized exogenous discounted state-occupancy measure on `[MeasurableSpace S]`. -/
def measExoOccupancy (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) : Measure S :=
  Measure.sum fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • measExoStateDistAt P_env μ t

theorem measExoOccupancy_def (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) :
    measExoOccupancy P_env μ γ =
      Measure.sum fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • measExoStateDistAt P_env μ t := by
  rfl

theorem measExoOccupancy_apply (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (U : Set S) :
    measExoOccupancy P_env μ γ U =
      ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * measExoStateDistAt P_env μ t U := by
  rw [measExoOccupancy, Measure.sum_apply_of_countable]; simp [smul_apply, smul_eq_mul]

theorem measDiscountedOccupancy_exoKernel_eq {α : Type*} [Finite α] [MeasurableSpace α]
    (P_env : Kernel S S) (μ : Measure S) (π : S → PMF α) (γ : ℝ) :
    measDiscountedOccupancy (measExoKernel α P_env) μ π γ = measExoOccupancy P_env μ γ := by
  simp only [measDiscountedOccupancy, measExoOccupancy, measStateDistAt_exoKernel_eq]

/-- Every `measExoStateDistAt` is a probability measure. -/
theorem isProbabilityMeasure_measExoStateDistAt (P_env : Kernel S S) [IsMarkovKernel P_env]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ t : ℕ, IsProbabilityMeasure (measExoStateDistAt P_env μ t)
  | 0 => by simpa [measExoStateDistAt] using ‹IsProbabilityMeasure μ›
  | t + 1 => isProbabilityMeasure_bind (isProbabilityMeasure_measExoStateDistAt P_env μ t)
      P_env.measurable (fun s ↦ IsMarkovKernel.isProbabilityMeasure s)

/-- `measExoOccupancy` is a probability measure for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_measExoOccupancy (P_env : Kernel S S) [IsMarkovKernel P_env]
    (μ : Measure S) [IsProbabilityMeasure μ] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsProbabilityMeasure (measExoOccupancy P_env μ γ) := by
  refine ⟨?_⟩; rw [measExoOccupancy_apply]
  simp_rw [(isProbabilityMeasure_measExoStateDistAt P_env μ _).measure_univ, mul_one]
  exact tsum_ofReal_one_sub_mul_pow hγ₀ hγ₁

section ObjectivesAndLemmas

/-- General-state objective value of (RL1) under exogenous kernel `P_env`. -/
def measRL1Objective [∀ m, Fintype (A m)] (P_env : Kernel S S) (μ : Measure S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (π : S → PMF (FullAction A)) : ℝ :=
  let _ : MeasurableSpace (FullAction A) := ⊤
  measDiscountedExpect (measExoKernel (FullAction A) P_env) μ π γ r

theorem measRL1Objective_def [∀ m, Fintype (A m)] (P_env : Kernel S S) (μ : Measure S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (π : S → PMF (FullAction A)) :
    measRL1Objective P_env μ γ r π =
      let _ : MeasurableSpace (FullAction A) := ⊤
      measDiscountedExpect (measExoKernel (FullAction A) P_env) μ π γ r := by rfl

/-- General-state objective value of subproblem `m` (RL2) given `p_prev` and `π_m`. -/
def measRL2Objective (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (m : Fin M) [Fintype (A m)]
    (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) : ℝ :=
  let _ : MeasurableSpace (A m) := ⊤
  measDiscountedExpect (measExoKernel (A m) P_env) μ (marginalGroupPolicy p_prev π_m) γ rBar_m

theorem measRL2Objective_def (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (m : Fin M)
    [Fintype (A m)] (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) :
    measRL2Objective P_env μ γ m rBar_m p_prev π_m =
      let _ : MeasurableSpace (A m) := ⊤
      measDiscountedExpect (measExoKernel (A m) P_env) μ
        (marginalGroupPolicy p_prev π_m) γ rBar_m := by rfl

private lemma integrable_policyAvg_of_forall_integrable {α : Type*} [Fintype α]
    (d : Measure S) (π : S → PMF α) (hπ : IsMeasurablePolicy π) {f : S → α → ℝ}
    (hf_meas : ∀ a : α, Measurable fun s ↦ f s a)
    (hf_int : ∀ a : α, Integrable (fun s ↦ f s a) d) :
    Integrable (fun s ↦ ∑ a : α, (π s a).toReal * f s a) d := by
  have hdom : Integrable (fun s ↦ ∑ a : α, ‖f s a‖) d :=
    integrable_sum Finset.univ fun a _ ↦ (hf_int a).norm
  refine Integrable.mono' hdom (measurable_policyAvg π hπ hf_meas).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  calc
    ‖∑ a : α, (π s a).toReal * f s a‖
      ≤ ∑ a : α, ‖(π s a).toReal * f s a‖ := norm_sum_le _ _
    _ = ∑ a : α, (π s a).toReal * ‖f s a‖ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, ‖f s a‖ := Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_left
        (norm_nonneg (f s a))
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π s) a))

/-- General-state Lemma 1 for arbitrary action-dependent kernels `P` on `[MeasurableSpace S]`:
under Assumption 2 (`SatisfiesRewardDecomposition`), the discounted return decomposes as the sum
of discounted expected group rewards. -/
theorem measLemma1_obj_decomposition_general [∀ m, Fintype (A m)]
    [MeasurableSpace (FullAction A)]
    (P : Kernel (S × FullAction A) S) (μ : Measure S)
    (π : S → PMF (FullAction A)) (hπ : IsMeasurablePolicy π)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measDiscountedOccupancy P μ π γ)) :
    measDiscountedExpect P μ π γ r =
      ∑ m : Fin M, measDiscountedExpect P μ π γ (fun s a ↦ rBar m s (a m)) := by
  have hint_m : ∀ m : Fin M, Integrable (fun s ↦ ∑ a : FullAction A,
      (π s a).toReal * rBar m s (a m)) (measDiscountedOccupancy P μ π γ) := fun m ↦
    integrable_policyAvg_of_forall_integrable _ π hπ (fun a ↦ hrBar_meas m (a m))
      (fun a ↦ hrBar_int m (a m))
  have hr_meas : ∀ a : FullAction A, Measurable fun s ↦ r s a := fun a ↦ by
    rw [show (fun s ↦ r s a) = fun s ↦ ∑ m : Fin M, rBar m s (a m) from
      funext fun s ↦ satisfiesRewardDecomposition_iff.mp hr s a]
    exact Finset.measurable_sum _ fun m _ ↦ hrBar_meas m (a m)
  have hr_int_a : ∀ a : FullAction A,
      Integrable (fun s ↦ r s a) (measDiscountedOccupancy P μ π γ) := fun a ↦ by
    rw [show (fun s ↦ r s a) = fun s ↦ ∑ m : Fin M, rBar m s (a m) from
      funext fun s ↦ satisfiesRewardDecomposition_iff.mp hr s a]
    exact integrable_sum Finset.univ fun m _ ↦ hrBar_int m (a m)
  have hint_r := integrable_policyAvg_of_forall_integrable _ π hπ hr_meas hr_int_a
  rw [measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ r hint_r]
  have hsum_occ : measOccupancyExpect (measDiscountedOccupancy P μ π γ) π r =
      ∑ m : Fin M, measOccupancyExpect (measDiscountedOccupancy P μ π γ) π
        (fun s a ↦ rBar m s (a m)) := by
    have heq : (fun s ↦ ∑ a : FullAction A, (π s a).toReal * r s a) =
        fun s ↦ ∑ m : Fin M, ∑ a : FullAction A, (π s a).toReal * rBar m s (a m) := by
      funext s; simp_rw [satisfiesRewardDecomposition_iff.mp hr s, Finset.mul_sum]
      exact Finset.sum_comm
    rw [measOccupancyExpect, heq, integral_sum Finset.univ fun m _ ↦ hint_m m]; rfl
  rw [hsum_occ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦
    (measProposition1_discounted_to_avg P μ π hγ₀ hγ₁ _ (hint_m m)).symm

/-- General-state Lemma 1 under exogenous CSI dynamics `P_env : Kernel S S`. -/
theorem measLemma1_obj_decomposition [∀ m, Fintype (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    measRL1Objective P_env μ γ r (composedJointPolicy πBar) =
      ∑ m : Fin M, measRL2Objective P_env μ γ m (rBar m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m) := by
  let _ : MeasurableSpace (FullAction A) := ⊤
  have hcomp_meas := isMeasurablePolicy_composedJointPolicy πBar hπBar
  have hr_int_occ : ∀ (m : Fin M) (a_m : A m), Integrable (fun s ↦ rBar m s a_m)
      (measDiscountedOccupancy (measExoKernel (FullAction A) P_env) μ
        (composedJointPolicy πBar) γ) := fun m a_m ↦ by
    rw [measDiscountedOccupancy_exoKernel_eq]; exact hrBar_int m a_m
  rw [measRL1Objective, measLemma1_obj_decomposition_general (measExoKernel (FullAction A) P_env)
    μ (composedJointPolicy πBar) hcomp_meas hγ₀ hγ₁ r rBar hr hrBar_meas hr_int_occ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let _ : MeasurableSpace (A m) := ⊤
  have hmarg_meas := isMeasurablePolicy_marginalGroupPolicy
    (isMeasurablePolicy_prefixJointPMF πBar hπBar m.1 m.2.le) (hπBar m)
  have hint_full' : Integrable (fun s ↦ ∑ a : FullAction A,
      (composedJointPolicy πBar s a).toReal * rBar m s (a m))
      (measDiscountedOccupancy (measExoKernel (FullAction A) P_env) μ
        (composedJointPolicy πBar) γ) := by
    rw [measDiscountedOccupancy_exoKernel_eq]
    exact integrable_policyAvg_of_forall_integrable _ _ hcomp_meas (fun a ↦ hrBar_meas m (a m))
      (fun a ↦ hrBar_int m (a m))
  have hint_marg' : Integrable (fun s ↦ ∑ a_m : A m,
      (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m) s a_m).toReal *
        rBar m s a_m)
      (measDiscountedOccupancy (measExoKernel (A m) P_env) μ
        (marginalGroupPolicy (prefixJointPMF πBar m.1 m.2.le) (πBar m)) γ) := by
    rw [measDiscountedOccupancy_exoKernel_eq]
    exact integrable_policyAvg_of_forall_integrable _ _ hmarg_meas (hrBar_meas m) (hrBar_int m)
  rw [measRL2Objective,
    measProposition1_discounted_to_avg (measExoKernel (FullAction A) P_env) μ _ hγ₀ hγ₁
      (fun s a ↦ rBar m s (a m)) hint_full',
    measProposition1_discounted_to_avg (measExoKernel (A m) P_env) μ _ hγ₀ hγ₁ (rBar m) hint_marg',
    measDiscountedOccupancy_exoKernel_eq, measDiscountedOccupancy_exoKernel_eq]
  congr 1; rw [measOccupancyExpect, measOccupancyExpect]
  congr 1; funext s; exact sum_composedJointPolicy_mul_groupReward_eq πBar m (rBar m) s

private def foldArgmax {α : Type*} (f : S → α → ℝ) (a₀ : α) : List α → S → α
  | [] => fun _ ↦ a₀
  | a :: as => fun s ↦ let best := foldArgmax f a₀ as s; if f s best < f s a then a else best

omit [MeasurableSpace S] in
private lemma foldArgmax_le {α : Type*} (f : S → α → ℝ) (a₀ : α) :
    ∀ (l : List α) (s : S) (x : α), x ∈ a₀ :: l → f s x ≤ f s (foldArgmax f a₀ l s)
  | [], s, x, hx => by simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | a :: as, s, x, hx => by
      dsimp only [foldArgmax]
      split_ifs with hlt
      · rcases List.mem_cons.mp hx with hxeq | hx'
        · rw [hxeq]; exact (foldArgmax_le f a₀ as s a₀ List.mem_cons_self).trans hlt.le
        · rcases List.mem_cons.mp hx' with hxeq | hx''
          · rw [hxeq]
          · exact (foldArgmax_le f a₀ as s x (List.mem_cons_of_mem a₀ hx'')).trans hlt.le
      · rcases List.mem_cons.mp hx with hxeq | hx'
        · rw [hxeq]; exact foldArgmax_le f a₀ as s a₀ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with hxeq | hx''
          · rw [hxeq]; exact not_lt.mp hlt
          · exact foldArgmax_le f a₀ as s x (List.mem_cons_of_mem a₀ hx'')

private lemma measurable_comp_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : S → α → ℝ) (hf : ∀ a : α, Measurable fun s ↦ f s a)
    {g : S → α} (hg : Measurable g) : Measurable fun s ↦ f s (g s) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [show (fun s ↦ f s (g s)) = fun s ↦ ∑ a : α, if g s = a then f s a else 0 from funext
    fun s ↦ by
      rw [Finset.sum_eq_single (g s)]
      · simp
      · intro a _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm]
  exact Finset.measurable_sum _ fun a _ ↦
    Measurable.ite (hg (MeasurableSet.singleton a)) (hf a) measurable_const

private lemma measurable_foldArgmax {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : S → α → ℝ) (hf : ∀ a : α, Measurable fun s ↦ f s a) (a₀ : α) :
    ∀ l : List α, Measurable (foldArgmax f a₀ l)
  | [] => measurable_const
  | a :: as =>
      have hbest := measurable_foldArgmax f hf a₀ as
      Measurable.ite (measurableSet_lt (measurable_comp_finite f hf hbest) (hf a))
        measurable_const hbest

/-- Canonical optimal value of subproblem `m` on a general measurable state space `S` under
exogenous dynamics `P_env`. -/
def measRL2OptimalValue {A_m : Type*} [Fintype A_m] [Nonempty A_m]
    (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (rBar_m : S → A_m → ℝ) : ℝ :=
  (1 / (1 - γ)) *
    ∫ s, Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m)
      ∂(measExoOccupancy P_env μ γ)

theorem measRL2OptimalValue_def {A_m : Type*} [Fintype A_m] [Nonempty A_m]
    (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (rBar_m : S → A_m → ℝ) :
    measRL2OptimalValue P_env μ γ rBar_m =
      (1 / (1 - γ)) *
        ∫ s, Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m)
          ∂(measExoOccupancy P_env μ γ) := by rfl

private lemma exists_measurable_sup'_argmax {A_m : Type*} [Fintype A_m] [Nonempty A_m]
    (rBar_m : S → A_m → ℝ) (hr_meas : ∀ a_m : A_m, Measurable fun s ↦ rBar_m s a_m) :
    ∃ a_star : S → A_m,
      (∀ s a_m, rBar_m s a_m ≤ rBar_m s (a_star s)) ∧
      (∀ s, rBar_m s (a_star s) = Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m)) ∧
      @Measurable S A_m _ ⊤ a_star := by
  classical
  let a₀ : A_m := Classical.arbitrary A_m
  let l : List A_m := Finset.univ.toList
  let a_star : S → A_m := foldArgmax rBar_m a₀ l
  have hle : ∀ s a_m, rBar_m s a_m ≤ rBar_m s (a_star s) := fun s a_m ↦
    foldArgmax_le rBar_m a₀ l s a_m
      (List.mem_cons_of_mem a₀ (Finset.mem_toList.mpr (Finset.mem_univ a_m)))
  have hsup : ∀ s, rBar_m s (a_star s) =
      Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m) := fun s ↦
    le_antisymm (Finset.le_sup' (fun a_m ↦ rBar_m s a_m) (Finset.mem_univ (a_star s)))
      (Finset.sup'_le _ _ fun a_m _ ↦ hle s a_m)
  let _ : MeasurableSpace A_m := ⊤; let _ : DiscreteMeasurableSpace A_m := ⟨fun _ ↦ trivial⟩
  exact ⟨a_star, hle, hsup, measurable_foldArgmax rBar_m hr_meas a₀ l⟩

private lemma integrable_sup'_action {A_m : Type*} [Fintype A_m] [Nonempty A_m]
    (d : Measure S) (rBar_m : S → A_m → ℝ)
    (hr_meas : ∀ a_m : A_m, Measurable fun s ↦ rBar_m s a_m)
    (hr_int : ∀ a_m : A_m, Integrable (fun s ↦ rBar_m s a_m) d) :
    Integrable (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m)) d := by
  classical
  let _ : MeasurableSpace A_m := ⊤; let _ : DiscreteMeasurableSpace A_m := ⟨fun _ ↦ trivial⟩
  rcases exists_measurable_sup'_argmax rBar_m hr_meas with ⟨a_star, _, hsup, hmeas⟩
  have hmeas_sup : Measurable fun s ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar_m s a_m) := by
    simp_rw [← hsup]; exact measurable_comp_finite rBar_m hr_meas hmeas
  have hdom : Integrable (fun s ↦ ∑ a_m : A_m, ‖rBar_m s a_m‖) d :=
    integrable_sum Finset.univ fun a_m _ ↦ (hr_int a_m).norm
  refine Integrable.mono' hdom hmeas_sup.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [← hsup]
  exact Finset.single_le_sum (fun a _ ↦ norm_nonneg (rBar_m s a)) (Finset.mem_univ (a_star s))

private lemma measRL2Objective_le_measRL2OptimalValue [∀ m', Finite (A m')]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (m : Fin M) [Fintype (A m)] [Nonempty (A m)] (rBar_m : S → A m → ℝ)
    (hr_meas : ∀ a_m : A m, Measurable fun s ↦ rBar_m s a_m)
    (hr_int : ∀ a_m : A m, Integrable (fun s ↦ rBar_m s a_m) (measExoOccupancy P_env μ γ))
    (p_prev : S → PMF (PrefixAction A m.2.le)) (π_m : SeqGroupPolicy S A m)
    (hp_meas : IsMeasurablePolicy p_prev) (hπ_meas : IsMeasurableSeqPolicy π_m) :
    measRL2Objective P_env μ γ m rBar_m p_prev π_m ≤
      measRL2OptimalValue P_env μ γ rBar_m := by
  let _ : MeasurableSpace (A m) := ⊤
  have hmarg_meas := isMeasurablePolicy_marginalGroupPolicy hp_meas hπ_meas
  have hint_marg : Integrable (fun s ↦ ∑ a_m : A m,
      (marginalGroupPolicy p_prev π_m s a_m).toReal * rBar_m s a_m)
      (measExoOccupancy P_env μ γ) :=
    integrable_policyAvg_of_forall_integrable _ _ hmarg_meas hr_meas hr_int
  have hint_marg' : Integrable (fun s ↦ ∑ a_m : A m,
      (marginalGroupPolicy p_prev π_m s a_m).toReal * rBar_m s a_m)
      (measDiscountedOccupancy (measExoKernel (A m) P_env) μ
        (marginalGroupPolicy p_prev π_m) γ) := by
    rwa [measDiscountedOccupancy_exoKernel_eq]
  rw [measRL2Objective, measProposition1_discounted_to_avg _ μ _ hγ₀ hγ₁ rBar_m hint_marg',
    measDiscountedOccupancy_exoKernel_eq, measRL2OptimalValue]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
  rw [measOccupancyExpect]
  refine integral_mono hint_marg (integrable_sup'_action _ rBar_m hr_meas hr_int) fun s ↦ ?_
  calc
    ∑ a_m : A m, (marginalGroupPolicy p_prev π_m s a_m).toReal * rBar_m s a_m
      ≤ ∑ a_m : A m, (marginalGroupPolicy p_prev π_m s a_m).toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a_m' ↦ rBar_m s a_m') :=
        Finset.sum_le_sum fun a_m _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a_m' ↦ rBar_m s a_m') (Finset.mem_univ a_m)) ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty (fun a_m' ↦ rBar_m s a_m') := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Existence of a measurable deterministic prefix-independent sequential group policy attaining
`measRL2OptimalValue` uniformly across all preceding-group distributions `p_prev`. -/
theorem exists_measurable_opt_seqGroupPolicy (P_env : Kernel S S) (μ : Measure S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (m : Fin M) [Fintype (A m)] [Nonempty (A m)]
    (rBar_m : S → A m → ℝ) (hr_meas : ∀ a_m : A m, Measurable fun s ↦ rBar_m s a_m)
    (hr_int : ∀ a_m : A m, Integrable (fun s ↦ rBar_m s a_m) (measExoOccupancy P_env μ γ)) :
    ∃ π_star : SeqGroupPolicy S A m,
      IsMeasurableSeqPolicy π_star ∧
      ∀ p_prev : S → PMF (PrefixAction A m.2.le),
        measRL2Objective P_env μ γ m rBar_m p_prev π_star =
          measRL2OptimalValue P_env μ γ rBar_m := by
  classical
  let _ : MeasurableSpace (A m) := ⊤
  rcases exists_measurable_sup'_argmax rBar_m hr_meas with ⟨a_star, _, hsup, hmeas⟩
  let π_star : SeqGroupPolicy S A m := fun s _ ↦ PMF.pure (a_star s)
  have hpure_meas : ∀ a_m : A m, Measurable fun s ↦ (PMF.pure (a_star s) a_m).toReal := fun a_m ↦ by
    have heq : (fun s ↦ (PMF.pure (a_star s) a_m).toReal) =
        fun s ↦ if a_star s = a_m then (1 : ℝ) else 0 := funext fun s ↦ by
      simp only [PMF.pure_apply]; by_cases h : a_star s = a_m <;> simp [h, Ne.symm]
    rw [heq]
    exact Measurable.ite (@hmeas _ (by trivial : @MeasurableSet (A m) ⊤ {a_m}))
      measurable_const measurable_const
  refine ⟨π_star, fun _ a_m ↦ hpure_meas a_m, fun p_prev ↦ ?_⟩
  have hmarg : marginalGroupPolicy p_prev π_star = fun s ↦ PMF.pure (a_star s) := by
    funext s; simp only [marginalGroupPolicy_apply, π_star]; rw [PMF.bind_const]
  have hmarg_meas : IsMeasurablePolicy (marginalGroupPolicy p_prev π_star) := by
    rw [hmarg]; exact hpure_meas
  have hint_marg : Integrable (fun s ↦ ∑ a_m : A m,
      (marginalGroupPolicy p_prev π_star s a_m).toReal * rBar_m s a_m)
      (measDiscountedOccupancy (measExoKernel (A m) P_env) μ
        (marginalGroupPolicy p_prev π_star) γ) := by
    rw [measDiscountedOccupancy_exoKernel_eq]
    exact integrable_policyAvg_of_forall_integrable _ _ hmarg_meas hr_meas hr_int
  rw [measRL2Objective, measProposition1_discounted_to_avg _ μ _ hγ₀ hγ₁ rBar_m hint_marg,
    measDiscountedOccupancy_exoKernel_eq, measRL2OptimalValue, measOccupancyExpect]
  congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
  rw [hmarg, Finset.sum_eq_single (a_star s)]
  · simp [hsup s]
  · intro a_m _ hne; simp [PMF.pure_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- General-state unconstrained optimality predicate for subproblem `m` (RL2) over measurable
sequential group policies. -/
def IsMeasurableOptimalRL2 (P_env : Kernel S S) (μ : Measure S) (γ : ℝ) (m : Fin M)
    [Fintype (A m)] (rBar_m : S → A m → ℝ) (p_prev : S → PMF (PrefixAction A m.2.le))
    (π_m : SeqGroupPolicy S A m) : Prop :=
  IsMeasurableSeqPolicy π_m ∧
    ∀ π'_m : SeqGroupPolicy S A m, IsMeasurableSeqPolicy π'_m →
      measRL2Objective P_env μ γ m rBar_m p_prev π'_m ≤
        measRL2Objective P_env μ γ m rBar_m p_prev π_m

theorem isMeasurableOptimalRL2_iff {P_env : Kernel S S} {μ : Measure S} {γ : ℝ} {m : Fin M}
    [Fintype (A m)] {rBar_m : S → A m → ℝ} {p_prev : S → PMF (PrefixAction A m.2.le)}
    {π_m : SeqGroupPolicy S A m} :
    IsMeasurableOptimalRL2 P_env μ γ m rBar_m p_prev π_m ↔
      IsMeasurableSeqPolicy π_m ∧
        ∀ π'_m : SeqGroupPolicy S A m, IsMeasurableSeqPolicy π'_m →
          measRL2Objective P_env μ γ m rBar_m p_prev π'_m ≤
            measRL2Objective P_env μ γ m rBar_m p_prev π_m := Iff.rfl

/-- General-state unconstrained optimality predicate for RL1 over measurable sequential profiles.
-/
def IsMeasurableOptimalRL1Seq [∀ m, Fintype (A m)] (P_env : Kernel S S) (μ : Measure S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) : Prop :=
  (∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) ∧
    ∀ πBar' : ∀ m : Fin M, SeqGroupPolicy S A m,
      (∀ m : Fin M, IsMeasurableSeqPolicy (πBar' m)) →
      measRL1Objective P_env μ γ r (composedJointPolicy πBar') ≤
        measRL1Objective P_env μ γ r (composedJointPolicy πBar)

theorem isMeasurableOptimalRL1Seq_iff [∀ m, Fintype (A m)] {P_env : Kernel S S}
    {μ : Measure S} {γ : ℝ} {r : S → FullAction A → ℝ}
    {πBar : ∀ m : Fin M, SeqGroupPolicy S A m} :
    IsMeasurableOptimalRL1Seq P_env μ γ r πBar ↔
      (∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) ∧
        ∀ πBar' : ∀ m : Fin M, SeqGroupPolicy S A m,
          (∀ m : Fin M, IsMeasurableSeqPolicy (πBar' m)) →
          measRL1Objective P_env μ γ r (composedJointPolicy πBar') ≤
            measRL1Objective P_env μ γ r (composedJointPolicy πBar) := Iff.rfl

/-- General-state unconstrained optimality predicate for RL1 over all measurable stationary
randomized joint policies. -/
def IsMeasurableOptimalRL1All [∀ m, Fintype (A m)] (P_env : Kernel S S) (μ : Measure S) (γ : ℝ)
    (r : S → FullAction A → ℝ) (π : S → PMF (FullAction A)) : Prop :=
  IsMeasurablePolicy π ∧
    ∀ π' : S → PMF (FullAction A), IsMeasurablePolicy π' →
      measRL1Objective P_env μ γ r π' ≤ measRL1Objective P_env μ γ r π

theorem isMeasurableOptimalRL1All_iff [∀ m, Fintype (A m)] {P_env : Kernel S S}
    {μ : Measure S} {γ : ℝ} {r : S → FullAction A → ℝ} {π : S → PMF (FullAction A)} :
    IsMeasurableOptimalRL1All P_env μ γ r π ↔
      IsMeasurablePolicy π ∧
        ∀ π' : S → PMF (FullAction A), IsMeasurablePolicy π' →
          measRL1Objective P_env μ γ r π' ≤ measRL1Objective P_env μ γ r π := Iff.rfl

/-- General-state unconstrained optimality predicate for RL1 over measurable BS-factored policies.
-/
def IsMeasurableOptimalRL1BSFactored {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    (P_env : Kernel S S) (μ : Measure S) (γ : ℝ)
    (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (π_bs : BSFactoredRL1Policy S A_loc) : Prop :=
  IsMeasurableBSFactoredPolicy π_bs ∧
    ∀ π_bs' : BSFactoredRL1Policy S A_loc, IsMeasurableBSFactoredPolicy π_bs' →
      measRL1Objective P_env μ γ r (bsFactoredJointPolicy π_bs') ≤
        measRL1Objective P_env μ γ r (bsFactoredJointPolicy π_bs)

theorem isMeasurableOptimalRL1BSFactored_iff {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    {P_env : Kernel S S} {μ : Measure S} {γ : ℝ}
    {r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ}
    {π_bs : BSFactoredRL1Policy S A_loc} :
    IsMeasurableOptimalRL1BSFactored P_env μ γ r π_bs ↔
      IsMeasurableBSFactoredPolicy π_bs ∧
        ∀ π_bs' : BSFactoredRL1Policy S A_loc, IsMeasurableBSFactoredPolicy π_bs' →
          measRL1Objective P_env μ γ r (bsFactoredJointPolicy π_bs') ≤
            measRL1Objective P_env μ γ r (bsFactoredJointPolicy π_bs) := Iff.rfl

/-- **General-state Lemma 2** on arbitrary `[MeasurableSpace S]`: under exogenous transitions
`P_env`, a measurable policy `π_m` is optimal for RL2 given measurable `p_prev` iff its objective
equals the prefix-independent optimal value `measRL2OptimalValue`. -/
theorem measLemma2_invariant_optimal_value [∀ m, Fintype (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (m : Fin M) [Nonempty (A m)] (rBar_m : S → A m → ℝ)
    (hr_meas : ∀ a_m : A m, Measurable fun s ↦ rBar_m s a_m)
    (hr_int : ∀ a_m : A m, Integrable (fun s ↦ rBar_m s a_m) (measExoOccupancy P_env μ γ))
    (p_prev : S → PMF (PrefixAction A m.2.le)) (hp_meas : IsMeasurablePolicy p_prev)
    (π_m : SeqGroupPolicy S A m) (hπ_meas : IsMeasurableSeqPolicy π_m) :
    IsMeasurableOptimalRL2 P_env μ γ m rBar_m p_prev π_m ↔
      measRL2Objective P_env μ γ m rBar_m p_prev π_m = measRL2OptimalValue P_env μ γ rBar_m := by
  constructor
  · intro hopt
    obtain ⟨π_star, hstar_meas, hstar⟩ :=
      exists_measurable_opt_seqGroupPolicy P_env μ hγ₀ hγ₁ m rBar_m hr_meas hr_int
    refine le_antisymm
      (measRL2Objective_le_measRL2OptimalValue P_env μ hγ₀ hγ₁ m rBar_m hr_meas hr_int
        p_prev π_m hp_meas hπ_meas) ?_
    rw [← hstar p_prev]; exact hopt.2 π_star hstar_meas
  · intro heq; refine ⟨hπ_meas, fun π'_m hπ'_meas ↦ ?_⟩; rw [heq]
    exact measRL2Objective_le_measRL2OptimalValue P_env μ hγ₀ hγ₁ m rBar_m hr_meas hr_int
      p_prev π'_m hp_meas hπ'_meas

/-- **General-state Lemma 2 (Uniqueness across prefixes)**: optimal RL2 values agree across any two
measurable preceding-group action distributions `p_prev₁` and `p_prev₂`. -/
theorem measLemma2_optimal_value_unique_across_prefixes [∀ m, Fintype (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (m : Fin M) [Nonempty (A m)] (rBar_m : S → A m → ℝ)
    (hr_meas : ∀ a_m : A m, Measurable fun s ↦ rBar_m s a_m)
    (hr_int : ∀ a_m : A m, Integrable (fun s ↦ rBar_m s a_m) (measExoOccupancy P_env μ γ))
    (p_prev₁ p_prev₂ : S → PMF (PrefixAction A m.2.le))
    (hp₁ : IsMeasurablePolicy p_prev₁) (hp₂ : IsMeasurablePolicy p_prev₂)
    (π_m₁ π_m₂ : SeqGroupPolicy S A m)
    (h₁ : IsMeasurableOptimalRL2 P_env μ γ m rBar_m p_prev₁ π_m₁)
    (h₂ : IsMeasurableOptimalRL2 P_env μ γ m rBar_m p_prev₂ π_m₂) :
    measRL2Objective P_env μ γ m rBar_m p_prev₁ π_m₁ =
      measRL2Objective P_env μ γ m rBar_m p_prev₂ π_m₂ := by
  rw [(measLemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m rBar_m hr_meas hr_int p_prev₁ hp₁
        π_m₁ h₁.1).mp h₁,
    (measLemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m rBar_m hr_meas hr_int p_prev₂ hp₂
        π_m₂ h₂.1).mp h₂]

private lemma measRL1Objective_le_sum_optimalValue [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (π : S → PMF (FullAction A)) (hπ : IsMeasurablePolicy π) :
    measRL1Objective P_env μ γ r π ≤ ∑ m : Fin M, measRL2OptimalValue P_env μ γ (rBar m) := by
  let _ : MeasurableSpace (FullAction A) := ⊤
  have hr_int_occ : ∀ (m : Fin M) (a_m : A m), Integrable (fun s ↦ rBar m s a_m)
      (measDiscountedOccupancy (measExoKernel (FullAction A) P_env) μ π γ) := fun m a_m ↦ by
    rw [measDiscountedOccupancy_exoKernel_eq]; exact hrBar_int m a_m
  rw [measRL1Objective, measLemma1_obj_decomposition_general (measExoKernel (FullAction A) P_env)
    μ π hπ hγ₀ hγ₁ r rBar hr hrBar_meas hr_int_occ]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hint_m : Integrable (fun s ↦ ∑ a : FullAction A, (π s a).toReal * rBar m s (a m))
      (measDiscountedOccupancy (measExoKernel (FullAction A) P_env) μ π γ) := by
    rw [measDiscountedOccupancy_exoKernel_eq]
    exact integrable_policyAvg_of_forall_integrable _ _ hπ (fun a ↦ hrBar_meas m (a m))
      (fun a ↦ hrBar_int m (a m))
  rw [measProposition1_discounted_to_avg (measExoKernel (FullAction A) P_env) μ π hγ₀ hγ₁
    (fun s a ↦ rBar m s (a m)) hint_m, measDiscountedOccupancy_exoKernel_eq, measRL2OptimalValue]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (sub_nonneg.mpr hγ₁.le))
  rw [measOccupancyExpect]
  have hint_occ : Integrable (fun s ↦ ∑ a : FullAction A, (π s a).toReal * rBar m s (a m))
      (measExoOccupancy P_env μ γ) := by simpa [measDiscountedOccupancy_exoKernel_eq] using hint_m
  refine integral_mono hint_occ
    (integrable_sup'_action _ (rBar m) (hrBar_meas m) (hrBar_int m)) fun s ↦ ?_
  calc
    ∑ a : FullAction A, (π s a).toReal * rBar m s (a m)
      ≤ ∑ a : FullAction A, (π s a).toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar m s a_m) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a_m ↦ rBar m s a_m) (Finset.mem_univ (a m))) ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty (fun a_m ↦ rBar m s a_m) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma forall_isMeasurableOptimalRL2_of_sum_ge [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m))
    (hge : ∑ m : Fin M, measRL2OptimalValue P_env μ γ (rBar m) ≤
      measRL1Objective P_env μ γ r (composedJointPolicy πBar)) :
    ∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
      (prefixJointPMF πBar m.1 m.2.le) (πBar m) := by
  have hdecomp := measLemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int
    πBar hπBar
  have hle : ∀ m : Fin M, measRL2Objective P_env μ γ m (rBar m)
      (prefixJointPMF πBar m.1 m.2.le) (πBar m) ≤ measRL2OptimalValue P_env μ γ (rBar m) :=
    fun m ↦ measRL2Objective_le_measRL2OptimalValue P_env μ hγ₀ hγ₁ m (rBar m) (hrBar_meas m)
      (hrBar_int m) (prefixJointPMF πBar m.1 m.2.le) (πBar m)
      (isMeasurablePolicy_prefixJointPMF πBar hπBar m.1 m.2.le) (hπBar m)
  intro m
  have heq : measRL2Objective P_env μ γ m (rBar m) (prefixJointPMF πBar m.1 m.2.le) (πBar m) =
      measRL2OptimalValue P_env μ γ (rBar m) := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hle m) hne
    have hsum_lt : ∑ j : Fin M, measRL2Objective P_env μ γ j (rBar j)
          (prefixJointPMF πBar j.1 j.2.le) (πBar j) <
        ∑ j : Fin M, measRL2OptimalValue P_env μ γ (rBar j) :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨m, Finset.mem_univ m, hlt⟩
    linarith
  exact (measLemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m (rBar m) (hrBar_meas m)
    (hrBar_int m) (prefixJointPMF πBar m.1 m.2.le)
    (isMeasurablePolicy_prefixJointPMF πBar hπBar m.1 m.2.le) (πBar m) (hπBar m)).mpr heq

private lemma exists_seq_rl1_eq_sum_optimalValue [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ)) :
    ∃ π_star : ∀ m : Fin M, SeqGroupPolicy S A m, (∀ m, IsMeasurableSeqPolicy (π_star m)) ∧
      measRL1Objective P_env μ γ r (composedJointPolicy π_star) =
        ∑ m : Fin M, measRL2OptimalValue P_env μ γ (rBar m) := by
  choose π_star hstar_meas hstar_val using fun m : Fin M ↦
    exists_measurable_opt_seqGroupPolicy P_env μ hγ₀ hγ₁ m (rBar m) (hrBar_meas m) (hrBar_int m)
  refine ⟨π_star, hstar_meas, ?_⟩
  rw [measLemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int π_star
    hstar_meas]
  exact Finset.sum_congr rfl fun m _ ↦ hstar_val m _

/-- **General-state Theorem 1 (Optimality Preservation over all measurable stationary policies)**
on arbitrary `[MeasurableSpace S]` (no `[Fintype S]`). -/
theorem measTheorem1_optimality_preservation_all_policies [∀ m, Fintype (A m)]
    [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    (∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsMeasurableOptimalRL1All P_env μ γ r (composedJointPolicy πBar) := by
  constructor
  · intro hall
    refine ⟨isMeasurablePolicy_composedJointPolicy πBar hπBar, fun π' hπ' ↦ ?_⟩
    have hsum_eq : measRL1Objective P_env μ γ r (composedJointPolicy πBar) =
        ∑ m : Fin M, measRL2OptimalValue P_env μ γ (rBar m) := by
      rw [measLemma1_obj_decomposition P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int πBar hπBar]
      exact Finset.sum_congr rfl fun m _ ↦
        (measLemma2_invariant_optimal_value P_env μ hγ₀ hγ₁ m (rBar m) (hrBar_meas m)
          (hrBar_int m) (prefixJointPMF πBar m.1 m.2.le)
          (isMeasurablePolicy_prefixJointPMF πBar hπBar m.1 m.2.le)
          (πBar m) (hπBar m)).mp (hall m)
    rw [hsum_eq]
    exact measRL1Objective_le_sum_optimalValue P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int π' hπ'
  · intro hopt
    obtain ⟨π_star, hstar_meas, hstar_rl1⟩ := exists_seq_rl1_eq_sum_optimalValue P_env μ hγ₀ hγ₁ r
      rBar hr hrBar_meas hrBar_int
    refine forall_isMeasurableOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int
      πBar hπBar ?_
    rw [← hstar_rl1]; exact hopt.2 (composedJointPolicy π_star)
      (isMeasurablePolicy_composedJointPolicy π_star hstar_meas)

/-- **General-state Theorem 1 (Optimality Preservation over sequential policies)** on arbitrary
`[MeasurableSpace S]` (no `[Fintype S]`). -/
theorem measTheorem1_optimality_preservation [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m)
    (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m)) :
    (∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
        (prefixJointPMF πBar m.1 m.2.le) (πBar m)) ↔
      IsMeasurableOptimalRL1Seq P_env μ γ r πBar := by
  constructor
  · intro hall
    have hall_all := (measTheorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr
      hrBar_meas hrBar_int πBar hπBar).mp hall
    exact ⟨hπBar, fun πBar' hπBar' ↦
      hall_all.2 (composedJointPolicy πBar') (isMeasurablePolicy_composedJointPolicy πBar' hπBar')⟩
  · intro hopt
    obtain ⟨π_star, hstar_meas, hstar_rl1⟩ := exists_seq_rl1_eq_sum_optimalValue P_env μ hγ₀ hγ₁ r
      rBar hr hrBar_meas hrBar_int
    refine forall_isMeasurableOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int
      πBar hπBar ?_
    rw [← hstar_rl1]; exact hopt.2 π_star hstar_meas

/-- **General-state Theorem 1 (BS-factored sequential agents)** on arbitrary `[MeasurableSpace S]`.
-/
theorem measTheorem1_optimality_preservation_bsFactored {BS : Type*} [Fintype BS] [DecidableEq BS]
    {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)] [∀ n m, Nonempty (A_loc n m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (rBar : ∀ m : Fin M, S → (∀ n : BS, A_loc n m) → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : ∀ n : BS, A_loc n m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : ∀ n : BS, A_loc n m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m)
    (hπ_agent : ∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m)) :
    (∀ m : Fin M,
        IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
          (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
          (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsMeasurableOptimalRL1BSFactored P_env μ γ r
        (fun n ↦ composedJointPolicy (π_agent n)) := by
  let πBar : ∀ m : Fin M, SeqGroupPolicy S (fun m ↦ ∀ n, A_loc n m) m :=
    fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m)
  have hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m) := fun m ↦
    isMeasurableSeqPolicy_factoredGroupPolicy (fun n ↦ π_agent n m) (fun n ↦ hπ_agent n m)
  have hcomp : composedJointPolicy πBar =
      bsFactoredJointPolicy (fun n ↦ composedJointPolicy (π_agent n)) :=
    composedJointPolicy_factoredGroupPolicy_eq_bsFactored π_agent
  constructor
  · intro hall
    refine ⟨isMeasurableBSFactored_composed π_agent hπ_agent, fun π_bs' hπ_bs' ↦ ?_⟩; rw [← hcomp]
    exact ((measTheorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr
      hrBar_meas hrBar_int πBar hπBar).mp hall).2 (bsFactoredJointPolicy π_bs')
        (isMeasurablePolicy_bsFactoredJointPolicy π_bs' hπ_bs')
  · intro hopt; classical
    choose a_star hle hsup hmeas_a using fun m : Fin M ↦
      exists_measurable_sup'_argmax (rBar m) (hrBar_meas m)
    let π_bs_star : BSFactoredRL1Policy S A_loc := fun n s ↦ PMF.pure (fun m ↦ a_star m s n)
    have hπ_bs_star_meas : IsMeasurableBSFactoredPolicy π_bs_star := fun n a_n ↦ by
      have hset : MeasurableSet {s : S | (fun m ↦ a_star m s n) = a_n} := by
        rw [show {s : S | (fun m ↦ a_star m s n) = a_n} =
            ⋂ m : Fin M, (a_star m) ⁻¹' {f : ∀ n' : BS, A_loc n' m | f n = a_n m} by
          ext s; simp [funext_iff]]
        exact MeasurableSet.iInter fun m ↦ by
          let _ : MeasurableSpace (∀ n' : BS, A_loc n' m) := ⊤; exact hmeas_a m trivial
      rw [show (fun s ↦ (π_bs_star n s a_n).toReal) =
          fun s ↦ if (fun m ↦ a_star m s n) = a_n then (1 : ℝ) else 0 from funext fun s ↦ by
        simp only [π_bs_star, PMF.pure_apply]; by_cases h : (fun m ↦ a_star m s n) = a_n <;>
          simp [h, Ne.symm]]
      exact Measurable.ite hset measurable_const measurable_const
    have hpure : bsFactoredJointPolicy π_bs_star = fun s ↦ PMF.pure (fun m ↦ a_star m s) := by
      funext s; rw [bsFactoredJointPolicy_def]; dsimp only [π_bs_star]
      rw [prodPMF_pure, PMF.pure_map]
    have hpure_meas := isMeasurablePolicy_bsFactoredJointPolicy π_bs_star hπ_bs_star_meas
    let _ : MeasurableSpace (FullAction (fun m ↦ ∀ n, A_loc n m)) := ⊤
    have hstar_val : measRL1Objective P_env μ γ r (bsFactoredJointPolicy π_bs_star) =
        ∑ m : Fin M, measRL2OptimalValue P_env μ γ (rBar m) := by
      have hr_occ : ∀ (m : Fin M) (a_m : ∀ n : BS, A_loc n m), Integrable (fun s ↦ rBar m s a_m)
          (measDiscountedOccupancy (measExoKernel _ P_env) μ (bsFactoredJointPolicy π_bs_star) γ) :=
        fun m a_m ↦ by rw [measDiscountedOccupancy_exoKernel_eq]; exact hrBar_int m a_m
      rw [measRL1Objective, measLemma1_obj_decomposition_general _ μ _ hpure_meas hγ₀ hγ₁ r rBar
        hr hrBar_meas hr_occ]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hint_m : Integrable (fun s ↦ ∑ a : FullAction (fun m ↦ ∀ n, A_loc n m),
          (bsFactoredJointPolicy π_bs_star s a).toReal * rBar m s (a m))
          (measDiscountedOccupancy (measExoKernel _ P_env) μ
            (bsFactoredJointPolicy π_bs_star) γ) := by
        rw [measDiscountedOccupancy_exoKernel_eq]
        exact integrable_policyAvg_of_forall_integrable _ _ hpure_meas
          (fun a ↦ hrBar_meas m (a m)) (fun a ↦ hrBar_int m (a m))
      rw [measProposition1_discounted_to_avg _ μ _ hγ₀ hγ₁ _ hint_m,
        measDiscountedOccupancy_exoKernel_eq, measRL2OptimalValue, measOccupancyExpect]
      congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
      rw [hpure, Finset.sum_eq_single (fun m' ↦ a_star m' s)]
      · simp [hsup m s]
      · intro a _ hne; simp [PMF.pure_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine forall_isMeasurableOptimalRL2_of_sum_ge P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas hrBar_int
      πBar hπBar ?_
    rw [hcomp, ← hstar_val]; exact hopt.2 π_bs_star hπ_bs_star_meas

/-- Companion equivalence of general-state Theorem 1 for BS-factored agents against all
measurable stationary joint policies. -/
theorem measTheorem1_optimality_preservation_bsFactored_all_policies {BS : Type*} [Fintype BS]
    [DecidableEq BS] {A_loc : BS → Fin M → Type*} [∀ n m, Fintype (A_loc n m)]
    [∀ n m, Nonempty (A_loc n m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction (fun m ↦ ∀ n, A_loc n m) → ℝ)
    (rBar : ∀ m : Fin M, S → (∀ n : BS, A_loc n m) → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : ∀ n : BS, A_loc n m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : ∀ n : BS, A_loc n m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (π_agent : ∀ (n : BS) (m : Fin M), LocalSeqAgentPolicy S A_loc n m)
    (hπ_agent : ∀ n m, IsMeasurableLocalSeqPolicy (π_agent n m)) :
    (∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
        (prefixJointPMF (fun m' ↦ factoredGroupPolicy (fun n ↦ π_agent n m')) m.1 m.2.le)
        (factoredGroupPolicy (fun n ↦ π_agent n m))) ↔
      IsMeasurableOptimalRL1All P_env μ γ r
        (composedJointPolicy (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))) :=
  measTheorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas
    hrBar_int (fun m ↦ factoredGroupPolicy (fun n ↦ π_agent n m))
    (fun m ↦ isMeasurableSeqPolicy_factoredGroupPolicy _ (fun n ↦ hπ_agent n m))

/-- General-state constrained optimality when an unconstrained-optimal measurable sequential
profile satisfies a feasibility predicate `IsFeasible`. -/
theorem measTheorem1_constrained_of_feasible [∀ m, Fintype (A m)] [∀ m, Nonempty (A m)]
    (P_env : Kernel S S) (μ : Measure S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (r : S → FullAction A → ℝ) (rBar : ∀ m : Fin M, S → A m → ℝ)
    (hr : SatisfiesRewardDecomposition r rBar)
    (hrBar_meas : ∀ (m : Fin M) (a_m : A m), Measurable fun s ↦ rBar m s a_m)
    (hrBar_int : ∀ (m : Fin M) (a_m : A m),
      Integrable (fun s ↦ rBar m s a_m) (measExoOccupancy P_env μ γ))
    (IsFeasible : (S → PMF (FullAction A)) → Prop)
    (πBar : ∀ m : Fin M, SeqGroupPolicy S A m) (hπBar : ∀ m : Fin M, IsMeasurableSeqPolicy (πBar m))
    (hopt : ∀ m : Fin M, IsMeasurableOptimalRL2 P_env μ γ m (rBar m)
      (prefixJointPMF πBar m.1 m.2.le) (πBar m))
    (hfeas : IsFeasible (composedJointPolicy πBar)) :
    IsFeasible (composedJointPolicy πBar) ∧
      ∀ π' : S → PMF (FullAction A), IsMeasurablePolicy π' → IsFeasible π' →
        measRL1Objective P_env μ γ r π' ≤
          measRL1Objective P_env μ γ r (composedJointPolicy πBar) :=
  ⟨hfeas, fun π' hπ' _ ↦
    ((measTheorem1_optimality_preservation_all_policies P_env μ hγ₀ hγ₁ r rBar hr hrBar_meas
      hrBar_int πBar hπBar).mp hopt).2 π' hπ'⟩

end ObjectivesAndLemmas
end MeasurableLemma12Theorem1
end Papers.arxiv_2601_13883
