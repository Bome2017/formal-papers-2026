module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.MDP
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.MarkovChain.ClosedClass

/-!
# Stochastic Shortest Path Models, Proper Policies, and Bellman Uniqueness

Stochastic shortest path (SSP) assumptions (`ass:boeunique1`, `ass:boeunique2`), finite-state
absorbing Markov chain dichotomy between proper policies and non-goal recurrent states, contraction
analysis of proper policy Bellman operators, and Theorem 1 (`\label{thmvunique}`) proving uniqueness
of the optimal value function `V^*` and existence of an optimal proper deterministic stationary
policy via policy iteration under standard Lean axioms for `arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».FiniteMDP.IsSSP`: Assumption 1 (`\label{ass:boeunique1}`), unique
  zero-reward absorbing goal state `(sg, ag)`.
- `Papers.«arxiv-2606.04845».FiniteMDP.IsProperPolicy`,
  `Papers.«arxiv-2606.04845».FiniteMDP.IsProperDetPolicy`,
  `Papers.«arxiv-2606.04845».FiniteMDP.IsImproperDetPolicy`: proper and improper stationary
  policies.
- `Papers.«arxiv-2606.04845».FiniteMDP.HasAssumption2`: Assumption 2 (`\label{ass:boeunique2}`),
  existence of a proper deterministic policy and `-∞` return for every improper deterministic
  policy.
- `Papers.«arxiv-2606.04845».FiniteMDP.improper_detPolicy_iff_exists_recurrent_ne_goal`,
  `Papers.«arxiv-2606.04845».FiniteMDP.exists_closed_recurrent_class_ne_goal_of_improper`:
  finite-state absorbing Markov chain characterization of improper policies via closed non-goal
  recurrent classes.
- `Papers.«arxiv-2606.04845».FiniteMDP.properValue`,
  `Papers.«arxiv-2606.04845».FiniteMDP.properDetValue`: unique value vector of a proper policy and
  convergence of finite-horizon expected returns.
- `Papers.«arxiv-2606.04845».FiniteMDP.optSSPValue`,
  `Papers.«arxiv-2606.04845».FiniteMDP.bellmanVOp_unique_fixedPoint`,
  `Papers.«arxiv-2606.04845».FiniteMDP.exists_optimal_proper_detPolicy`,
  `Papers.«arxiv-2606.04845».FiniteMDP.properValue_le_optSSPValue`: Theorem 1
  (`\label{thmvunique}`).

## Source correspondence

- `sections/prelim.tex:34-40`: `IsSSP` (`\label{ass:boeunique1}`), `IsProperDetPolicy`,
  `IsImproperDetPolicy`, `HasAssumption2` (`\label{ass:boeunique2}`).
- `sections/prelim.tex:45-60`: `optSSPValue`, `bellmanVOp_unique_fixedPoint`,
  `exists_optimal_proper_detPolicy`, `properValue_le_optSSPValue` (`\label{thmvunique}`).
- `sections/appendix.tex:278-281,387-397`:
  `exists_closed_recurrent_class_ne_goal_of_improper`,
  `improper_detPolicy_iff_exists_recurrent_ne_goal`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

namespace FiniteMDP

section SSPAssumptions

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Assumption 1 (`\label{ass:boeunique1}`): stochastic shortest path (SSP) structure with
discount factor `γ = 1` and a unique zero-reward absorbing goal state `(sg, ag)`. -/
structure IsSSP (sg : S) (ag : A) : Prop where
  /-- Admissible action set at the goal state is the singleton `{ag}`. -/
  admissible_goal : M.admissible sg = {ag}
  /-- Transitions out of `(sg, ag)` remain at `sg` deterministically. -/
  trans_goal : M.trans sg ag = PMF.pure sg
  /-- Rewards at `(sg, ag)` are deterministically `0`. -/
  reward_goal : M.reward sg ag = Measure.dirac 0
  /-- `sg` is the unique zero-reward absorbing state. -/
  unique_goal : ∀ s', M.admissible s' = {ag} → M.trans s' ag = PMF.pure s' →
    M.reward s' ag = Measure.dirac 0 → s' = sg

namespace IsSSP

variable {M}

lemma meanReward_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) :
    M.meanReward sg ag = 0 := by
  rw [FiniteMDP.meanReward_def, hSSP.reward_goal]
  simp

lemma bellmanQVal_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {V : S → ℝ}
    (hV : V sg = 0) : M.bellmanQVal 1 V sg ag = 0 := by
  classical
  rw [FiniteMDP.bellmanQVal_def]
  simp [hSSP.meanReward_goal, hSSP.trans_goal, PMF.pure_apply, apply_ite ENNReal.toReal, hV]

lemma bellmanVOp_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {V : S → ℝ}
    (hV : V sg = 0) : M.bellmanVOp 1 V sg = 0 := by
  classical
  have hmax : M.bellmanVOp 1 V sg = finsetMax {ag} (Finset.singleton_nonempty ag)
      (M.bellmanQVal 1 V sg) := by
    simp [FiniteMDP.bellmanVOp_apply, hSSP.admissible_goal]
  rw [hmax, finsetMax_def]
  simp [hSSP.bellmanQVal_goal hV]

lemma bellmanQOp_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {Q : S → A → ℝ}
    (hQ : Q sg ag = 0) : M.bellmanQOp 1 Q sg ag = 0 := by
  classical
  rw [FiniteMDP.bellmanQOp_def]
  simp [hSSP.meanReward_goal, hSSP.trans_goal, PMF.pure_apply, apply_ite ENNReal.toReal,
    hSSP.admissible_goal, finsetMax_def, hQ]

lemma statePMF_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A}
    (hπ : M.IsAdmissiblePolicy π) : M.statePMF π sg = PMF.pure sg := by
  classical
  have hsupp : ∀ a : A, a ≠ ag → π sg a = 0 := by
    intro a ha
    by_contra hne
    have hmem := (M.isAdmissiblePolicy_iff π).1 hπ sg a hne
    rw [hSSP.admissible_goal, Finset.mem_singleton] at hmem
    exact ha hmem
  have hag1 : π sg ag = 1 := by
    have htot := (π sg).tsum_coe
    rw [tsum_fintype, Finset.sum_eq_single ag (fun b _ hb ↦ hsupp b hb)
      (fun h ↦ absurd (Finset.mem_univ ag) h)] at htot
    exact htot
  ext s'
  rw [FiniteMDP.statePMF_apply, Finset.sum_eq_single ag
    (fun b _ hb ↦ by simp [hsupp b hb]) (fun h ↦ absurd (Finset.mem_univ ag) h),
    hag1, one_mul, hSSP.trans_goal]

lemma stateKernel_goal_apply_singleton_self [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    M.stateKernel π sg {sg} = 1 := by
  classical
  rw [FiniteMDP.stateKernel_apply_singleton, hSSP.statePMF_goal hπ, PMF.pure_apply]
  simp

lemma stateKernel_goal_apply_singleton_ne [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {s' : S} (hs' : s' ≠ sg) : M.stateKernel π sg {s'} = 0 := by
  classical
  rw [FiniteMDP.stateKernel_apply_singleton, hSSP.statePMF_goal hπ, PMF.pure_apply]
  simp [hs']

lemma stateKernel_goal_pow_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (t : ℕ) : (M.stateKernel π ^ t) sg {sg} = 1 := by
  induction t with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _)]
    rfl
  | succ t ih =>
    have hstep := hSSP.stateKernel_goal_apply_singleton_self hπ
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = (M.stateKernel π ^ t) sg {sg} * M.stateKernel π sg {sg} := by
          rw [ih, hstep, mul_one]
      _ ≤ (M.stateKernel π ^ (t + 1)) sg {sg} := by
          simpa [pow_one] using
            Kernel.pow_apply_singleton_mul_le_pow_add_apply (M.stateKernel π) t 1 sg sg

lemma stateKernel_pow_goal_mono [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (t : ℕ) (s : S) : (M.stateKernel π ^ t) s {sg} ≤ (M.stateKernel π ^ (t + 1)) s {sg} := by
  rw [Kernel.pow_add_apply_singleton, tsum_fintype, pow_one]
  have h1 := hSSP.stateKernel_goal_apply_singleton_self hπ
  calc (M.stateKernel π ^ t) s {sg}
      = (M.stateKernel π ^ t) s {sg} * M.stateKernel π sg {sg} := by rw [h1, mul_one]
    _ ≤ ∑ c : S, (M.stateKernel π ^ t) s {c} * M.stateKernel π c {sg} :=
      Finset.single_le_sum (f := fun c ↦ (M.stateKernel π ^ t) s {c} * M.stateKernel π c {sg})
        (fun _ _ ↦ bot_le) (Finset.mem_univ sg)

lemma stateKernel_pow_goal_le_of_le [MeasurableSpace S] [MeasurableSingletonClass S]
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {m n : ℕ} (hmn : m ≤ n) (s : S) :
    (M.stateKernel π ^ m) s {sg} ≤ (M.stateKernel π ^ n) s {sg} := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hSSP.stateKernel_pow_goal_mono hπ _ s)

end IsSSP

end SSPAssumptions

section PolicyProperness

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A stationary admissible policy `π` is **proper** if
`lim_{t → ∞} p^π(S_t = s^g | S_0 = s_0) = 1` for every initial state `s_0 ∈ S`. -/
def IsProperPolicy (sg : S) (π : S → PMF A) : Prop :=
  M.IsAdmissiblePolicy π ∧
    ∀ s₀ : S, Tendsto (fun t ↦ ((M.stateKernel π ^ t) s₀ {sg}).toReal) atTop (𝓝 1)

lemma isProperPolicy_def (sg : S) (π : S → PMF A) :
    M.IsProperPolicy sg π = (M.IsAdmissiblePolicy π ∧
      ∀ s₀ : S, Tendsto (fun t ↦ ((M.stateKernel π ^ t) s₀ {sg}).toReal) atTop (𝓝 1)) := rfl

/-- A deterministic stationary policy `μ` is **proper** (`\label{sec:prelim}`, line 37) if
`lim_{t → ∞} p^μ(S_t = s^g | S_0 = s_0) = 1` for all `s_0 ∈ S`. -/
def IsProperDetPolicy (sg : S) (μ : S → A) : Prop :=
  M.IsAdmissibleDetPolicy μ ∧
    ∀ s₀ : S, Tendsto (fun t ↦ ((M.stateKernel (detPolicy μ) ^ t) s₀ {sg}).toReal)
      atTop (𝓝 1)

lemma isProperDetPolicy_def (sg : S) (μ : S → A) :
    M.IsProperDetPolicy sg μ = (M.IsAdmissibleDetPolicy μ ∧
      ∀ s₀ : S, Tendsto (fun t ↦ ((M.stateKernel (detPolicy μ) ^ t) s₀ {sg}).toReal)
        atTop (𝓝 1)) := rfl

@[simp]
lemma isProperPolicy_detPolicy_iff (sg : S) (μ : S → A) :
    M.IsProperPolicy sg (detPolicy μ) ↔ M.IsProperDetPolicy sg μ := by
  simp [isProperPolicy_def, isProperDetPolicy_def]

/-- An admissible deterministic stationary policy is **improper** if it is not proper. -/
def IsImproperDetPolicy (sg : S) (μ : S → A) : Prop :=
  M.IsAdmissibleDetPolicy μ ∧ ¬ M.IsProperDetPolicy sg μ

lemma isImproperDetPolicy_def (sg : S) (μ : S → A) :
    M.IsImproperDetPolicy sg μ = (M.IsAdmissibleDetPolicy μ ∧ ¬ M.IsProperDetPolicy sg μ) := rfl

/-- Expected finite-horizon cumulative return under deterministic policy `μ` started at `s`. -/
def finiteHorizonDetReturn (μ : S → A) (T : ℕ) (s : S) : ℝ :=
  M.finiteHorizonReturn 1 (detPolicy μ) T s

/-- Value `V^μ(s) = -∞` expressed as convergence of expected finite-horizon cumulative returns
to `-∞ : EReal`. -/
def HasDetReturnMinusInf (μ : S → A) (s : S) : Prop :=
  Tendsto (fun T ↦ (M.finiteHorizonDetReturn μ T s : EReal)) atTop (𝓝 ⊥)

/-- Assumption 2 (`\label{ass:boeunique2}`): there exists at least one proper deterministic
stationary policy, and every improper deterministic stationary policy attains expected return `-∞`
at some state. -/
def HasAssumption2 (sg : S) : Prop :=
  (∃ μ, M.IsProperDetPolicy sg μ) ∧
    ∀ μ, M.IsImproperDetPolicy sg μ → ∃ s : S, M.HasDetReturnMinusInf μ s

lemma hasAssumption2_def (sg : S) :
    M.HasAssumption2 sg = ((∃ μ, M.IsProperDetPolicy sg μ) ∧
      ∀ μ, M.IsImproperDetPolicy sg μ → ∃ s : S, M.HasDetReturnMinusInf μ s) := rfl

end PolicyProperness

section ClosedClassDichotomy

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)
  [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma reaches_goal_eq_self {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {z : S}
    (hreach : (M.stateKernel π).Reaches sg z) : z = sg := by
  classical
  obtain ⟨n, hn⟩ := (Kernel.reaches_def sg z).1 hreach
  by_contra hne
  have h1 : ((M.stateKernel π ^ n) sg {sg}).toReal = 1 := by
    rw [hSSP.stateKernel_goal_pow_singleton hπ n, ENNReal.toReal_one]
  have hsub : ({z, sg} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
  have htot : (∑ x : S, ((M.stateKernel π ^ n) sg {x}).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
    simp [measure_univ]
  have hle : ((M.stateKernel π ^ n) sg {z}).toReal +
      ((M.stateKernel π ^ n) sg {sg}).toReal ≤ 1 := by
    rw [← htot, ← Finset.sum_pair hne (f := fun x ↦ ((M.stateKernel π ^ n) sg {x}).toReal)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hz0 : ((M.stateKernel π ^ n) sg {z}).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := (M.stateKernel π ^ n) sg {z})]
  have hz_pos : 0 < ((M.stateKernel π ^ n) sg {z}).toReal :=
    ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  linarith

lemma notMem_communicatingClass_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {sr : S} (hsr : sr ≠ sg) :
    sg ∉ (M.stateKernel π).communicatingClass sr := by
  intro hmem
  have hcomm := (Kernel.mem_communicatingClass_iff sr sg).1 hmem
  exact hsr (reaches_goal_eq_self M hSSP hπ ((Kernel.communicates_def sr sg).1 hcomm).2)

lemma isRecurrent_ne_goal_not_proper {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) {sr : S} (hsr : sr ≠ sg)
    (hrec : (M.stateKernel π).IsRecurrent sr) : ¬ M.IsProperPolicy sg π := by
  intro hprop
  let κ := M.stateKernel π
  let C := κ.communicatingClass sr
  have hclosed : κ.IsClosedSet C := hrec.isClosedSet_communicatingClass
  have hnot : sg ∉ C := M.notMem_communicatingClass_goal hSSP hπ hsr
  have hsr_mem : sr ∈ C := (Kernel.mem_communicatingClass_iff sr sr).2 (Kernel.Communicates.refl sr)
  have hzero : ∀ t : ℕ, ((κ ^ t) sr {sg}).toReal = 0 := by
    intro t
    have hcompl : (κ ^ t) sr Cᶜ = 0 :=
      Kernel.pow_apply_compl_eq_zero κ (κ.measurableSet_communicatingClass sr) hclosed t hsr_mem
    have hle : (κ ^ t) sr {sg} ≤ (κ ^ t) sr Cᶜ :=
      measure_mono (Set.singleton_subset_iff.2 hnot)
    rw [le_zero_iff.1 (hle.trans_eq hcompl), ENNReal.toReal_zero]
  have hlim : Tendsto (fun t ↦ ((κ ^ t) sr {sg}).toReal) atTop (𝓝 0) := by
    simp_rw [hzero]; exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim (hprop.2 sr))

private lemma isProperPolicy_of_forall_closedClass_eq_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (hno : ∀ y : S, (M.stateKernel π).IsClosedSet ((M.stateKernel π).communicatingClass y) →
      y = sg) : M.IsProperPolicy sg π := by
  classical
  refine ⟨hπ, fun s₀ ↦ ?_⟩
  let κ := M.stateKernel π
  have hreach : ∀ s : S, ∃ n : ℕ, 0 < ((κ ^ n) s {sg}).toReal := by
    intro s
    obtain ⟨y, hsy, hyclosed⟩ := Kernel.exists_reaches_isClosedSet_communicatingClass κ s
    have hy : y = sg := hno y hyclosed
    subst hy
    obtain ⟨n, hn⟩ := (Kernel.reaches_def s y).1 hsy
    exact ⟨n, ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)⟩
  choose nfn hnfn using hreach
  let T₀ : ℕ := max 1 (Finset.univ.sup nfn)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hT₀_lower : ∀ s : S, 0 < ((κ ^ T₀) s {sg}).toReal := by
    intro s
    have hle : nfn s ≤ T₀ := (Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _)
    exact (hnfn s).trans_le (ENNReal.toReal_mono (measure_ne_top _ _)
      (hSSP.stateKernel_pow_goal_le_of_le hπ hle s))
  let f : S → ℝ := fun s ↦ ((κ ^ T₀) s {sg}).toReal
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' ⟨sg, Finset.mem_univ sg⟩ f
  let δ : ℝ := f s_min
  have hδ_pos : 0 < δ := hT₀_lower s_min
  have hδ_le : ∀ s : S, δ ≤ f s := fun s ↦ by
    dsimp [δ]; rw [← hs_min]; exact Finset.inf'_le f (Finset.mem_univ s)
  have hsg1 : f sg = 1 := by
    dsimp [f, κ]
    rw [hSSP.stateKernel_goal_pow_singleton hπ T₀, ENNReal.toReal_one]
  have hδ_le_one : δ ≤ 1 := (hδ_le sg).trans_eq hsg1
  have hdecay : ∀ (k : ℕ) (s : S), 1 - ((κ ^ (k * T₀)) s {sg}).toReal ≤ (1 - δ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro s
      simp only [zero_mul, pow_zero]
      exact sub_le_self 1 ENNReal.toReal_nonneg
    | succ k ih =>
      intro s
      have hcomp : ((κ ^ ((k + 1) * T₀)) s {sg}).toReal =
          ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal * f s' := by
        rw [add_mul, one_mul, Kernel.pow_add_apply_singleton, tsum_fintype,
          ENNReal.toReal_sum
            (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
        refine Finset.sum_congr rfl fun s' _ ↦ ENNReal.toReal_mul
      have htot : ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
        simp [measure_univ]
      have hstep : 1 - ((κ ^ ((k + 1) * T₀)) s {sg}).toReal ≤
          (1 - δ) * (1 - ((κ ^ (k * T₀)) s {sg}).toReal) := by
        rw [hcomp]
        have hlow : δ + (1 - δ) * ((κ ^ (k * T₀)) s {sg}).toReal ≤
            ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal * f s' := by
          calc δ + (1 - δ) * ((κ ^ (k * T₀)) s {sg}).toReal
              = δ * (∑ s' ∈ Finset.univ.erase sg, ((κ ^ (k * T₀)) s {s'}).toReal) +
                  ((κ ^ (k * T₀)) s {sg}).toReal * 1 := by
                have hs := Finset.sum_erase_add (Finset.univ : Finset S)
                  (fun s' ↦ ((κ ^ (k * T₀)) s {s'}).toReal) (Finset.mem_univ sg)
                rw [htot] at hs
                nlinarith
            _ ≤ (∑ s' ∈ Finset.univ.erase sg, ((κ ^ (k * T₀)) s {s'}).toReal * f s') +
                  ((κ ^ (k * T₀)) s {sg}).toReal * f sg := by
                gcongr
                · rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun s' _ ↦ ?_
                  rw [mul_comm]
                  exact mul_le_mul_of_nonneg_left (hδ_le s') ENNReal.toReal_nonneg
                · rw [hsg1]
            _ = ∑ s' : S, ((κ ^ (k * T₀)) s {s'}).toReal * f s' :=
                Finset.sum_erase_add _ _ (Finset.mem_univ sg)
        linarith
      calc 1 - ((κ ^ ((k + 1) * T₀)) s {sg}).toReal
          ≤ (1 - δ) * (1 - ((κ ^ (k * T₀)) s {sg}).toReal) := hstep
        _ ≤ (1 - δ) * (1 - δ) ^ k := mul_le_mul_of_nonneg_left (ih s) (by linarith)
        _ = (1 - δ) ^ (k + 1) := by rw [pow_succ']
  have hdiv : Tendsto (fun t : ℕ ↦ t / T₀) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b * T₀, fun n hn ↦ (Nat.le_div_iff_mul_le hT₀_pos).2 hn⟩
  have hpow0 : Tendsto (fun t : ℕ ↦ (1 - δ) ^ (t / T₀)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp hdiv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpow0
  have hle_t : (t / T₀) * T₀ ≤ t := Nat.div_mul_le_self t T₀
  have hmono : ((κ ^ ((t / T₀) * T₀)) s₀ {sg}).toReal ≤ ((κ ^ t) s₀ {sg}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hSSP.stateKernel_pow_goal_le_of_le hπ hle_t s₀)
  have hle1 : ((κ ^ t) s₀ {sg}).toReal ≤ 1 := by
    have hprob : (κ ^ t) s₀ {sg} ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hprob
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hsub1 : 1 - ((κ ^ t) s₀ {sg}).toReal ≤ 1 - ((κ ^ ((t / T₀) * T₀)) s₀ {sg}).toReal := by
    linarith
  exact hsub1.trans (hdecay (t / T₀) s₀)

/-- If an admissible policy `π` is not proper on an SSP, there exists a non-goal state `sr ≠ sg`
whose communicating class `C` is closed, avoids `sg`, consists entirely of recurrent states, and
traps trajectories started in `C`. -/
theorem exists_closed_recurrent_class_ne_goal_of_improper {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) (hnprop : ¬ M.IsProperPolicy sg π) :
    ∃ sr : S, sr ≠ sg ∧
      (M.stateKernel π).IsClosedSet ((M.stateKernel π).communicatingClass sr) ∧
      sg ∉ (M.stateKernel π).communicatingClass sr ∧
      (∀ x ∈ (M.stateKernel π).communicatingClass sr, (M.stateKernel π).IsRecurrent x) ∧
      ∀ t : ℕ, ∀ x ∈ (M.stateKernel π).communicatingClass sr,
        (M.stateKernel π ^ t) x ((M.stateKernel π).communicatingClass sr) = 1 := by
  by_contra hall
  push Not at hall
  have hno : ∀ y : S, (M.stateKernel π).IsClosedSet ((M.stateKernel π).communicatingClass y) →
      y = sg := by
    intro y hyclosed
    by_contra hyne
    let κ := M.stateKernel π
    let C := κ.communicatingClass y
    have hC_meas : MeasurableSet C := κ.measurableSet_communicatingClass y
    have hMK : IsMarkovKernel (κ.subtype hC_meas) :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).2 hyclosed
    have hIrr : Kernel.IsIrreducible Measure.count (κ.subtype hC_meas) :=
      Kernel.isIrreducible_subtype_communicatingClass y
    have hrec : ∀ x ∈ C, κ.IsRecurrent x := fun x hx ↦
      (Kernel.isRecurrent_subtype_iff κ hC_meas (⟨x, hx⟩ : C)).1
        (Kernel.isRecurrent_of_finite (κ := κ.subtype hC_meas) (⟨x, hx⟩ : C))
    have hstay : ∀ t : ℕ, ∀ x ∈ C, (κ ^ t) x C = 1 := by
      intro t x hx
      rw [← prob_compl_eq_zero_iff hC_meas]
      exact Kernel.pow_apply_compl_eq_zero κ hC_meas hyclosed t hx
    obtain ⟨t, x, hx, hne⟩ :=
      hall y hyne hyclosed (M.notMem_communicatingClass_goal hSSP hπ hyne) hrec
    exact hne (hstay t x hx)
  exact hnprop (M.isProperPolicy_of_forall_closedClass_eq_goal hSSP hπ hno)

/-- Equivalent form of Lemma 7 (`\label{lem:nongoalrecurstate}`) for a fixed deterministic policy:
`μ` is improper iff it admits a recurrent non-goal state. -/
theorem improper_detPolicy_iff_exists_recurrent_ne_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (μ : S → A) :
    M.IsImproperDetPolicy sg μ ↔
      M.IsAdmissibleDetPolicy μ ∧
        ∃ sr : S, sr ≠ sg ∧ (M.stateKernel (detPolicy μ)).IsRecurrent sr := by
  refine ⟨fun ⟨hadm, hnprop⟩ ↦ ⟨hadm, ?_⟩, fun ⟨hadm, sr, hsr, hrec⟩ ↦ ⟨hadm, fun hp ↦ ?_⟩⟩
  · have hnprop' : ¬ M.IsProperPolicy sg (detPolicy μ) := by
      rwa [M.isProperPolicy_detPolicy_iff]
    obtain ⟨sr, hsr, _, _, hrec, _⟩ :=
      M.exists_closed_recurrent_class_ne_goal_of_improper hSSP
        ((M.isAdmissiblePolicy_detPolicy_iff μ).2 hadm) hnprop'
    exact ⟨sr, hsr, hrec sr
      ((Kernel.mem_communicatingClass_iff sr sr).2 (Kernel.Communicates.refl sr))⟩
  · exact M.isRecurrent_ne_goal_not_proper hSSP ((M.isAdmissiblePolicy_detPolicy_iff μ).2 hadm)
      hsr hrec ((M.isProperPolicy_detPolicy_iff sg μ).2 hp)

end ClosedClassDichotomy

section ProperContraction

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)
  [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma exists_pow_goal_ge_half {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ s : S, 1 / 2 ≤ ((M.stateKernel π ^ T₀) s {sg}).toReal := by
  classical
  have hTs : ∀ s : S, ∃ T : ℕ, 1 / 2 ≤ ((M.stateKernel π ^ T) s {sg}).toReal := by
    intro s
    obtain ⟨T, hT⟩ :=
      ((hπ.2 s).eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
    exact ⟨T, hT T le_rfl⟩
  choose T_fn hT_fn using hTs
  let T₀ := max 1 (Finset.univ.sup T_fn)
  refine ⟨T₀, le_max_left _ _, fun s ↦ ?_⟩
  have hTs_le : T_fn s ≤ T₀ := (Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _)
  exact (hT_fn s).trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (hSSP.stateKernel_pow_goal_le_of_le hπ.1 hTs_le s))

/-- Subspace of value vectors vanishing at the goal state `sg`. -/
abbrev VZero (S : Type*) (sg : S) : Type _ := {V : S → ℝ // V sg = 0}

local instance instNonemptyVZero (sg : S) : Nonempty (VZero S sg) := ⟨⟨0, rfl⟩⟩

private lemma isClosed_vZero (S : Type*) (sg : S) : IsClosed {V : S → ℝ | V sg = 0} :=
  isClosed_eq (continuous_apply sg) continuous_const

local instance instCompleteSpaceVZero (sg : S) : CompleteSpace (VZero S sg) :=
  (isClosed_vZero S sg).completeSpace_coe

/-- Policy Bellman operator `policyBellmanVOp 1 π` restricted to `VZero S sg`. -/
def policyOpZero {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (π : S → PMF A)
    (hπ : M.IsAdmissiblePolicy π) (V : VZero S sg) : VZero S sg :=
  ⟨M.policyBellmanVOp 1 π V.1, by
    classical
    have hsupp : ∀ a : A, a ≠ ag → π sg a = 0 := by
      intro a ha
      by_contra hne
      have hmem := (M.isAdmissiblePolicy_iff π).1 hπ sg a hne
      rw [hSSP.admissible_goal, Finset.mem_singleton] at hmem
      exact ha hmem
    have hag1 : π sg ag = 1 := by
      have htot := (π sg).tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single ag (fun b _ hb ↦ hsupp b hb)
        (fun h ↦ absurd (Finset.mem_univ ag) h)] at htot
      exact htot
    rw [policyBellmanVOp_apply, Finset.sum_eq_single ag
      (fun b _ hb ↦ by simp [hsupp b hb]) (fun h ↦ absurd (Finset.mem_univ ag) h),
      hag1, ENNReal.toReal_one, one_mul, hSSP.bellmanQVal_goal V.2]⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma policyOpZero_iterate_apply {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (π : S → PMF A) (hπ : M.IsAdmissiblePolicy π) (k : ℕ) (V : VZero S sg) :
    ((M.policyOpZero hSSP π hπ)^[k] V).1 = (M.policyBellmanVOp 1 π)^[k] V.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change M.policyBellmanVOp 1 π ((M.policyOpZero hSSP π hπ)^[k] V).1 = _
    rw [ih]

lemma iterate_policyOpZero_contracting {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ContractingWith (1 / 2 : ℝ≥0) ((M.policyOpZero hSSP π hπ.1)^[T₀]) := by
  classical
  obtain ⟨T₀, hT₀, hgoal_ge⟩ := M.exists_pow_goal_ge_half hSSP hπ
  refine ⟨T₀, hT₀, ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩⟩
  rw [Subtype.dist_eq, policyOpZero_iterate_apply, policyOpZero_iterate_apply,
    dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  intro s
  rw [M.iterate_policyBellmanVOp_eq, M.iterate_policyBellmanVOp_eq]
  simp only [one_pow, one_mul, Real.dist_eq]
  have htot : ∑ s' : S, ((M.stateKernel π ^ T₀) s {s'}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
    simp [measure_univ]
  have hbound : ∑ s' ∈ Finset.univ.erase sg, ((M.stateKernel π ^ T₀) s {s'}).toReal ≤ 1 / 2 := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset S)
      (fun s' ↦ ((M.stateKernel π ^ T₀) s {s'}).toReal) (Finset.mem_univ sg)
    rw [htot] at hs
    linarith [hgoal_ge s]
  have hdiff : (M.finiteHorizonReturn 1 π T₀ s +
        ∑ s' : S, ((M.stateKernel π ^ T₀) s {s'}).toReal * V.1 s') -
      (M.finiteHorizonReturn 1 π T₀ s +
        ∑ s' : S, ((M.stateKernel π ^ T₀) s {s'}).toReal * W.1 s') =
      ∑ s' ∈ Finset.univ.erase sg,
        ((M.stateKernel π ^ T₀) s {s'}).toReal * (V.1 s' - W.1 s') := by
    have hsplitV : ∑ s' : S, ((M.stateKernel π ^ T₀) s {s'}).toReal * V.1 s' =
        ∑ s' ∈ Finset.univ.erase sg,
          ((M.stateKernel π ^ T₀) s {s'}).toReal * V.1 s' := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ sg), V.2, mul_zero, add_zero]
    have hsplitW : ∑ s' : S, ((M.stateKernel π ^ T₀) s {s'}).toReal * W.1 s' =
        ∑ s' ∈ Finset.univ.erase sg,
          ((M.stateKernel π ^ T₀) s {s'}).toReal * W.1 s' := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ sg), W.2, mul_zero, add_zero]
    rw [add_sub_add_left_eq_sub, hsplitV, hsplitW, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hdiff]
  calc |∑ s' ∈ Finset.univ.erase sg,
        ((M.stateKernel π ^ T₀) s {s'}).toReal * (V.1 s' - W.1 s')|
      ≤ ∑ s' ∈ Finset.univ.erase sg,
          |((M.stateKernel π ^ T₀) s {s'}).toReal * (V.1 s' - W.1 s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' ∈ Finset.univ.erase sg,
          ((M.stateKernel π ^ T₀) s {s'}).toReal * dist V W := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Real.dist_eq, Subtype.dist_eq]
        exact dist_le_pi_dist V.1 W.1 s'
    _ = (∑ s' ∈ Finset.univ.erase sg,
          ((M.stateKernel π ^ T₀) s {s'}).toReal) * dist V W := (Finset.sum_mul _ _ _).symm
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist V W := mul_le_mul_of_nonneg_right hbound dist_nonneg

/-- Fixed-point element in `VZero S sg` for a proper stationary policy `π`. -/
def properValueZero {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) : VZero S sg :=
  let h := M.iterate_policyOpZero_contracting hSSP hπ
  h.choose_spec.2.fixedPoint ((M.policyOpZero hSSP π hπ.1)^[h.choose])

/-- Unique value vector `V^π : S → ℝ` of a proper stationary policy `π`. -/
def properValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) : S → ℝ :=
  (M.properValueZero hSSP hπ).1

lemma properValue_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) :
    M.properValue hSSP hπ sg = 0 :=
  (M.properValueZero hSSP hπ).2

lemma policyBellmanVOp_properValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) :
    M.policyBellmanVOp 1 π (M.properValue hSSP hπ) = M.properValue hSSP hπ := by
  let h := M.iterate_policyOpZero_contracting hSSP hπ
  let F := M.policyOpZero hSSP π hπ.1
  let v₀ : VZero S sg := M.properValueZero hSSP hπ
  have hv₀ : F^[h.choose] v₀ = v₀ := h.choose_spec.2.fixedPoint_isFixedPt
  have hcomm : F^[h.choose] (F v₀) = F v₀ := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hv₀]
  exact congrArg Subtype.val (h.choose_spec.2.fixedPoint_unique hcomm)

lemma properValue_unique {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) {W : S → ℝ}
    (hWg : W sg = 0) (hW : M.policyBellmanVOp 1 π W = W) :
    W = M.properValue hSSP hπ := by
  let h := M.iterate_policyOpZero_contracting hSSP hπ
  let F := M.policyOpZero hSSP π hπ.1
  have hFiter : F^[h.choose] ⟨W, hWg⟩ = ⟨W, hWg⟩ :=
    Function.IsFixedPt.iterate (Subtype.ext hW) h.choose
  exact congrArg Subtype.val (h.choose_spec.2.fixedPoint_unique hFiter)

lemma properValue_le_of_op_le {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) {W : S → ℝ}
    (hWg : W sg = 0) (hW : M.policyBellmanVOp 1 π W ≤ W) :
    M.properValue hSSP hπ ≤ W := by
  let h := M.iterate_policyOpZero_contracting hSSP hπ
  let T₀ := h.choose
  have hmono : Monotone (M.policyBellmanVOp 1 π) := M.policyBellmanVOp_mono zero_le_one π
  have hiter : ∀ n : ℕ, (M.policyBellmanVOp 1 π)^[n] W ≤ W := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' _ n W ▸ (hmono ih).trans hW
  have hconv := h.choose_spec.2.tendsto_iterate_fixedPoint ⟨W, hWg⟩
  intro s
  have hcomp : Tendsto (fun k : ℕ ↦ (((M.policyOpZero hSSP π hπ.1)^[T₀])^[k] ⟨W, hWg⟩).1 s)
      atTop (𝓝 (M.properValue hSSP hπ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp <|
      (continuous_subtype_val.continuousAt.tendsto.comp hconv)
  refine le_of_tendsto' hcomp fun k ↦ ?_
  have heq : (((M.policyOpZero hSSP π hπ.1)^[T₀])^[k] ⟨W, hWg⟩).1 =
      (M.policyBellmanVOp 1 π)^[T₀ * k] W := by
    rw [← Function.iterate_mul, policyOpZero_iterate_apply]
  rw [heq]
  exact hiter (T₀ * k) s

lemma le_properValue_of_le_op {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) {W : S → ℝ}
    (hWg : W sg = 0) (hW : W ≤ M.policyBellmanVOp 1 π W) :
    W ≤ M.properValue hSSP hπ := by
  let h := M.iterate_policyOpZero_contracting hSSP hπ
  let T₀ := h.choose
  have hmono : Monotone (M.policyBellmanVOp 1 π) := M.policyBellmanVOp_mono zero_le_one π
  have hiter : ∀ n : ℕ, W ≤ (M.policyBellmanVOp 1 π)^[n] W := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' _ n W ▸ hW.trans (hmono ih)
  have hconv := h.choose_spec.2.tendsto_iterate_fixedPoint ⟨W, hWg⟩
  intro s
  have hcomp : Tendsto (fun k : ℕ ↦ (((M.policyOpZero hSSP π hπ.1)^[T₀])^[k] ⟨W, hWg⟩).1 s)
      atTop (𝓝 (M.properValue hSSP hπ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp <|
      (continuous_subtype_val.continuousAt.tendsto.comp hconv)
  refine ge_of_tendsto' hcomp fun k ↦ ?_
  have heq : (((M.policyOpZero hSSP π hπ.1)^[T₀])^[k] ⟨W, hWg⟩).1 =
      (M.policyBellmanVOp 1 π)^[T₀ * k] W := by
    rw [← Function.iterate_mul, policyOpZero_iterate_apply]
  rw [heq]
  exact hiter (T₀ * k) s

private lemma tendsto_sum_finset {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ t, f i n) atTop (𝓝 (∑ i ∈ t, l i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expected finite-horizon cumulative return under proper stationary policy `π` converges to
`properValue`. -/
theorem tendsto_finiteHorizonReturn_properValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {π : S → PMF A} (hπ : M.IsProperPolicy sg π) (s : S) :
    Tendsto (fun T ↦ M.finiteHorizonReturn 1 π T s) atTop (𝓝 (M.properValue hSSP hπ s)) := by
  classical
  have hV : ∀ T : ℕ, M.finiteHorizonReturn 1 π T s =
      M.properValue hSSP hπ s -
        ∑ s' : S, ((M.stateKernel π ^ T) s {s'}).toReal * M.properValue hSSP hπ s' := by
    intro T
    have hfix : (M.policyBellmanVOp 1 π)^[T] (M.properValue hSSP hπ) =
        M.properValue hSSP hπ :=
      Function.IsFixedPt.iterate (M.policyBellmanVOp_properValue hSSP hπ) T
    have heq := congrFun hfix s
    rw [M.iterate_policyBellmanVOp_eq] at heq
    simp only [one_pow, one_mul] at heq
    linarith
  have htail : Tendsto (fun T ↦ ∑ s' : S, ((M.stateKernel π ^ T) s {s'}).toReal *
      M.properValue hSSP hπ s') atTop (𝓝 0) := by
    have heach : ∀ s' : S, Tendsto (fun T ↦
        ((M.stateKernel π ^ T) s {s'}).toReal * M.properValue hSSP hπ s') atTop (𝓝 0) := by
      intro s'
      by_cases hs' : s' = sg
      · subst hs'; simp [M.properValue_goal hSSP hπ]
      · have hzero : Tendsto (fun T ↦ ((M.stateKernel π ^ T) s {s'}).toReal) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hπ.2 s))
            (fun _ ↦ ENNReal.toReal_nonneg) (fun T ↦ ?_)
          have htot : ∑ x : S, ((M.stateKernel π ^ T) s {x}).toReal = 1 := by
            rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
            simp [measure_univ]
          have hsub : ({s', sg} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun x ↦ ((M.stateKernel π ^ T) s {x}).toReal)
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)
          rw [Finset.sum_pair hs', htot] at hle
          linarith
        simpa using hzero.mul_const (M.properValue hSSP hπ s')
    simpa using tendsto_sum_finset Finset.univ fun s' _ ↦ heach s'
  have hlim : Tendsto (fun T ↦ M.properValue hSSP hπ s -
      ∑ s' : S, ((M.stateKernel π ^ T) s {s'}).toReal * M.properValue hSSP hπ s')
      atTop (𝓝 (M.properValue hSSP hπ s - 0)) := tendsto_const_nhds.sub htail
  simpa [hV] using hlim

/-- Unique value vector `V^μ : S → ℝ` of a proper deterministic stationary policy `μ`. -/
def properDetValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) : S → ℝ :=
  M.properValue hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ)

lemma properDetValue_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) : M.properDetValue hSSP hμ sg = 0 :=
  M.properValue_goal hSSP _

lemma detPolicyBellmanVOp_properDetValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) :
    M.detPolicyBellmanVOp 1 μ (M.properDetValue hSSP hμ) = M.properDetValue hSSP hμ := by
  simpa [properDetValue] using
    M.policyBellmanVOp_properValue hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ)

lemma properDetValue_unique {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) {W : S → ℝ}
    (hWg : W sg = 0) (hW : M.detPolicyBellmanVOp 1 μ W = W) :
    W = M.properDetValue hSSP hμ :=
  M.properValue_unique hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ) hWg
    (by simpa using hW)

lemma properDetValue_le_of_op_le {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) {W : S → ℝ}
    (hWg : W sg = 0) (hW : M.detPolicyBellmanVOp 1 μ W ≤ W) :
    M.properDetValue hSSP hμ ≤ W :=
  M.properValue_le_of_op_le hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ) hWg
    (by simpa using hW)

lemma le_properDetValue_of_le_op {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) {W : S → ℝ}
    (hWg : W sg = 0) (hW : W ≤ M.detPolicyBellmanVOp 1 μ W) :
    W ≤ M.properDetValue hSSP hμ :=
  M.le_properValue_of_le_op hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ) hWg
    (by simpa using hW)

/-- Expected finite-horizon cumulative return under proper deterministic policy `μ` converges to
`properDetValue`. -/
theorem tendsto_finiteHorizonDetReturn_properDetValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ : S → A} (hμ : M.IsProperDetPolicy sg μ) (s : S) :
    Tendsto (fun T ↦ M.finiteHorizonDetReturn μ T s) atTop (𝓝 (M.properDetValue hSSP hμ s)) :=
  M.tendsto_finiteHorizonReturn_properValue hSSP ((M.isProperPolicy_detPolicy_iff sg μ).2 hμ) s

end ProperContraction

section BellmanUniqueness

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)
  [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma exists_greedy_detPolicy (V : S → ℝ) :
    ∃ μ : S → A, M.IsAdmissibleDetPolicy μ ∧
      (∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (M.bellmanQVal 1 V s)) ∧
      M.detPolicyBellmanVOp 1 μ V = M.bellmanVOp 1 V := by
  have hne : ∀ s : S, ∃ a : A, a ∈ M.admissible s ∧
      M.bellmanQVal 1 V s a = M.bellmanVOp 1 V s := fun s ↦
    exists_mem_eq_finsetMax (M.admissible s) (M.nonempty_admissible s) (M.bellmanQVal 1 V s)
  choose μ hμ_adm hμ_eq using hne
  refine ⟨μ, hμ_adm, fun s ↦ (mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).2
    ⟨hμ_adm s, hμ_eq s⟩, funext hμ_eq⟩

private lemma isProperDetPolicy_of_le_detPolicyBellmanVOp {sg : S} (hAss2 : M.HasAssumption2 sg)
    {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ) {V : S → ℝ}
    (hV : V ≤ M.detPolicyBellmanVOp 1 μ V) : M.IsProperDetPolicy sg μ := by
  classical
  have hmono : Monotone (M.detPolicyBellmanVOp 1 μ) := M.detPolicyBellmanVOp_mono zero_le_one μ
  have hiter : ∀ T : ℕ, V ≤ (M.detPolicyBellmanVOp 1 μ)^[T] V := fun T ↦ by
    induction T with
    | zero => exact le_rfl
    | succ T ih => exact Function.iterate_succ_apply' _ T V ▸ hV.trans (hmono ih)
  let C : ℝ := Finset.univ.sup' ⟨sg, Finset.mem_univ sg⟩ (fun s ↦ |V s|)
  have hbound : ∀ T : ℕ, ∀ s : S, V s - C ≤ M.finiteHorizonDetReturn μ T s := by
    intro T s
    have hle := hiter T s
    have hpol : (M.detPolicyBellmanVOp 1 μ)^[T] V s =
        (M.policyBellmanVOp 1 (detPolicy μ))^[T] V s := by
      rw [show M.detPolicyBellmanVOp 1 μ = M.policyBellmanVOp 1 (detPolicy μ) from
        funext fun W ↦ (M.policyBellmanVOp_detPolicy 1 μ W).symm]
    rw [hpol, M.iterate_policyBellmanVOp_eq] at hle
    simp only [one_pow, one_mul] at hle
    have htail : ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal * V s' ≤ C := by
      calc ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal * V s'
          ≤ ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal * C := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              ((le_abs_self (V s')).trans (Finset.le_sup' (fun s'' ↦ |V s''|) (Finset.mem_univ s')))
              ENNReal.toReal_nonneg
        _ = C := by
            have htot : ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal = 1 := by
              rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]
              simp [measure_univ]
            rw [← Finset.sum_mul, htot, one_mul]
    linarith [hle, show M.finiteHorizonDetReturn μ T s =
      M.finiteHorizonReturn 1 (detPolicy μ) T s from rfl]
  by_contra hnprop
  obtain ⟨s, hs⟩ := hAss2.2 μ ⟨hμ, hnprop⟩
  have hbot := (hs.eventually (gt_mem_nhds (by exact_mod_cast EReal.bot_lt_coe (V s - C)))).exists
  obtain ⟨T, hT⟩ := hbot
  have hle' : ((V s - C : ℝ) : EReal) ≤ (M.finiteHorizonDetReturn μ T s : EReal) :=
    EReal.coe_le_coe_iff.2 (hbound T s)
  exact hT.not_ge hle'

lemma exists_optimal_proper_detPolicy_fixedPoint {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    ∃ (μ : S → A) (hμ : M.IsProperDetPolicy sg μ),
      M.bellmanVOp 1 (M.properDetValue hSSP hμ) = M.properDetValue hSSP hμ := by
  let P := {μ : S → A // M.IsProperDetPolicy sg μ}
  have : Nonempty P := ⟨⟨hAss2.1.choose, hAss2.1.choose_spec⟩⟩
  obtain ⟨p, hpmax⟩ := Finite.exists_max (fun q : P ↦ ∑ s : S, M.properDetValue hSSP q.2 s)
  let V : S → ℝ := M.properDetValue hSSP p.2
  obtain ⟨μ', hμ'_adm, _, hμ'_eq⟩ := M.exists_greedy_detPolicy V
  have hle_op : V ≤ M.detPolicyBellmanVOp 1 μ' V := by
    rw [hμ'_eq]
    calc V = M.detPolicyBellmanVOp 1 p.1 V := (M.detPolicyBellmanVOp_properDetValue hSSP p.2).symm
      _ ≤ M.bellmanVOp 1 V := M.detPolicyBellmanVOp_le_bellmanVOp 1 p.2.1 V
  have hμ' : M.IsProperDetPolicy sg μ' :=
    M.isProperDetPolicy_of_le_detPolicyBellmanVOp hAss2 hμ'_adm hle_op
  have hV_le : V ≤ M.properDetValue hSSP hμ' :=
    M.le_properDetValue_of_le_op hSSP hμ' (M.properDetValue_goal hSSP p.2) hle_op
  have hsum_le : ∑ s : S, M.properDetValue hSSP hμ' s ≤ ∑ s : S, V s :=
    hpmax ⟨μ', hμ'⟩
  have hV_eq : V = M.properDetValue hSSP hμ' := by
    funext s
    by_contra hne
    have hlt : V s < M.properDetValue hSSP hμ' s := lt_of_le_of_ne (hV_le s) hne
    have hsum_lt : ∑ s' : S, V s' < ∑ s' : S, M.properDetValue hSSP hμ' s' :=
      Finset.sum_lt_sum (fun s' _ ↦ hV_le s') ⟨s, Finset.mem_univ s, hlt⟩
    exact hsum_lt.not_ge hsum_le
  refine ⟨p.1, p.2, ?_⟩
  calc M.bellmanVOp 1 V = M.detPolicyBellmanVOp 1 μ' V := hμ'_eq.symm
    _ = M.detPolicyBellmanVOp 1 μ' (M.properDetValue hSSP hμ') := by rw [← hV_eq]
    _ = M.properDetValue hSSP hμ' := M.detPolicyBellmanVOp_properDetValue hSSP hμ'
    _ = V := hV_eq.symm

/-- Canonical optimal SSP value vector `V^*` under Assumptions 1 and 2 (`\label{thmvunique}`). -/
def optSSPValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) : S → ℝ :=
  M.properDetValue hSSP (M.exists_optimal_proper_detPolicy_fixedPoint hSSP hAss2).choose_spec.choose

lemma optSSPValue_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) : M.optSSPValue hSSP hAss2 sg = 0 :=
  M.properDetValue_goal hSSP _

lemma bellmanVOp_optSSPValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    M.bellmanVOp 1 (M.optSSPValue hSSP hAss2) = M.optSSPValue hSSP hAss2 :=
  (M.exists_optimal_proper_detPolicy_fixedPoint hSSP hAss2).choose_spec.choose_spec

/-- **Theorem 1 (`\label{thmvunique}`, part 1)**: Under Assumptions 1 and 2, `V^* = optSSPValue` is
the unique fixed point of `bellmanVOp 1` in `{V : S → ℝ | V sg = 0}`. -/
theorem bellmanVOp_unique_fixedPoint {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    ∃! V : VZero S sg, M.bellmanVOp 1 V.1 = V.1 := by
  refine ⟨⟨M.optSSPValue hSSP hAss2, M.optSSPValue_goal hSSP hAss2⟩,
    M.bellmanVOp_optSSPValue hSSP hAss2, fun W hW ↦ Subtype.ext ?_⟩
  let Vstar := M.optSSPValue hSSP hAss2
  let hμstar : M.IsProperDetPolicy sg
      (M.exists_optimal_proper_detPolicy_fixedPoint hSSP hAss2).choose :=
    (M.exists_optimal_proper_detPolicy_fixedPoint hSSP hAss2).choose_spec.choose
  have hV_le_W : Vstar ≤ W.1 := by
    refine M.properDetValue_le_of_op_le hSSP hμstar W.2 ?_
    calc M.detPolicyBellmanVOp 1 _ W.1 ≤ M.bellmanVOp 1 W.1 :=
          M.detPolicyBellmanVOp_le_bellmanVOp 1 hμstar.1 W.1
      _ = W.1 := hW
  obtain ⟨μW, hμW_adm, _, hμW_eq⟩ := M.exists_greedy_detPolicy W.1
  have hW_fix : W.1 ≤ M.detPolicyBellmanVOp 1 μW W.1 := by
    rw [hμW_eq, hW]
  have hμW : M.IsProperDetPolicy sg μW :=
    M.isProperDetPolicy_of_le_detPolicyBellmanVOp hAss2 hμW_adm hW_fix
  have hW_eq_prop : W.1 = M.properDetValue hSSP hμW :=
    M.properDetValue_unique hSSP hμW W.2 (hμW_eq.trans hW)
  have hW_le_V : W.1 ≤ Vstar := by
    rw [hW_eq_prop]
    refine M.properDetValue_le_of_op_le hSSP hμW (M.optSSPValue_goal hSSP hAss2) ?_
    calc M.detPolicyBellmanVOp 1 μW Vstar ≤ M.bellmanVOp 1 Vstar :=
          M.detPolicyBellmanVOp_le_bellmanVOp 1 hμW_adm Vstar
      _ = Vstar := M.bellmanVOp_optSSPValue hSSP hAss2
  exact le_antisymm hW_le_V hV_le_W

/-- Every proper stationary policy `π` has value vector `properValue ≤ optSSPValue`. -/
theorem properValue_le_optSSPValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) {π : S → PMF A} (hπ : M.IsProperPolicy sg π) :
    M.properValue hSSP hπ ≤ M.optSSPValue hSSP hAss2 := by
  refine M.properValue_le_of_op_le hSSP hπ (M.optSSPValue_goal hSSP hAss2) ?_
  calc M.policyBellmanVOp 1 π (M.optSSPValue hSSP hAss2)
      ≤ M.bellmanVOp 1 (M.optSSPValue hSSP hAss2) :=
        M.policyBellmanVOp_le_bellmanVOp 1 hπ.1 _
    _ = M.optSSPValue hSSP hAss2 := M.bellmanVOp_optSSPValue hSSP hAss2

/-- **Theorem 1 (`\label{thmvunique}`, part 2)**: Under Assumptions 1 and 2, any greedy
deterministic policy for `V^*` is proper and optimal (`V^{π^*} = V^*`). -/
theorem exists_optimal_proper_detPolicy {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    ∃ μ : S → A,
      (∀ s : S, μ s ∈ finsetArgmax (M.admissible s)
        (M.bellmanQVal 1 (M.optSSPValue hSSP hAss2) s)) ∧
      ∃ hμ : M.IsProperDetPolicy sg μ,
        M.properDetValue hSSP hμ = M.optSSPValue hSSP hAss2 := by
  obtain ⟨μ, hμ_adm, hμ_arg, hμ_eq⟩ := M.exists_greedy_detPolicy (M.optSSPValue hSSP hAss2)
  have hfix : M.detPolicyBellmanVOp 1 μ (M.optSSPValue hSSP hAss2) = M.optSSPValue hSSP hAss2 :=
    hμ_eq.trans (M.bellmanVOp_optSSPValue hSSP hAss2)
  have hμ : M.IsProperDetPolicy sg μ :=
    M.isProperDetPolicy_of_le_detPolicyBellmanVOp hAss2 hμ_adm hfix.ge
  refine ⟨μ, hμ_arg, hμ, ?_⟩
  exact (M.properDetValue_unique hSSP hμ (M.optSSPValue_goal hSSP hAss2) hfix).symm

end BellmanUniqueness

end FiniteMDP

end Papers.arxiv_2606_04845

end
end
