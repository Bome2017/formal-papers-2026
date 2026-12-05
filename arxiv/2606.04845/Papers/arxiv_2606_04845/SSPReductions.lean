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

public import Papers.arxiv_2606_04845.SSP
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Action-Value Bellman Uniqueness, Augmented SSP, and Discounted-to-SSP Reduction

Corollary 1 (`\label{cor:qvuniqueness}`, `sections/prelim.tex:62-64`), state-action augmented SSP
(Bertsekas 2019, p. 186; `sections/prelim.tex:65-68`), and discounted MDP to SSP reduction
(Bertsekas 2019, Sec. 4.3; `sections/theoretical_results.tex:233`) for `arXiv:2606.04845v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845
namespace FiniteMDP

section AuxiliaryHelpers
private lemma finsetMax_eq_of_eq {α : Type*} {s t : Finset α} (hst : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) (f : α → ℝ) : finsetMax s hs f = finsetMax t ht f := by subst hst; rfl
private lemma pmf_map_apply_of_inj {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (p : PMF α) (a : α) : (p.map f) (f a) = p a := by
  classical rw [PMF.map_apply, tsum_eq_single a (fun _ hu ↦ by simp [hf.eq_iff, Ne.symm hu])]; simp
private lemma sum_sum_inr_zero {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    {f : α ⊕ β → M} (h0 : ∀ b, f (Sum.inr b) = 0) : (∑ x, f x) = ∑ a, f (Sum.inl a) := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun b _ ↦ h0 b), add_zero]
private lemma tendsto_sum_finset {ι : Type*} (t : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ t, f i n) atTop (𝓝 (∑ i ∈ t, l i)) := by
  classical induction t using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma tendsto_div_two_atTop : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b * 2, fun _ hn ↦ (Nat.le_div_iff_mul_le (by norm_num)).2 hn⟩
private lemma toReal_measure_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : (μ s).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
private lemma toReal_kernel_pow_add_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (m n : ℕ) (x z : α) :
    ((κ ^ (m + n)) x {z}).toReal = ∑ y : α, ((κ ^ m) x {y}).toReal * ((κ ^ n) y {z}).toReal := by
  rw [Kernel.pow_add_apply_singleton, tsum_fintype, ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
private lemma finiteHorizonDetReturn_eq {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] (M : FiniteMDP S A) (μ : S → A) (n : ℕ)
    (s : S) : M.finiteHorizonDetReturn μ n s = ∑ t ∈ Finset.range n, ∑ s' : S,
      ((M.stateKernel (detPolicy μ) ^ t) s {s'}).toReal * M.meanReward s' (μ s') := by
  classical
  change M.finiteHorizonReturn 1 (detPolicy μ) n s = _
  simp [finiteHorizonReturn_def, detPolicy_apply, PMF.pure_apply, apply_ite ENNReal.toReal]
end AuxiliaryHelpers

section ActionValueUniqueness
variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Subspace of action-value functions vanishing at `(sg, ag)`. -/
abbrev QZero (S : Type*) (A : Type*) (sg : S) (ag : A) : Type _ := {Q : S → A → ℝ // Q sg ag = 0}

private lemma bellmanVOp_fixedPoint_to_bellmanQOp {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {V : S → ℝ} (hVg : V sg = 0) (hV : M.bellmanVOp 1 V = V) :
    M.bellmanQVal 1 V sg ag = 0 ∧ M.bellmanQOp 1 (M.bellmanQVal 1 V) = M.bellmanQVal 1 V :=
  ⟨hSSP.bellmanQVal_goal hVg, by
    ext s a; simp only [M.bellmanQOp_def, M.bellmanQVal_def, ← M.bellmanVOp_apply, hV]⟩

private lemma bellmanQOp_fixedPoint_to_bellmanVOp {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {Q : S → A → ℝ} (hQg : Q sg ag = 0) (hQ : M.bellmanQOp 1 Q = Q) :
    let V : S → ℝ := fun s ↦ finsetMax (M.admissible s) (M.nonempty_admissible s) (Q s)
    V sg = 0 ∧ M.bellmanVOp 1 V = V ∧ Q = M.bellmanQVal 1 V := by
  intro V; have hVg : V sg = 0 := by classical simp [V, hSSP.admissible_goal, finsetMax_def, hQg]
  have hQV : Q = M.bellmanQVal 1 V := by
    ext s a; simpa [M.bellmanQOp_def, M.bellmanQVal_def, V] using (congrFun (congrFun hQ s) a).symm
  exact ⟨hVg, by ext s; simp [← hQV, V], hQV⟩

/-- **Corollary 1 (`\label{cor:qvuniqueness}`, equivalence)**: under Assumption 1, `bellmanVOp 1`
has a unique fixed point in `{V | V sg = 0}` iff `bellmanQOp 1` has a unique fixed point in
`{Q | Q sg ag = 0}`. -/
theorem bellmanVOp_unique_iff_bellmanQOp_unique {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) :
    (∃! V : VZero S sg, M.bellmanVOp 1 V.1 = V.1) ↔
      ∃! Q : QZero S A sg ag, M.bellmanQOp 1 Q.1 = Q.1 := by
  constructor
  · rintro ⟨V, hVfix, hVuniq⟩
    obtain ⟨hQg, hQfix⟩ := M.bellmanVOp_fixedPoint_to_bellmanQOp hSSP V.2 hVfix
    refine ⟨⟨_, hQg⟩, hQfix, fun Q' hQ' ↦ Subtype.ext ?_⟩
    obtain ⟨hV'g, hV'fix, hQ'eq⟩ := M.bellmanQOp_fixedPoint_to_bellmanVOp hSSP Q'.2 hQ'
    exact hQ'eq.trans (congrArg (M.bellmanQVal 1) (Subtype.ext_iff.1 (hVuniq ⟨_, hV'g⟩ hV'fix)))
  · rintro ⟨Q, hQfix, hQuniq⟩
    obtain ⟨hVg, hVfix, _⟩ := M.bellmanQOp_fixedPoint_to_bellmanVOp hSSP Q.2 hQfix
    refine ⟨⟨_, hVg⟩, hVfix, fun V' hV' ↦ Subtype.ext ?_⟩
    obtain ⟨hQ'g, hQ'fix⟩ := M.bellmanVOp_fixedPoint_to_bellmanQOp hSSP V'.2 hV'
    ext s; rw [← congrFun hV' s, M.bellmanVOp_apply]
    exact congrArg (fun f ↦ finsetMax (M.admissible s) (M.nonempty_admissible s) (f s))
      (Subtype.ext_iff.1 (hQuniq ⟨_, hQ'g⟩ hQ'fix))

section OptQ
variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Canonical optimal SSP action-value function
`Q^*(s, a) := r̄(s, a) + ∑_{s'} p^S(s' | s, a) V^*(s')`. -/
def optSSPQValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg)
    (s : S) (a : A) : ℝ := M.bellmanQVal 1 (M.optSSPValue hSSP hAss2) s a

lemma optSSPQValue_def {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg)
    (s : S) (a : A) :
    M.optSSPQValue hSSP hAss2 s a = M.bellmanQVal 1 (M.optSSPValue hSSP hAss2) s a := rfl
@[simp] lemma optSSPQValue_goal {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) : M.optSSPQValue hSSP hAss2 sg ag = 0 :=
  hSSP.bellmanQVal_goal (M.optSSPValue_goal hSSP hAss2)
@[simp] lemma finsetMax_optSSPQValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) (s : S) : finsetMax (M.admissible s) (M.nonempty_admissible s)
      (M.optSSPQValue hSSP hAss2 s) = M.optSSPValue hSSP hAss2 s := by
  have h := congrFun (M.bellmanVOp_optSSPValue hSSP hAss2) s; rwa [M.bellmanVOp_apply] at h
@[simp] lemma bellmanQOp_optSSPQValue {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    M.bellmanQOp 1 (M.optSSPQValue hSSP hAss2) = M.optSSPQValue hSSP hAss2 :=
  (M.bellmanVOp_fixedPoint_to_bellmanQOp hSSP (M.optSSPValue_goal hSSP hAss2)
    (M.bellmanVOp_optSSPValue hSSP hAss2)).2

/-- **Corollary 1 (`\label{cor:qvuniqueness}`, uniqueness)**: `optSSPQValue` is the unique fixed
point of `bellmanQOp 1` in `{Q : S → A → ℝ | Q sg ag = 0}`. -/
theorem bellmanQOp_unique_fixedPoint {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) : ∃! Q : QZero S A sg ag, M.bellmanQOp 1 Q.1 = Q.1 :=
  (M.bellmanVOp_unique_iff_bellmanQOp_unique hSSP).1 (M.bellmanVOp_unique_fixedPoint hSSP hAss2)

/-- Any `Q : S → A → ℝ` vanishing at `(sg, ag)` and satisfying `bellmanQOp 1 Q = Q` equals
`optSSPQValue`. -/
theorem optSSPQValue_eq_of_bellmanQOp_fixedPoint {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) {Q : S → A → ℝ} (hQg : Q sg ag = 0)
    (hQ : M.bellmanQOp 1 Q = Q) : Q = M.optSSPQValue hSSP hAss2 :=
  let ⟨_, _, hu⟩ := M.bellmanQOp_unique_fixedPoint hSSP hAss2
  Subtype.ext_iff.1 ((hu ⟨Q, hQg⟩ hQ).trans (hu ⟨_, M.optSSPQValue_goal hSSP hAss2⟩
    (M.bellmanQOp_optSSPQValue hSSP hAss2)).symm)

private lemma isProperDetPolicy_of_le_detPolicyBellmanVOp {sg : S} (hAss2 : M.HasAssumption2 sg)
    {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ) {V : S → ℝ}
    (hV : V ≤ M.detPolicyBellmanVOp 1 μ V) : M.IsProperDetPolicy sg μ := by
  classical
  have hiter (T : ℕ) : V ≤ (M.detPolicyBellmanVOp 1 μ)^[T] V := by
    induction T with | zero => exact le_rfl | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact hV.trans (M.detPolicyBellmanVOp_mono zero_le_one μ ih)
  let C : ℝ := Finset.univ.sup' ⟨sg, Finset.mem_univ sg⟩ (fun s ↦ |V s|)
  have hleC (s' : S) : V s' ≤ C :=
    (le_abs_self _).trans (Finset.le_sup' (fun s'' ↦ |V s''|) (Finset.mem_univ s'))
  have hbound (T : ℕ) (s : S) : V s - C ≤ M.finiteHorizonDetReturn μ T s := by
    have hle := hiter T s
    rw [show M.detPolicyBellmanVOp 1 μ = M.policyBellmanVOp 1 (detPolicy μ) from
      funext fun W ↦ (M.policyBellmanVOp_detPolicy 1 μ W).symm,
      M.iterate_policyBellmanVOp_eq] at hle; simp only [one_pow, one_mul] at hle
    have htot : ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton]; simp
    have htail : ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ T) s {s'}).toReal * V s' ≤ C :=
      (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hleC s')
        ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, htot, one_mul])
    linarith [hle, show M.finiteHorizonDetReturn μ T s =
      M.finiteHorizonReturn 1 (detPolicy μ) T s from rfl]
  by_contra hnprop; obtain ⟨s, hs⟩ := hAss2.2 μ ⟨hμ, hnprop⟩
  obtain ⟨T, hT⟩ :=
    (hs.eventually (gt_mem_nhds (by exact_mod_cast EReal.bot_lt_coe (V s - C)))).exists
  exact hT.not_ge (EReal.coe_le_coe_iff.2 (hbound T s))

/-- **Corollary 1 (`\label{cor:qvuniqueness}`, greedy policy optimality)**: every deterministic
policy greedy with respect to `optSSPQValue` is proper and attains `optSSPValue`. -/
theorem properDetValue_eq_optSSPValue_of_greedy_optSSPQValue
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) {μ : S → A}
    (hμ_arg : ∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (M.optSSPQValue hSSP hAss2 s)) :
    ∃ hμ : M.IsProperDetPolicy sg μ, M.properDetValue hSSP hμ = M.optSSPValue hSSP hAss2 := by
  have hfix : M.detPolicyBellmanVOp 1 μ (M.optSSPValue hSSP hAss2) = M.optSSPValue hSSP hAss2 := by
    ext s; simpa [M.detPolicyBellmanVOp_apply, optSSPQValue_def] using
      ((mem_finsetArgmax_iff_eq_finsetMax (M.nonempty_admissible s)).1 (hμ_arg s)).2
  exact ⟨M.isProperDetPolicy_of_le_detPolicyBellmanVOp hAss2 (fun s ↦ (hμ_arg s).1) hfix.ge,
    (M.properDetValue_unique hSSP _ (M.optSSPValue_goal hSSP hAss2) hfix).symm⟩

/-- **Corollary 1 (`\label{cor:qvuniqueness}`, existence)**: there exists a deterministic
stationary policy greedy for `optSSPQValue`, which is proper and optimal. -/
theorem exists_optimal_proper_detPolicy_of_optSSPQValue
    {sg : S} {ag : A} (hSSP : M.IsSSP sg ag) (hAss2 : M.HasAssumption2 sg) :
    ∃ μ : S → A, (∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (M.optSSPQValue hSSP hAss2 s)) ∧
      ∃ hμ : M.IsProperDetPolicy sg μ, M.properDetValue hSSP hμ = M.optSSPValue hSSP hAss2 := by
  choose μ hμ_arg using fun s ↦
    finsetArgmax_nonempty (M.nonempty_admissible s) (M.optSSPQValue hSSP hAss2 s)
  exact ⟨μ, hμ_arg, M.properDetValue_eq_optSSPValue_of_greedy_optSSPQValue hSSP hAss2 hμ_arg⟩

end OptQ
end ActionValueUniqueness

section AugmentedSSP
variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Augmented SSP (Bertsekas 2019, p. 186; `prelim.tex:65-68`) on `S ⊕ M.AdmissiblePair` and
`Option A`: `Sum.inl sg` is absorbing under `some ag` with reward `0`; `Sum.inl s` (`s ≠ sg`)
moves deterministically under `some a` (`a ∈ M.admissible s`) to `Sum.inr ⟨(s, a), ha⟩` with
reward `0`; `Sum.inr p` takes `none` and transitions via `(M.trans p.1.1 p.1.2).map Sum.inl` with
reward `M.reward p.1.1 p.1.2`. -/
def augmentedSSP (sg : S) (ag : A) [DecidableEq S] [DecidableEq A] :
    FiniteMDP (S ⊕ M.AdmissiblePair) (Option A) where
  admissible
    | Sum.inl s => if s = sg then {some ag} else (M.admissible s).image some
    | Sum.inr _ => {none}
  nonempty_admissible
    | Sum.inl s => by by_cases hs : s = sg <;> simp [hs, (M.nonempty_admissible s).image some]
    | Sum.inr _ => by simp
  trans
    | Sum.inl s, some a => if h : s ≠ sg ∧ a ∈ M.admissible s then
        PMF.pure (Sum.inr ⟨(s, a), h.2⟩) else PMF.pure (Sum.inl s)
    | Sum.inl s, none => PMF.pure (Sum.inl s)
    | Sum.inr p, _ => (M.trans p.1.1 p.1.2).map Sum.inl
  reward | Sum.inl _, _ => Measure.dirac 0 | Sum.inr p, _ => M.reward p.1.1 p.1.2
  reward_isProb | Sum.inl _, _ => inferInstance | Sum.inr p, _ => M.reward_isProb p.1.1 p.1.2
  reward_integrable
    | Sum.inl _, _ => integrable_dirac (by simp) | Sum.inr p, _ => M.reward_integrable p.1.1 p.1.2
  init := M.init.map Sum.inl

section AugmentedLemmas
variable [DecidableEq S] [DecidableEq A] (sg : S) (ag : A)
@[simp] lemma augmentedSSP_admissible_inl_goal :
    (M.augmentedSSP sg ag).admissible (Sum.inl sg) = {some ag} := by simp [augmentedSSP]
@[simp] lemma augmentedSSP_admissible_inl_ne {s : S} (hs : s ≠ sg) :
    (M.augmentedSSP sg ag).admissible (Sum.inl s) = (M.admissible s).image some := by
  simp [augmentedSSP, hs]
@[simp] lemma augmentedSSP_admissible_inr (p : M.AdmissiblePair) :
    (M.augmentedSSP sg ag).admissible (Sum.inr p) = {none} := rfl
@[simp] lemma augmentedSSP_trans_inl_goal :
    (M.augmentedSSP sg ag).trans (Sum.inl sg) (some ag) = PMF.pure (Sum.inl sg) := by
  simp [augmentedSSP]
@[simp] lemma augmentedSSP_trans_inl_ne {s : S} {a : A} (hs : s ≠ sg) (ha : a ∈ M.admissible s) :
    (M.augmentedSSP sg ag).trans (Sum.inl s) (some a) = PMF.pure (Sum.inr ⟨(s, a), ha⟩) := by
  simp [augmentedSSP, hs, ha]
@[simp] lemma augmentedSSP_trans_inr (p : M.AdmissiblePair) (a' : Option A) :
    (M.augmentedSSP sg ag).trans (Sum.inr p) a' = (M.trans p.1.1 p.1.2).map Sum.inl := rfl
@[simp] lemma augmentedSSP_meanReward_inl (s : S) (a' : Option A) :
    (M.augmentedSSP sg ag).meanReward (Sum.inl s) a' = 0 := by
  rw [FiniteMDP.meanReward_def]; simp [augmentedSSP]
@[simp] lemma augmentedSSP_meanReward_inr (p : M.AdmissiblePair) (a' : Option A) :
    (M.augmentedSSP sg ag).meanReward (Sum.inr p) a' = M.meanReward p.1.1 p.1.2 := rfl

/-- The augmented MDP satisfies Assumption 1 (`IsSSP`) with goal `(Sum.inl sg, some ag)`. -/
theorem augmentedSSP_isSSP : (M.augmentedSSP sg ag).IsSSP (Sum.inl sg) (some ag) where
  admissible_goal := M.augmentedSSP_admissible_inl_goal sg ag
  trans_goal := M.augmentedSSP_trans_inl_goal sg ag; reward_goal := rfl
  unique_goal x hadm htrans _ := by
    cases x with
    | inr _ => have h : (none : Option A) ∈ ({some ag} : Finset _) :=
        hadm ▸ Finset.mem_singleton_self none; simp at h
    | inl s =>
      by_cases hs : s = sg
      · subst s; rfl
      · rw [M.augmentedSSP_admissible_inl_ne sg ag hs] at hadm
        rcases Finset.mem_image.1 (hadm ▸ Finset.mem_singleton_self (some ag)) with ⟨a, ha, he⟩
        injection he with he'; subst a
        rw [M.augmentedSSP_trans_inl_ne sg ag hs ha] at htrans
        simpa [PMF.pure_apply] using congrArg (fun p : PMF _ ↦ p (Sum.inl s)) htrans

private lemma augmentedSSP_policy_extract {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ' : S ⊕ M.AdmissiblePair → Option A}
    (hμ' : (M.augmentedSSP sg ag).IsAdmissibleDetPolicy μ') :
    let μ : S → A := fun s ↦ (μ' (Sum.inl s)).getD ag
    M.IsAdmissibleDetPolicy μ ∧ (∀ s : S, μ' (Sum.inl s) = some (μ s)) := by
  intro μ; suffices ∀ s : S, μ' (Sum.inl s) = some (μ s) ∧ μ s ∈ M.admissible s from
    ⟨fun s ↦ (this s).2, fun s ↦ (this s).1⟩
  intro s; have hmem := hμ' (Sum.inl s); by_cases hs : s = sg
  · subst s; rw [M.augmentedSSP_admissible_inl_goal, Finset.mem_singleton] at hmem
    simp [μ, hmem, hSSP.admissible_goal]
  · rw [M.augmentedSSP_admissible_inl_ne _ _ hs, Finset.mem_image] at hmem
    rcases hmem with ⟨a, ha, haeq⟩; simp [μ, ← haeq, ha]
end AugmentedLemmas

section AugmentedAssumption2
variable [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace (S ⊕ M.AdmissiblePair)] [MeasurableSingletonClass (S ⊕ M.AdmissiblePair)]

private lemma augmentedSSP_stateKernel_sq_inl {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ' : S ⊕ M.AdmissiblePair → Option A} {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (heq : ∀ s : S, μ' (Sum.inl s) = some (μ s)) (s : S) :
    (∀ s' : S, ((M.augmentedSSP sg ag).stateKernel (detPolicy μ') ^ 2) (Sum.inl s) {Sum.inl s'} =
      M.stateKernel (detPolicy μ) s {s'}) ∧ (∀ p : M.AdmissiblePair,
      ((M.augmentedSSP sg ag).stateKernel (detPolicy μ') ^ 2) (Sum.inl s) {Sum.inr p} = 0) := by
  let M' := M.augmentedSSP sg ag; let κ' := M'.stateKernel (detPolicy μ')
  have hsq x₀ z (htr : M'.trans (Sum.inl s) (μ' (Sum.inl s)) = PMF.pure x₀) :
      (κ' ^ 2) (Sum.inl s) {z} = κ' x₀ {z} := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add_apply_singleton, tsum_fintype, pow_one]
    simp [κ', M'.stateKernel_detPolicy_apply_singleton, htr, PMF.pure_apply]
  by_cases hs : s = sg
  · subst s; have hμsg : μ sg = ag := Finset.mem_singleton.1 (hSSP.admissible_goal ▸ hμ sg)
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    all_goals rw [hsq (Sum.inl sg) _ (by simp [M', heq sg, hμsg]),
      M'.stateKernel_detPolicy_apply_singleton, heq sg, hμsg, M.augmentedSSP_trans_inl_goal]
    all_goals simp [M.stateKernel_detPolicy_apply_singleton, hμsg, hSSP.trans_goal, PMF.pure_apply]
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> rw [hsq (Sum.inr ⟨(s, μ s), hμ s⟩) _
        (by simp [M', heq s, hs, hμ s]),
      M'.stateKernel_detPolicy_apply_singleton, M.augmentedSSP_trans_inr]
    · rw [M.stateKernel_detPolicy_apply_singleton]
      exact pmf_map_apply_of_inj Sum.inl Sum.inl_injective _ _
    · simp [PMF.map_apply]

private lemma augmentedSSP_stateKernel_even_inl {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ' : S ⊕ M.AdmissiblePair → Option A} {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (heq : ∀ s : S, μ' (Sum.inl s) = some (μ s)) (t : ℕ) (s : S) :
    (∀ s' : S, ((M.augmentedSSP sg ag).stateKernel (detPolicy μ') ^ (2 * t)) (Sum.inl s)
      {Sum.inl s'} = (M.stateKernel (detPolicy μ) ^ t) s {s'}) ∧ (∀ p : M.AdmissiblePair,
      ((M.augmentedSSP sg ag).stateKernel (detPolicy μ') ^ (2 * t))
        (Sum.inl s) {Sum.inr p} = 0) := by
  let κ' := (M.augmentedSSP sg ag).stateKernel (detPolicy μ')
  induction t generalizing s with
  | zero => refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _), Pi.single_apply]
  | succ t ih =>
    have hsq := M.augmentedSSP_stateKernel_sq_inl hSSP hμ heq s
    have hadd z : (κ' ^ (2 * (t + 1))) (Sum.inl s) {z} =
        ∑ u : S, M.stateKernel (detPolicy μ) s {u} * (κ' ^ (2 * t)) (Sum.inl u) {z} := by
      rw [show 2 * (t + 1) = 2 + 2 * t by ring, Kernel.pow_add_apply_singleton, tsum_fintype,
        sum_sum_inr_zero fun p ↦ by rw [hsq.2 p, zero_mul]]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hsq.1 u]
    exact ⟨fun s' ↦ by
        rw [hadd, show t + 1 = 1 + t by ring, Kernel.pow_add_apply_singleton, tsum_fintype]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_one, (ih u).1 s'],
      fun p ↦ by rw [hadd]; exact Finset.sum_eq_zero fun u _ ↦ by rw [(ih u).2 p, mul_zero]⟩

private lemma augmentedSSP_isProperDetPolicy_iff {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ' : S ⊕ M.AdmissiblePair → Option A}
    (hμ' : (M.augmentedSSP sg ag).IsAdmissibleDetPolicy μ') :
    let μ : S → A := fun s ↦ (μ' (Sum.inl s)).getD ag
    (M.augmentedSSP sg ag).IsProperDetPolicy (Sum.inl sg) μ' ↔ M.IsProperDetPolicy sg μ := by
  intro μ; obtain ⟨hμ, heq⟩ := M.augmentedSSP_policy_extract hSSP hμ'
  let M' := M.augmentedSSP sg ag; have hSSP' := M.augmentedSSP_isSSP sg ag
  constructor
  · intro hp; refine ⟨hμ, fun s₀ ↦ ?_⟩
    have hev : (fun t ↦ ((M.stateKernel (detPolicy μ) ^ t) s₀ {sg}).toReal) =
        (fun t ↦ ((M'.stateKernel (detPolicy μ') ^ (2 * t)) (Sum.inl s₀) {Sum.inl sg}).toReal) :=
      funext fun t ↦ by rw [(M.augmentedSSP_stateKernel_even_inl hSSP hμ heq t s₀).1 sg]
    exact hev ▸ (hp.2 (Sum.inl s₀)).comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  · intro hp; refine ⟨hμ', fun x ↦ ?_⟩
    have hinl s₀ : Tendsto (fun n : ℕ ↦
        ((M'.stateKernel (detPolicy μ') ^ n) (Sum.inl s₀) {Sum.inl sg}).toReal) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((hp.2 s₀).comp tendsto_div_two_atTop)
        tendsto_const_nhds (fun n ↦ ?_) (fun _ ↦ toReal_measure_le_one _ _)
      rw [Function.comp_apply, ← (M.augmentedSSP_stateKernel_even_inl hSSP hμ heq (n / 2) s₀).1 sg]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hSSP'.stateKernel_pow_goal_le_of_le
        ((M'.isAdmissiblePolicy_detPolicy_iff μ').2 hμ') (Nat.mul_div_le n 2) (Sum.inl s₀))
    cases x with | inl s₀ => exact hinl s₀ | inr p =>
      rw [← tendsto_add_atTop_iff_nat 1]
      have hsucc n : ((M'.stateKernel (detPolicy μ') ^ (n + 1)) (Sum.inr p)
          {Sum.inl sg}).toReal = ∑ s' : S, (M.trans p.1.1 p.1.2 s').toReal *
            ((M'.stateKernel (detPolicy μ') ^ n) (Sum.inl s') {Sum.inl sg}).toReal := by
        rw [add_comm n 1, toReal_kernel_pow_add_singleton, sum_sum_inr_zero fun q ↦ by
          dsimp only [M']; rw [pow_one, M'.stateKernel_detPolicy_apply_singleton,
            M.augmentedSSP_trans_inr]; simp [PMF.map_apply]]
        exact Finset.sum_congr rfl fun s' _ ↦ by
          dsimp only [M']; rw [pow_one, M'.stateKernel_detPolicy_apply_singleton,
            M.augmentedSSP_trans_inr, pmf_map_apply_of_inj Sum.inl Sum.inl_injective]
      dsimp only [M'] at hsucc; simp_rw [hsucc]
      exact (show ∑ s' : S, (M.trans p.1.1 p.1.2 s').toReal * (1 : ℝ) = 1 by
        simp [PMF.sum_toReal_eq_one]) ▸ tendsto_sum_finset Finset.univ fun s' _ ↦
        tendsto_const_nhds.mul (hinl s')

private lemma augmentedSSP_finiteHorizonDetReturn_inl {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    {μ' : S ⊕ M.AdmissiblePair → Option A}
    (hμ' : (M.augmentedSSP sg ag).IsAdmissibleDetPolicy μ') (N : ℕ) (s : S) :
    let μ : S → A := fun s ↦ (μ' (Sum.inl s)).getD ag
    (M.augmentedSSP sg ag).finiteHorizonDetReturn μ' N (Sum.inl s) =
      M.finiteHorizonDetReturn μ (N / 2) s := by
  intro μ; obtain ⟨hμ, heq⟩ := M.augmentedSSP_policy_extract hSSP hμ'
  let M' := M.augmentedSSP sg ag; let κ' := M'.stateKernel (detPolicy μ')
  have hev k := M.augmentedSSP_stateKernel_even_inl hSSP hμ heq k s
  have heven k : ∑ x', ((κ' ^ (2 * k)) (Sum.inl s) {x'}).toReal * M'.meanReward x' (μ' x') = 0 :=
    (sum_sum_inr_zero fun p ↦ by rw [(hev k).2 p, ENNReal.toReal_zero, zero_mul]).trans
      (Finset.sum_eq_zero fun _ _ ↦ by simp [M'])
  have hodd k :
      ∑ x', ((κ' ^ (2 * k + 1)) (Sum.inl s) {x'}).toReal * M'.meanReward x' (μ' x') =
      ∑ s' : S, ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal * M.meanReward s' (μ s') := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun _ _ ↦ by simp [M']), zero_add]
    have hp_val p : ((κ' ^ (2 * k + 1)) (Sum.inl s) {Sum.inr p}).toReal = ∑ s' : S,
        ((M.stateKernel (detPolicy μ) ^ k) s {s'}).toReal *
          (κ' (Sum.inl s') {Sum.inr p}).toReal := by
      rw [toReal_kernel_pow_add_singleton, sum_sum_inr_zero fun q ↦ by
        rw [(hev k).2 q, ENNReal.toReal_zero, zero_mul]]
      exact Finset.sum_congr rfl fun s' _ ↦ by rw [(hev k).1 s', pow_one]
    simp only [hp_val, M', M.augmentedSSP_meanReward_inr, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    by_cases hs' : s' = sg
    · subst s'; have hμsg : μ sg = ag := Finset.mem_singleton.1 (hSSP.admissible_goal ▸ hμ sg)
      rw [hμsg, hSSP.meanReward_goal]; exact Finset.sum_eq_zero fun p _ ↦ by
        dsimp [κ']; rw [M'.stateKernel_detPolicy_apply_singleton,
          (heq sg).trans (congrArg some hμsg), M.augmentedSSP_trans_inl_goal, PMF.pure_apply]; simp
    · rw [Finset.sum_eq_single ⟨(s', μ s'), hμ s'⟩ (fun p _ hp ↦ by
          dsimp [κ']; dsimp only [μ] at hp; rw [M'.stateKernel_detPolicy_apply_singleton, heq s',
            M.augmentedSSP_trans_inl_ne sg ag hs' (hμ s'), PMF.pure_apply]; simp [hp])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      dsimp [κ']; rw [M'.stateKernel_detPolicy_apply_singleton, heq s',
        M.augmentedSSP_trans_inl_ne sg ag hs' (hμ s'), PMF.pure_apply]; simp [μ]
  rw [finiteHorizonDetReturn_eq M' μ' N (Sum.inl s), finiteHorizonDetReturn_eq M μ (N / 2) s]
  induction N with | zero => simp | succ N ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, heven k, add_zero]
      simp [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    · rw [hodd k, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        Finset.sum_range_succ]

/-- If `M` satisfies Assumptions 1 and 2, then `M.augmentedSSP sg ag` satisfies Assumption 2
(`HasAssumption2 (Sum.inl sg)`). -/
theorem augmentedSSP_hasAssumption2 {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) : (M.augmentedSSP sg ag).HasAssumption2 (Sum.inl sg) := by
  let M' := M.augmentedSSP sg ag; refine ⟨?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := hAss2.1
    let μ' : S ⊕ M.AdmissiblePair → Option A := fun | Sum.inl s => some (μ s) | Sum.inr _ => none
    have hμ'_adm : M'.IsAdmissibleDetPolicy μ' := fun
      | Sum.inl s => by
        by_cases hs : s = sg
        · subst s; simp [M', μ', Finset.mem_singleton.1 (hSSP.admissible_goal ▸ hμ.1 sg)]
        · simp [M', μ', hs, hμ.1 s]
      | Sum.inr _ => by simp [M', μ']
    exact ⟨μ', (M.augmentedSSP_isProperDetPolicy_iff hSSP hμ'_adm).2 (by simpa [μ'] using hμ)⟩
  · intro μ' ⟨hμ'_adm, hμ'_imp⟩; let μ : S → A := fun s ↦ (μ' (Sum.inl s)).getD ag
    obtain ⟨s₀, hs₀⟩ := hAss2.2 μ ⟨(M.augmentedSSP_policy_extract hSSP hμ'_adm).1,
      fun hp ↦ hμ'_imp ((M.augmentedSSP_isProperDetPolicy_iff hSSP hμ'_adm).2 hp)⟩
    refine ⟨Sum.inl s₀, ?_⟩
    change Tendsto (fun T ↦
      ((M.augmentedSSP sg ag).finiteHorizonDetReturn μ' T (Sum.inl s₀) : EReal)) atTop (𝓝 ⊥)
    simp_rw [fun N ↦ M.augmentedSSP_finiteHorizonDetReturn_inl hSSP hμ'_adm N s₀]
    exact hs₀.comp tendsto_div_two_atTop

private lemma augmentedSSP_optSSPValue_eq_pieces {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) :
    let hSSP' := M.augmentedSSP_isSSP sg ag
    let hAss2' := M.augmentedSSP_hasAssumption2 hSSP hAss2
    let W : S ⊕ M.AdmissiblePair → ℝ := fun
      | Sum.inl s => M.optSSPValue hSSP hAss2 s | Sum.inr p => M.optSSPQValue hSSP hAss2 p.1.1 p.1.2
    (M.augmentedSSP sg ag).optSSPValue hSSP' hAss2' = W := by
  intro hSSP' hAss2' W; let M' := M.augmentedSSP sg ag
  have hWg : W (Sum.inl sg) = 0 := M.optSSPValue_goal hSSP hAss2
  have hWfix : M'.bellmanVOp 1 W = W := by
    ext x; cases x with
    | inl s =>
      by_cases hs : s = sg
      · subst s; rw [hSSP'.bellmanVOp_goal hWg]; exact hWg.symm
      · dsimp only [W]; rw [M'.bellmanVOp_apply, finsetMax_eq_of_eq
          (M.augmentedSSP_admissible_inl_ne sg ag hs) _ ((M.nonempty_admissible s).image some),
          finsetMax_def, Finset.sup'_image, ← M.finsetMax_optSSPQValue hSSP hAss2 s, finsetMax_def]
        exact Finset.sup'_congr (M.nonempty_admissible s) rfl fun a ha ↦ by
          simp [M', FiniteMDP.bellmanQVal_def, hs, ha, PMF.pure_apply, apply_ite ENNReal.toReal]
    | inr p =>
      rw [M'.bellmanVOp_apply, finsetMax_eq_of_eq (M.augmentedSSP_admissible_inr sg ag p) _
        (Finset.singleton_nonempty none), finsetMax_def, Finset.sup'_singleton,
        FiniteMDP.bellmanQVal_def, M.augmentedSSP_meanReward_inr, one_mul, M.augmentedSSP_trans_inr,
        sum_sum_inr_zero fun q ↦ by simp [PMF.map_apply]]
      dsimp [W]; rw [M.optSSPQValue_def, M.bellmanQVal_def, one_mul]
      exact congrArg (M.meanReward p.1.1 p.1.2 + ·) (Finset.sum_congr rfl fun s' _ ↦ by
        rw [pmf_map_apply_of_inj Sum.inl Sum.inl_injective])
  obtain ⟨_, _, hu⟩ := M'.bellmanVOp_unique_fixedPoint hSSP' hAss2'
  exact Subtype.ext_iff.1 ((hu ⟨_, M'.optSSPValue_goal hSSP' hAss2'⟩
    (M'.bellmanVOp_optSSPValue hSSP' hAss2')).trans (hu ⟨W, hWg⟩ hWfix).symm)

/-- On `Sum.inl s`, the optimal value of `augmentedSSP` equals `M.optSSPValue`. -/
theorem augmentedSSP_optSSPValue_inl {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) (s : S) :
    (M.augmentedSSP sg ag).optSSPValue (M.augmentedSSP_isSSP sg ag)
      (M.augmentedSSP_hasAssumption2 hSSP hAss2) (Sum.inl s) = M.optSSPValue hSSP hAss2 s :=
  congrFun (M.augmentedSSP_optSSPValue_eq_pieces hSSP hAss2) (Sum.inl s)

/-- On `Sum.inr ⟨(s, a), ha⟩`, the optimal value of `augmentedSSP` equals `M.optSSPQValue s a`. -/
theorem augmentedSSP_optSSPValue_inr {sg : S} {ag : A} (hSSP : M.IsSSP sg ag)
    (hAss2 : M.HasAssumption2 sg) (s : S) (a : A) (ha : a ∈ M.admissible s) :
    (M.augmentedSSP sg ag).optSSPValue (M.augmentedSSP_isSSP sg ag)
      (M.augmentedSSP_hasAssumption2 hSSP hAss2) (Sum.inr ⟨(s, a), ha⟩) =
      M.optSSPQValue hSSP hAss2 s a :=
  congrFun (M.augmentedSSP_optSSPValue_eq_pieces hSSP hAss2) (Sum.inr ⟨(s, a), ha⟩)

end AugmentedAssumption2
end AugmentedSSP

section DiscountedToSSP
variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Discounted-to-SSP reduction (Bertsekas 2019, Sec. 4.3; `sections/theoretical_results.tex:233`):
adjoins a fictitious zero-reward absorbing goal state `none : Option S` with action
`none : Option A`, continuing along `(M.trans s a).map some` with probability `γ` and jumping to
`none` with probability `1 - γ`. -/
def discountedToSSP (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : FiniteMDP (Option S) (Option A) where
  admissible | none => {none} | some s => (M.admissible s).map ⟨some, Option.some_injective A⟩
  nonempty_admissible
    | none => Finset.singleton_nonempty none | some s => (M.nonempty_admissible s).map
  trans
    | none, _ => PMF.pure none
    | some s, some a => (ProbabilityTheory.bernoulliMeasure true false ⟨γ, hγ₀, hγ₁.le⟩).toPMF.bind
        fun keep ↦ if keep then (M.trans s a).map some else PMF.pure none
    | some _, none => PMF.pure none
  reward | none, _ | some _, none => Measure.dirac 0 | some s, some a => M.reward s a
  reward_isProb | none, _ | some _, none => inferInstance | some s, some a => M.reward_isProb s a
  reward_integrable
    | none, _ | some _, none => integrable_dirac (by simp)
    | some s, some a => M.reward_integrable s a
  init := M.init.map some

section DiscountedLemmas
variable (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
@[simp] lemma discountedToSSP_admissible_none :
    (M.discountedToSSP γ hγ₀ hγ₁).admissible none = {none} := rfl
@[simp] lemma discountedToSSP_admissible_some (s : S) :
    (M.discountedToSSP γ hγ₀ hγ₁).admissible (some s) =
      (M.admissible s).map ⟨some, Option.some_injective A⟩ := rfl
@[simp] lemma discountedToSSP_trans_none (a' : Option A) :
    (M.discountedToSSP γ hγ₀ hγ₁).trans none a' = PMF.pure none := rfl
@[simp] lemma discountedToSSP_meanReward_some (s : S) (a : A) :
    (M.discountedToSSP γ hγ₀ hγ₁).meanReward (some s) (some a) = M.meanReward s a := rfl

lemma discountedToSSP_trans_some_none_toReal (s : S) (a : A) :
    ((M.discountedToSSP γ hγ₀ hγ₁).trans (some s) (some a) none).toReal = 1 - γ := by
  simp [discountedToSSP, PMF.bind_apply, tsum_fintype, PMF.map_apply,
    PMF.pure_apply, Measure.toPMF_apply]

lemma discountedToSSP_trans_some_some_toReal (s : S) (a : A) (s' : S) :
    ((M.discountedToSSP γ hγ₀ hγ₁).trans (some s) (some a) (some s')).toReal =
      γ * (M.trans s a s').toReal := by
  simp [discountedToSSP, PMF.bind_apply, tsum_fintype, pmf_map_apply_of_inj some
    (Option.some_injective S), PMF.pure_apply, ENNReal.toReal_mul, Measure.toPMF_apply]

/-- The discounted-to-SSP reduction satisfies Assumption 1 (`IsSSP none none`). -/
theorem discountedToSSP_isSSP : (M.discountedToSSP γ hγ₀ hγ₁).IsSSP none none where
  admissible_goal := rfl; trans_goal := rfl; reward_goal := rfl
  unique_goal x hadm _ _ := by cases x with | none => rfl | some s =>
    obtain ⟨a, ha⟩ := M.nonempty_admissible s
    exact absurd (show some a ∈ ({none} : Finset _) from hadm ▸ Finset.mem_map.2 ⟨a, ha, rfl⟩)
      (by simp)
end DiscountedLemmas

section DiscountedProperAndValue
variable [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)]

/-- Under any admissible deterministic policy of `discountedToSSP`, the probability of being at
the fictitious goal `none` by step `t` is at least `1 - γ ^ t`. -/
lemma discountedToSSP_reach_goal_ge {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : Option S → Option A}
    (hμ : (M.discountedToSSP γ hγ₀ hγ₁).IsAdmissibleDetPolicy μ) (t : ℕ) (x : Option S) :
    1 - γ ^ t ≤
      (((M.discountedToSSP γ hγ₀ hγ₁).stateKernel (detPolicy μ) ^ t) x {none}).toReal := by
  let M' := M.discountedToSSP γ hγ₀ hγ₁; have hSSP' := M.discountedToSSP_isSSP γ hγ₀ hγ₁
  have hadm := (M'.isAdmissiblePolicy_detPolicy_iff μ).2 hμ
  induction t generalizing x with
  | zero => simp only [pow_zero, sub_self]; exact ENNReal.toReal_nonneg
  | succ t ih => cases x with
    | none => rw [hSSP'.stateKernel_goal_pow_singleton hadm (t + 1), ENNReal.toReal_one]
              linarith [pow_nonneg hγ₀ (t + 1)]
    | some s =>
      obtain ⟨a, _, haeq⟩ := Finset.mem_map.1 (M.discountedToSSP_admissible_some γ hγ₀ hγ₁ s ▸
        hμ (some s)); change some a = μ (some s) at haeq
      rw [add_comm t 1, toReal_kernel_pow_add_singleton, Fintype.sum_option]
      simp_rw [pow_one, FiniteMDP.stateKernel_detPolicy_apply_singleton]
      rw [← haeq, hSSP'.stateKernel_goal_pow_singleton hadm t, ENNReal.toReal_one, mul_one,
        M.discountedToSSP_trans_some_none_toReal]
      have htail : ∑ s' : S, (γ * (M.trans s a s').toReal) * (1 - γ ^ t) ≤ ∑ s' : S,
          (M'.trans (some s) (some a) (some s')).toReal *
          ((M'.stateKernel (detPolicy μ) ^ t) (some s') {none}).toReal :=
        Finset.sum_le_sum fun s' _ ↦
          (M.discountedToSSP_trans_some_some_toReal γ hγ₀ hγ₁ s a s').symm ▸
            mul_le_mul_of_nonneg_left (ih (some s')) (mul_nonneg hγ₀ ENNReal.toReal_nonneg)
      have hsum1 : ∑ s' : S, (γ * (M.trans s a s').toReal) * (1 - γ ^ t) = γ * (1 - γ ^ t) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      linarith [show 1 - γ ^ (1 + t) = (1 - γ) + γ * (1 - γ ^ t) by ring]

/-- Every admissible deterministic policy of `discountedToSSP` is proper. -/
theorem discountedToSSP_all_proper {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : Option S → Option A} (hμ : (M.discountedToSSP γ hγ₀ hγ₁).IsAdmissibleDetPolicy μ) :
    (M.discountedToSSP γ hγ₀ hγ₁).IsProperDetPolicy none μ :=
  ⟨hμ, fun x ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁))
    tendsto_const_nhds (fun t ↦ M.discountedToSSP_reach_goal_ge hγ₀ hγ₁ hμ t x)
    (fun _ ↦ toReal_measure_le_one _ _)⟩

/-- `discountedToSSP` satisfies Assumption 2 (`HasAssumption2 none`), since an admissible
deterministic policy exists and no improper deterministic policies exist. -/
theorem discountedToSSP_hasAssumption2 (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (M.discountedToSSP γ hγ₀ hγ₁).HasAssumption2 none :=
  ⟨⟨fun | none => none | some s => some (M.nonempty_admissible s).choose,
    M.discountedToSSP_all_proper hγ₀ hγ₁ fun
      | none => by simp
      | some s => Finset.mem_map.2 ⟨_, (M.nonempty_admissible s).choose_spec, rfl⟩⟩,
    fun μ ⟨hμ_adm, hμ_imp⟩ ↦ False.elim (hμ_imp (M.discountedToSSP_all_proper hγ₀ hγ₁ hμ_adm))⟩

/-- Restricting the optimal SSP value function of `discountedToSSP` to `some s` yields a fixed
point of `M.bellmanVOp γ`. -/
theorem discountedToSSP_optSSPValue_some_fixedPoint (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    let V := (M.discountedToSSP γ hγ₀ hγ₁).optSSPValue
      (M.discountedToSSP_isSSP γ hγ₀ hγ₁) (M.discountedToSSP_hasAssumption2 γ hγ₀ hγ₁)
    M.bellmanVOp γ (fun s ↦ V (some s)) = fun s ↦ V (some s) := by
  intro V; let M' := M.discountedToSSP γ hγ₀ hγ₁
  ext s
  have hq : ((M'.bellmanQVal 1 V (some s)) ∘ (⟨some, Option.some_injective A⟩ : A ↪ Option A)) =
      M.bellmanQVal γ (fun s' ↦ V (some s')) s := by
    ext a; change M'.meanReward (some s) (some a) + 1 * ∑ x' : Option S,
        (M'.trans (some s) (some a) x').toReal * V x' =
      M.meanReward s a + γ * ∑ s' : S, (M.trans s a s').toReal * V (some s')
    rw [M.discountedToSSP_meanReward_some, one_mul, Fintype.sum_option,
      (show V none = 0 from M'.optSSPValue_goal _ _), mul_zero, zero_add, Finset.mul_sum]
    exact congrArg (M.meanReward s a + ·) (Finset.sum_congr rfl fun s' _ ↦ by
      rw [M.discountedToSSP_trans_some_some_toReal]; ring)
  rw [M.bellmanVOp_apply, ← hq, finsetMax_def, ← Finset.sup'_map _ (M.nonempty_admissible s).map,
    ← finsetMax_def, ← finsetMax_eq_of_eq (M.discountedToSSP_admissible_some γ hγ₀ hγ₁ s)
      (M'.nonempty_admissible (some s)) (M.nonempty_admissible s).map, ← M'.bellmanVOp_apply]
  exact congrFun (M'.bellmanVOp_optSSPValue (M.discountedToSSP_isSSP γ hγ₀ hγ₁)
    (M.discountedToSSP_hasAssumption2 γ hγ₀ hγ₁)) (some s)

/-- When every action is admissible at every state (`∀ s, M.admissible s = Finset.univ`) and
`[Nonempty A]`, `discountedToSSP.optSSPValue` at `some s` equals `ProbabilityTheory.optValue`
from `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic`. -/
theorem discountedToSSP_optSSPValue_eq_optValue [Nonempty A]
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hadm : ∀ s : S, M.admissible s = Finset.univ) (s : S) :
    (M.discountedToSSP γ hγ₀ hγ₁).optSSPValue
        (M.discountedToSSP_isSSP γ hγ₀ hγ₁) (M.discountedToSSP_hasAssumption2 γ hγ₀ hγ₁)
        (some s) = ProbabilityTheory.optValue M.trans M.meanReward hγ₀ hγ₁ s := by
  let V := (M.discountedToSSP γ hγ₀ hγ₁).optSSPValue
    (M.discountedToSSP_isSSP γ hγ₀ hγ₁) (M.discountedToSSP_hasAssumption2 γ hγ₀ hγ₁)
  have hopt : ProbabilityTheory.optBellmanOp M.trans M.meanReward γ (fun s' ↦ V (some s')) =
      fun s' ↦ V (some s') := by
    refine (Eq.trans ?_ (M.discountedToSSP_optSSPValue_some_fixedPoint γ hγ₀ hγ₁))
    ext s'; rw [ProbabilityTheory.optBellmanOp_apply, M.bellmanVOp_apply,
      finsetMax_eq_of_eq (hadm s') _ Finset.univ_nonempty, finsetMax_def]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ by
      rw [ProbabilityTheory.bellmanActionVal_def, M.bellmanQVal_def]
  exact congrFun (ProbabilityTheory.optValue_unique M.trans M.meanReward hγ₀ hγ₁ hopt) s

end DiscountedProperAndValue
end DiscountedToSSP
end FiniteMDP
end Papers.arxiv_2606_04845

end
end
