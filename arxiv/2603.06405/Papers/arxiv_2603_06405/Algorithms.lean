module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Papers.arxiv_2603_06405.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposed Solution Algorithms, Invariants, and Complexity Analyses (Sections 4–5)

This module formalizes Section 4 (Algorithms 1–4 and their complexity analyses) and the Section 5.2
experimental parameter relations of Dildar Ali, Abishek Salaria, Ansh Jasrotia, and Suman Banerjee,
*Tag-specific Regret Minimization Problem in Outdoor Advertising* (`arXiv:2603.06405`):

* **Algorithm 1 (`Algo:AITS`)**: Adaptive Influential Tag Selection (`aits`), together with its
  subset invariant, iteration count, stopping condition, submodular approximation guarantee, and
  `O(|T'| · |T|² · c)` evaluation complexity bound.
* **Algorithm 2 (`Algo:RR-Tag-Greedy`, BG)**: Fairness-Aware Round-Robin Greedy Algorithm
  (`roundRobinGreedy`), proving advertiser ordering by `u_i / σ_i`, pairwise-disjoint slot
  allocation, exact inter-tag round-robin fairness (`| |S_{i,t₁}| - |S_{i,t₂}| | ≤ 1`), and the
  `O(|BS|²)` allocation-phase evaluation complexity bound.
* **Algorithm 3 (`Algo:RR-Randomized-Greedy`, RG)**: Fairness-Aware Randomized Round-Robin Greedy
  Algorithm (`randomizedRoundRobinGreedy`), proving disjointness, pool conservation, inter-tag
  round-robin fairness, and the `O(|BS| · s)` evaluation complexity bound.
* **Algorithm 4 (`Algo:RLS`, RLS)**: Randomized Local Search (`randomizedLocalSearch`), proving
  disjointness, monotone incumbent improvement across the initial RG solution and all `N`
  randomized search iterations, and the `O(|BS| · s + N · (aitsWork + |BS|))` work bound.
* **Section 5.2 Parameter Identities**: `β = α / |A|` and non-negativity/bounds of experimental
  parameters.

## Main definitions

* `Papers.arxiv_2603_06405.tagSetInfluence`: aggregate tag-set influence over a user population.
* `Papers.arxiv_2603_06405.aits`, `aitsSteps`, `aitsWork`: Algorithm 1 (AITS).
* `Papers.arxiv_2603_06405.sortAdvertisersByRatio`, `regretGainPerCost`,
  `roundRobinGreedy`: Algorithm 2 (BG).
* `Papers.arxiv_2603_06405.randomizedRoundRobinGreedy`: Algorithm 3 (RG).
* `Papers.arxiv_2603_06405.randomizedLocalSearch`: Algorithm 4 (RLS).
* `Papers.arxiv_2603_06405.demandSupplyRatio`, `avgIndivDemandRatio`: Section 5.2 parameters.

## Main results

* `Papers.arxiv_2603_06405.tagSetInfluence_submodular`: submodularity of tag-set influence.
* `Papers.arxiv_2603_06405.aits_submodular_approx_bound`, `aits_work_le`: approximation and
  complexity guarantees for Algorithm 1.
* `Papers.arxiv_2603_06405.roundRobinGreedy_isDisjointAllocation`,
  `roundRobinGreedy_tag_fairness`, `roundRobinGreedy_evals_le`: correctness, fairness, and
  quadratic evaluation bound for Algorithm 2.
* `Papers.arxiv_2603_06405.randomizedRoundRobinGreedy_isDisjointAllocation`,
  `randomizedRoundRobinGreedy_tag_fairness`, `randomizedRoundRobinGreedy_evals_le`: correctness,
  fairness, and `|BS| · s` evaluation bound for Algorithm 3.
* `Papers.arxiv_2603_06405.rlsLoop_regret_le_init`, `rlsLoop_regret_le_iter`,
  `randomizedLocalSearch_isDisjointAllocation`, `randomizedLocalSearch_work_le`: monotone
  improvement, disjointness, and complexity bound for Algorithm 4.
-/

public section

namespace Papers.arxiv_2603_06405

open Finset Cslib.Algorithms.Lean.Submodular

/-! ## General Helper: Maximizer Over a Nonempty Finset -/

/-- Select an element of a nonempty `Finset` attaining the maximum of a real-valued score `g`. -/
noncomputable def argMaxFinset {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (g : ι → ℝ) : ι :=
  Classical.choose (Finset.exists_max_image S g hS)

/-- `argMaxFinset S hS g` belongs to `S`. -/
theorem argMaxFinset_mem {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (g : ι → ℝ) :
    argMaxFinset S hS g ∈ S :=
  (Classical.choose_spec (Finset.exists_max_image S g hS)).1

/-- `argMaxFinset S hS g` maximizes `g` over `S`. -/
theorem argMaxFinset_ge {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (g : ι → ℝ)
    {x : ι} (hx : x ∈ S) :
    g x ≤ g (argMaxFinset S hS g) :=
  (Classical.choose_spec (Finset.exists_max_image S g hS)).2 x hx

/-! ## Section 4.1: Algorithm 1 — Adaptive Influential Tag Selection (AITS) -/

/-- Aggregate trajectory influence of a tag subset `T'` over users `U` (`I(T') = ∑ u ∈ U,
Pr(u | T')`, Section 4.1). -/
abbrev tagSetInfluence {υ τ : Type*} (users : Finset υ) (probTag : υ → τ → ℝ)
    (T' : Finset τ) : ℝ :=
  totalTagInfluence users probTag T'

/-- `tagSetInfluence` is non-negative when tag probabilities lie in `[0, 1]`. -/
theorem tagSetInfluence_nonneg {υ τ : Type*} (users : Finset υ) (probTag : υ → τ → ℝ)
    (hp : ∀ u ∈ users, ∀ t, 0 ≤ probTag u t ∧ probTag u t ≤ 1) (T' : Finset τ) :
    0 ≤ tagSetInfluence users probTag T' :=
  totalTagInfluence_nonneg users (fun u hu t => (hp u hu t).1) (fun u hu t => (hp u hu t).2) T'

/-- `tagSetInfluence` is monotone in the selected tag set. -/
theorem tagSetInfluence_monotone {υ τ : Type*}
    (users : Finset υ) (probTag : υ → τ → ℝ)
    (hp : ∀ u ∈ users, ∀ t, 0 ≤ probTag u t ∧ probTag u t ≤ 1) :
    Monotone (tagSetInfluence users probTag) :=
  totalTagInfluence_monotone users (fun u hu t => (hp u hu t).1) (fun u hu t => (hp u hu t).2)

/-- `tagSetInfluence` is submodular (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`) when all
probabilities lie in `[0, 1]`. -/
theorem tagSetInfluence_submodular {υ τ : Type*} [DecidableEq τ]
    (users : Finset υ) (probTag : υ → τ → ℝ)
    (hp : ∀ u ∈ users, ∀ t, 0 ≤ probTag u t ∧ probTag u t ≤ 1) :
    IsSubmodular (tagSetInfluence users probTag) :=
  totalTagInfluence_submodular users (fun u hu t => (hp u hu t).1) (fun u hu t => (hp u hu t).2)

/-- Result bundle of Algorithm 1 (AITS): selected tag set `selected`, number of added tags `steps`,
and total trajectory-tuple evaluation count `work`. -/
@[ext]
structure AITSResult (τ : Type*) where
  /-- Selected influential tag set `T' ⊆ T`. -/
  selected : Finset τ
  /-- Number of tags added (`|T'|`). -/
  steps : ℕ
  /-- Total evaluation work (counting `(T \ T').card * (T'.card + 1) * c` per scan). -/
  work : ℕ

/-- Recursive loop implementing Algorithm 1 (`Algo:AITS`, `main.tex:353–373`) with explicit
termination fuel `fuel`. At each iteration, if `T \ T'` is nonempty, select
`t* = argmax_{t ∈ T \ T'} (f (insert t T') - f T')`; break if `Δ(t* | T') < ω · f(T')`,
otherwise add `t*` to `T'` and continue. -/
noncomputable def aitsLoop {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ) :
    ℕ → Finset τ → ℕ → ℕ → AITSResult τ
  | 0, T', steps, work => ⟨T', steps, work⟩
  | fuel + 1, T', steps, work =>
    if hne : (T \ T').Nonempty then
      let scanWork := (T \ T').card * (T'.card + 1) * c
      let tStar := argMaxFinset (T \ T') hne (fun t => marginalGain f T' t)
      if marginalGain f T' tStar < ω * f T' then
        ⟨T', steps, work + scanWork⟩
      else
        aitsLoop f T ω c fuel (insert tStar T') (steps + 1) (work + scanWork)
    else
      ⟨T', steps, work⟩

/-- Run Algorithm 1 (`Algo:AITS`) starting from `T' = ∅` with fuel `T.card + 1` (enough for every
possible addition plus a final check). -/
noncomputable def aitsRun {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ) : AITSResult τ :=
  aitsLoop f T ω c (T.card + 1) ∅ 0 0

/-- Output tag subset `T' = AITS(T, f, ω)` of Algorithm 1 (`Algo:AITS`). -/
noncomputable def aits {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) : Finset τ :=
  (aitsRun f T ω 1).selected

private theorem aitsLoop_invariants {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ) :
    ∀ (fuel : ℕ) (T' : Finset τ) (steps work : ℕ),
      T' ⊆ T →
      (T \ T').card < fuel →
      let res := aitsLoop f T ω c fuel T' steps work
      res.selected ⊆ T ∧
      T' ⊆ res.selected ∧
      res.steps + T'.card = steps + res.selected.card ∧
      (∀ t ∈ T \ res.selected, marginalGain f res.selected t < ω * f res.selected) ∧
      res.work ≤ work + (res.selected.card - T'.card + 1) * (T.card ^ 2 * c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
    intro T' steps work hsub hlt
    simp only [aitsLoop]
    split_ifs with hne hbreak
    · -- Break branch: every remaining tag has marginal gain `< ω * f T'`.
      have hcard_le : (T \ T').card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      have hT'_le : T'.card < T.card := by
        obtain ⟨t, ht⟩ := hne
        have hss : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
          rw [heq, Finset.sdiff_self] at ht; exact Finset.notMem_empty _ ht⟩
        exact Finset.card_lt_card hss
      refine ⟨hsub, Finset.Subset.refl _, rfl, fun t ht => ?_, ?_⟩
      · exact lt_of_le_of_lt (argMaxFinset_ge (T \ T') hne (fun x => marginalGain f T' x) ht) hbreak
      · have hprod : (T \ T').card * (T'.card + 1) ≤ T.card ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hcard_le (by omega)
        have hmul : (T \ T').card * (T'.card + 1) * c ≤ T.card ^ 2 * c :=
          Nat.mul_le_mul_right c hprod
        dsimp only
        simp only [Nat.sub_self, Nat.zero_add, one_mul]
        omega
    · -- Continue branch: add `tStar ∈ T \ T'`.
      set tStar := argMaxFinset (T \ T') hne (fun t => marginalGain f T' t)
      have ht_mem : tStar ∈ T \ T' := argMaxFinset_mem (T \ T') hne _
      have htT : tStar ∈ T := (Finset.mem_sdiff.mp ht_mem).1
      have htNot : tStar ∉ T' := (Finset.mem_sdiff.mp ht_mem).2
      have hsub' : insert tStar T' ⊆ T := Finset.insert_subset_iff.mpr ⟨htT, hsub⟩
      have hcard_ins : (insert tStar T').card = T'.card + 1 := Finset.card_insert_of_notMem htNot
      have hsdiff_eq : T \ insert tStar T' = (T \ T').erase tStar := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hsdiff_card : (T \ insert tStar T').card + 1 = (T \ T').card := by
        rw [hsdiff_eq, Finset.card_erase_add_one ht_mem]
      have hcard_le : (T \ T').card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      have hT'_lt : T'.card < T.card := by
        have hss : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
          rw [heq, Finset.sdiff_self] at ht_mem; exact Finset.notMem_empty _ ht_mem⟩
        exact Finset.card_lt_card hss
      have hrec := ih (insert tStar T') (steps + 1)
        (work + (T \ T').card * (T'.card + 1) * c) hsub' (by omega)
      refine ⟨hrec.1, (Finset.subset_insert tStar T').trans hrec.2.1, ?_, hrec.2.2.2.1, ?_⟩
      · have := hrec.2.2.1; omega
      · have hprod : (T \ T').card * (T'.card + 1) ≤ T.card ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hcard_le (by omega)
        have hmul : (T \ T').card * (T'.card + 1) * c ≤ T.card ^ 2 * c :=
          Nat.mul_le_mul_right c hprod
        have hle_sel : (insert tStar T').card ≤ (aitsLoop f T ω c k (insert tStar T')
            (steps + 1) (work + (T \ T').card * (T'.card + 1) * c)).selected.card :=
          Finset.card_le_card hrec.2.1
        have hwork := hrec.2.2.2.2
        have hstep_eq :
            ((aitsLoop f T ω c k (insert tStar T') (steps + 1)
                (work + (T \ T').card * (T'.card + 1) * c)).selected.card - T'.card + 1) =
            ((aitsLoop f T ω c k (insert tStar T') (steps + 1)
                (work + (T \ T').card * (T'.card + 1) * c)).selected.card -
              (insert tStar T').card + 1) + 1 := by omega
        rw [hstep_eq, Nat.add_mul, one_mul]
        omega
    · -- Empty remainder `T \ T' = ∅`: done immediately!
      refine ⟨hsub, Finset.Subset.refl _, rfl, fun t ht => ?_, by dsimp only; omega⟩
      exact absurd ⟨t, ht⟩ hne

/-- `aits f T ω` always returns a subset of the input tag set `T`. -/
theorem aits_subset {τ : Type*} [DecidableEq τ] (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) :
    aits f T ω ⊆ T :=
  (aitsLoop_invariants f T ω 1 (T.card + 1) ∅ 0 0 (Finset.empty_subset _) (by simp)).1

/-- The number of additions made by `aitsRun` equals the cardinality of the selected tag set
`|T'|`. -/
theorem aitsRun_steps_eq_card {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ) :
    (aitsRun f T ω c).steps = (aitsRun f T ω c).selected.card := by
  have h := (aitsLoop_invariants f T ω c (T.card + 1) ∅ 0 0 (Finset.empty_subset _) (by simp)).2.2.1
  simp only [Finset.card_empty, add_zero, zero_add] at h
  exact h

/-- Upon termination of Algorithm 1 (AITS), every unselected tag `t ∈ T \ T'` has marginal gain
strictly below `ω · f(T')`. -/
theorem aitsRun_stopping_condition {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ)
    {t : τ} (ht : t ∈ T \ (aitsRun f T ω c).selected) :
    marginalGain f (aitsRun f T ω c).selected t < ω * f (aitsRun f T ω c).selected :=
  (aitsLoop_invariants f T ω c (T.card + 1) ∅ 0 0 (Finset.empty_subset _) (by simp)).2.2.2.1 t ht

/-- **Algorithm 1 Complexity Bound (`main.tex:376`)**:
the total trajectory-tuple evaluation work of `aitsRun f T ω c` is bounded by
`(|T'| + 1) · |T|² · c`, matching `O(|T'| · |T|² · c)`. -/
theorem aitsRun_work_le {τ : Type*} [DecidableEq τ]
    (f : Finset τ → ℝ) (T : Finset τ) (ω : ℝ) (c : ℕ) :
    (aitsRun f T ω c).work ≤ ((aitsRun f T ω c).selected.card + 1) * T.card ^ 2 * c := by
  have h :=
    (aitsLoop_invariants f T ω c (T.card + 1) ∅ 0 0 (Finset.empty_subset _) (by simp)).2.2.2.2
  simp only [Finset.card_empty, Nat.sub_zero, zero_add] at h
  unfold aitsRun
  simpa [mul_assoc] using h

private theorem submodular_sdiff_le_sum_marginalGain {τ : Type*} [DecidableEq τ]
    {f : Finset τ → ℝ} (hsub : IsSubmodular f) {A B : Finset τ} (hAB : A ⊆ B) :
    f B - f A ≤ ∑ t ∈ B \ A, marginalGain f A t := by
  have haux : ∀ S : Finset τ, Disjoint A S →
      f (A ∪ S) - f A ≤ ∑ t ∈ S, marginalGain f A t := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert x S hx ih =>
      intro hdisj
      have hdisj' : Disjoint A S := hdisj.mono_right (Finset.subset_insert x S)
      have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self x S)
      have h1 := ih hdisj'
      have h2 : f (A ∪ insert x S) - f (A ∪ S) ≤ marginalGain f A x := by
        have hu : (A ∪ S) ∪ insert x A = A ∪ insert x S := by
          ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hi : (A ∪ S) ∩ insert x A = A := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨hy, rfl | hyA⟩
            · rcases hy with hyA | hyS
              · exact absurd hyA hxA
              · exact absurd hyS hx
            · exact hyA
          · intro hyA; exact ⟨Or.inl hyA, Or.inr hyA⟩
        have hsm := hsub (A ∪ S) (insert x A)
        rw [hu, hi] at hsm
        unfold marginalGain
        linarith
      rw [Finset.sum_insert hx]
      linarith
  have h := haux (B \ A) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hAB] at h

/-- **Algorithm 1 Submodular Quality Guarantee**: when `f` is submodular (as proved for
`tagSetInfluence` above), the stopping threshold `ω` guarantees
`f(T) ≤ (1 + ω · |T \ T'|) · f(T')`. -/
theorem aits_submodular_approx_bound {τ : Type*} [DecidableEq τ]
    {f : Finset τ → ℝ} (hsub : IsSubmodular f) (T : Finset τ) (ω : ℝ) :
    f T ≤ (1 + ω * ((T \ aits f T ω).card : ℝ)) * f (aits f T ω) := by
  have hdiff := submodular_sdiff_le_sum_marginalGain hsub (aits_subset f T ω)
  have hsum : ∑ t ∈ T \ aits f T ω, marginalGain f (aits f T ω) t ≤
      ((T \ aits f T ω).card : ℝ) * (ω * f (aits f T ω)) := by
    calc ∑ t ∈ T \ aits f T ω, marginalGain f (aits f T ω) t
        ≤ ∑ _t ∈ T \ aits f T ω, (ω * f (aits f T ω)) :=
          Finset.sum_le_sum fun t ht => le_of_lt (aitsRun_stopping_condition f T ω 1 ht)
      _ = ((T \ aits f T ω).card : ℝ) * (ω * f (aits f T ω)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-! ## Shared Round-Robin Allocation Framework (Algorithms 2, 3, and 4) -/

/-- Budget-to-demand ratio `u_i / σ_i` used to prioritize advertisers in Algorithms 2–4
(`main.tex:394, 447, 505`). -/
noncomputable def budgetDemandRatio {υ σ τ α : Type*}
    (M : TRMOAModel υ σ τ α) (a : α) : ℝ :=
  M.payment a / M.demand a

/-- Sort a list of advertisers in descending order of budget-to-demand ratio `u_i / σ_i`. -/
noncomputable def sortAdvertisersByRatio {υ σ τ α : Type*}
    (M : TRMOAModel υ σ τ α) (advs : List α) : List α :=
  advs.mergeSort fun a₁ a₂ =>
    @decide (budgetDemandRatio M a₂ ≤ budgetDemandRatio M a₁) (Classical.propDecidable _)

/-- `sortAdvertisersByRatio` preserves the exact multiset of advertisers. -/
theorem sortAdvertisersByRatio_perm {υ σ τ α : Type*}
    (M : TRMOAModel υ σ τ α) (advs : List α) :
    (sortAdvertisersByRatio M advs).Perm advs :=
  List.mergeSort_perm advs _

/-- `sortAdvertisersByRatio` preserves `Nodup`. -/
theorem sortAdvertisersByRatio_nodup {υ σ τ α : Type*}
    (M : TRMOAModel υ σ τ α) {advs : List α} (hnd : advs.Nodup) :
    (sortAdvertisersByRatio M advs).Nodup :=
  (sortAdvertisersByRatio_perm M advs).nodup_iff.mpr hnd

/-- `sortAdvertisersByRatio` orders advertisers monotonically in descending `u_i / σ_i`. -/
theorem sortAdvertisersByRatio_pairwise {υ σ τ α : Type*}
    (M : TRMOAModel υ σ τ α) (advs : List α) :
    (sortAdvertisersByRatio M advs).Pairwise
      (fun a₁ a₂ => budgetDemandRatio M a₂ ≤ budgetDemandRatio M a₁) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun a₁ a₂ => decide (budgetDemandRatio M a₂ ≤ budgetDemandRatio M a₁))
    (fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    advs
  exact h.imp fun h => decide_eq_true_eq.mp h

/-- Normalized regret reduction per unit slot cost:
`(R(Z_i) - R(Z_i ∪ {s})) / cost(s)` (`main.tex:409–414, 464–469`). -/
noncomputable def regretGainPerCost {υ σ τ α : Type*} [DecidableEq σ]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ) (a : α) (Z : Finset σ) (s : σ) : ℝ :=
  (M.advRegret a Z - M.advRegret a (insert s Z)) / slotCost s

/-- Per-advertiser state of the round-robin inner loop: per-tag slot allocation `tagAlloc`,
aggregate advertiser slot set `Z`, remaining unassigned slot pool `pool`, round-robin pointer `k`,
and cumulative candidate-slot evaluations `evals`. -/
structure RRAdvState (σ τ : Type*) where
  /-- Per-tag slot allocation `S_{i,t}` for the current advertiser. -/
  tagAlloc : τ → Finset σ
  /-- Aggregate slot set `Z_i = ⋃_t S_{i,t}` for the current advertiser. -/
  advSlots : Finset σ
  /-- Remaining unassigned billboard slot pool `ℬ𝒮`. -/
  remPool : Finset σ
  /-- Current round-robin tag pointer `k`. -/
  ptr : ℕ
  /-- Number of steps (slots assigned to this advertiser so far). -/
  steps : ℕ
  /-- Cumulative slot-evaluation work performed so far. -/
  evals : ℕ

/-- Parameterized round-robin inner `while` loop shared by Algorithms 2, 3, and 4:
given an advertiser `a`, a nonempty refined tag list `tags`, a candidate-subset sampler
`candOf : ℕ → Finset σ → Finset σ → Finset σ` (returning a nonempty subset of `pool` whenever
`pool` is nonempty), and a scoring function `score : Finset σ → σ → ℝ`, repeatedly pick the
maximizing slot in `candOf step Z pool`, assign it to tag `tags[k % tags.length]`, remove it from
`pool`, and advance `k ← (k + 1) % tags.length` until `I(Z) ≥ σ_a` or `pool = ∅`. -/
noncomputable def rrAdvLoop {υ σ τ α : Type*} [DecidableEq σ] [DecidableEq τ]
    (M : TRMOAModel υ σ τ α) (a : α) (tags : List τ)
    (candOf : ℕ → Finset σ → Finset σ → Finset σ)
    (score : Finset σ → σ → ℝ) :
    ℕ → RRAdvState σ τ → RRAdvState σ τ
  | 0, st => st
  | fuel + 1, st =>
    if hcond : tags ≠ [] ∧ M.advInfluence a st.advSlots < M.demand a ∧ st.remPool.Nonempty then
      let cand := candOf st.steps st.advSlots st.remPool
      if hc : cand.Nonempty then
        let sStar := argMaxFinset cand hc (score st.advSlots)
        let tIdx := st.ptr % tags.length
        let t := tags[tIdx]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hcond.1))
        let tagAlloc' : τ → Finset σ := fun t' =>
          if t' = t then insert sStar (st.tagAlloc t') else st.tagAlloc t'
        rrAdvLoop M a tags candOf score fuel
          ⟨tagAlloc', insert sStar st.advSlots, st.remPool.erase sStar,
           (st.ptr + 1) % tags.length, st.steps + 1, st.evals + cand.card⟩
      else
        st
    else
      st

/-- Exact round-robin slot count for tag position `j < m` after `steps` assignments starting at
pointer `0`: `steps / m + (if j < steps % m then 1 else 0)`. -/
def rrCount (m steps j : ℕ) : ℕ :=
  steps / m + if j < steps % m then 1 else 0

private theorem rrCount_succ {m steps j : ℕ} (hm : 0 < m) (hj : j < m) :
    rrCount m (steps + 1) j = rrCount m steps j + if j = steps % m then 1 else 0 := by
  unfold rrCount
  have hmod_lt : steps % m < m := Nat.mod_lt _ hm
  by_cases hwrap : steps % m + 1 = m
  · have hq : (steps + 1) / m = steps / m + 1 := by
      have : steps + 1 = (steps / m + 1) * m := by
        have := Nat.div_add_mod steps m; linarith
      rw [this, Nat.mul_div_cancel _ hm]
    have hr : (steps + 1) % m = 0 := by
      have : steps + 1 = (steps / m + 1) * m := by
        have := Nat.div_add_mod steps m; linarith
      rw [this, Nat.mul_mod_left]
    rw [hq, hr]
    by_cases hjeq : j = steps % m
    · simp [hjeq]
    · simp [hjeq]; omega
  · have hlt : steps % m + 1 < m := by omega
    have hq : (steps + 1) / m = steps / m := by
      have : steps + 1 = m * (steps / m) + (steps % m + 1) := by
        have := Nat.div_add_mod steps m; linarith
      rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hr : (steps + 1) % m = steps % m + 1 := by
      have : steps + 1 = m * (steps / m) + (steps % m + 1) := by
        have := Nat.div_add_mod steps m; linarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hq, hr]
    by_cases hjeq : j = steps % m
    · subst hjeq; simp
    · have : (j < steps % m + 1) ↔ (j < steps % m) := by omega
      simp [hjeq, this]

private theorem rrAdvLoop_invariants {υ σ τ α : Type*} [DecidableEq σ] [DecidableEq τ]
    (M : TRMOAModel υ σ τ α) (a : α) (tags : List τ) (hnd : tags.Nodup)
    (candOf : ℕ → Finset σ → Finset σ → Finset σ)
    (hcand_sub : ∀ step Z pool, pool.Nonempty → candOf step Z pool ⊆ pool)
    (hcand_ne : ∀ step Z pool, pool.Nonempty → (candOf step Z pool).Nonempty)
    (score : Finset σ → σ → ℝ) :
    ∀ (fuel : ℕ) (st : RRAdvState σ τ),
      st.remPool.card ≤ fuel →
      Disjoint st.advSlots st.remPool →
      (∀ t, st.tagAlloc t ⊆ st.advSlots) →
      (tags ≠ [] → st.ptr = st.steps % tags.length) →
      (∀ (j : Fin tags.length), (st.tagAlloc tags[j]).card = rrCount tags.length st.steps j.1) →
      let res := rrAdvLoop M a tags candOf score fuel st
      Disjoint res.advSlots res.remPool ∧
      res.advSlots ∪ res.remPool = st.advSlots ∪ st.remPool ∧
      st.advSlots ⊆ res.advSlots ∧
      res.remPool ⊆ st.remPool ∧
      (∀ t, res.tagAlloc t ⊆ res.advSlots) ∧
      (tags ≠ [] → M.demand a ≤ M.advInfluence a res.advSlots ∨ res.remPool = ∅) ∧
      (∀ (j : Fin tags.length), (res.tagAlloc tags[j]).card = rrCount tags.length res.steps j.1) ∧
      res.evals + res.remPool.card * (res.remPool.card + 1) / 2 ≤
        st.evals + st.remPool.card * (st.remPool.card + 1) / 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hfuel hdisj htag_sub _ hcards
    have hempty : st.remPool = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨hdisj, rfl, Finset.Subset.refl _, Finset.Subset.refl _, htag_sub,
      fun _ => Or.inr hempty, hcards, le_rfl⟩
  | succ k ih =>
    intro st hfuel hdisj htag_sub hptr hcards
    simp only [rrAdvLoop]
    split_ifs with hcond hc
    · set cand := candOf st.steps st.advSlots st.remPool
      set sStar := argMaxFinset cand hc (score st.advSlots)
      have hs_cand : sStar ∈ cand := argMaxFinset_mem cand hc _
      have hs_pool : sStar ∈ st.remPool :=
        hcand_sub st.steps st.advSlots st.remPool hcond.2.2 hs_cand
      have hs_notZ : sStar ∉ st.advSlots := Finset.disjoint_right.mp hdisj hs_pool
      have hcard_cand : cand.card ≤ st.remPool.card :=
        Finset.card_le_card (hcand_sub st.steps st.advSlots st.remPool hcond.2.2)
      have hcard_erase : (st.remPool.erase sStar).card + 1 = st.remPool.card :=
        Finset.card_erase_add_one hs_pool
      have hdisj' : Disjoint (insert sStar st.advSlots) (st.remPool.erase sStar) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hxZ
        · exact (Finset.mem_erase.mp hx2).1 rfl
        · exact Finset.disjoint_left.mp hdisj hxZ (Finset.mem_erase.mp hx2).2
      have hunion' :
          insert sStar st.advSlots ∪ st.remPool.erase sStar = st.advSlots ∪ st.remPool := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = sStar
        · subst hx; simp [hs_pool]
        · simp [hx]
      have htags_pos : 0 < tags.length := List.length_pos_of_ne_nil hcond.1
      have htag_sub' : ∀ t',
          (if t' = tags[st.ptr % tags.length]'(Nat.mod_lt _ htags_pos)
           then insert sStar (st.tagAlloc t') else st.tagAlloc t') ⊆
          insert sStar st.advSlots := fun t' => by
        split_ifs
        · exact Finset.insert_subset_insert sStar (htag_sub t')
        · exact (htag_sub t').trans (Finset.subset_insert sStar st.advSlots)
      have hptr_eq : st.ptr = st.steps % tags.length := hptr hcond.1
      have hptr' : tags ≠ [] → (st.ptr + 1) % tags.length = (st.steps + 1) % tags.length := by
        intro _
        rw [hptr_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hcards' : ∀ j : Fin tags.length,
          (if tags[j] = tags[st.ptr % tags.length]'(Nat.mod_lt _ htags_pos)
           then insert sStar (st.tagAlloc tags[j]) else st.tagAlloc tags[j]).card =
          rrCount tags.length (st.steps + 1) j.1 := by
        intro j
        have hidx_eq : st.ptr % tags.length = st.steps % tags.length := by
          rw [hptr_eq, Nat.mod_mod]
        have htag_iff : tags[j] = tags[st.ptr % tags.length]'(Nat.mod_lt _ htags_pos) ↔
            j.1 = st.steps % tags.length := by
          simp only [Fin.getElem_fin]
          rw [List.Nodup.getElem_inj_iff hnd, hidx_eq]
        rw [rrCount_succ htags_pos j.2]
        by_cases hj : j.1 = st.steps % tags.length
        · have hteq := htag_iff.mpr hj
          have hs_notTag : sStar ∉ st.tagAlloc tags[j] := fun h => hs_notZ (htag_sub _ h)
          rw [ite_eq_left hteq, ite_eq_left hj, Finset.card_insert_of_notMem hs_notTag, hcards j]
        · have htne : tags[j] ≠ tags[st.ptr % tags.length]'(Nat.mod_lt _ htags_pos) :=
            fun h => hj (htag_iff.mp h)
          rw [ite_eq_right htne, ite_eq_right hj, hcards j, add_zero]
      let st' : RRAdvState σ τ :=
        ⟨fun t' => if t' = tags[st.ptr % tags.length]'(Nat.mod_lt _ htags_pos)
            then insert sStar (st.tagAlloc t') else st.tagAlloc t',
          insert sStar st.advSlots, st.remPool.erase sStar,
          (st.ptr + 1) % tags.length, st.steps + 1, st.evals + cand.card⟩
      have hrec := ih st' (by dsimp only [st']; omega) hdisj' htag_sub' hptr' hcards'
      have htri : (st.remPool.erase sStar).card * ((st.remPool.erase sStar).card + 1) / 2 +
          st.remPool.card = st.remPool.card * (st.remPool.card + 1) / 2 := by
        set m := (st.remPool.erase sStar).card
        have hm1 : st.remPool.card = m + 1 := hcard_erase.symm
        rw [hm1]
        have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      refine ⟨hrec.1, hrec.2.1.trans hunion',
        (Finset.subset_insert sStar st.advSlots).trans hrec.2.2.1,
        hrec.2.2.2.1.trans (Finset.erase_subset sStar st.remPool),
        hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
      have hev := hrec.2.2.2.2.2.2.2
      refine le_trans hev ?_
      dsimp only [st']
      omega
    · exact absurd (hcand_ne st.steps st.advSlots st.remPool hcond.2.2) hc
    · refine ⟨hdisj, rfl, Finset.Subset.refl _, Finset.Subset.refl _, htag_sub,
        fun hne => ?_, hcards, le_rfl⟩
      by_cases hlt : M.advInfluence a st.advSlots < M.demand a
      · by_cases hpool : st.remPool.Nonempty
        · exact absurd ⟨hne, hlt, hpool⟩ hcond
        · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hpool)
      · exact Or.inl (not_lt.mp hlt)

/-- Linear-in-`s` evaluation invariant for `rrAdvLoop` when every candidate subset has size at most
`s` (used by Algorithms 3 and 4). -/
private theorem rrAdvLoop_evals_le_sample {υ σ τ α : Type*} [DecidableEq σ] [DecidableEq τ]
    (M : TRMOAModel υ σ τ α) (a : α) (tags : List τ)
    (candOf : ℕ → Finset σ → Finset σ → Finset σ)
    (hcand_sub : ∀ step Z pool, pool.Nonempty → candOf step Z pool ⊆ pool)
    (s : ℕ) (hcand_le : ∀ step Z pool, pool.Nonempty → (candOf step Z pool).card ≤ s)
    (score : Finset σ → σ → ℝ) :
    ∀ (fuel : ℕ) (st : RRAdvState σ τ),
      let res := rrAdvLoop M a tags candOf score fuel st
      res.evals + res.remPool.card * s ≤ st.evals + st.remPool.card * s := by
  intro fuel
  induction fuel with
  | zero => intro st; exact le_rfl
  | succ k ih =>
    intro st
    simp only [rrAdvLoop]
    split_ifs with hcond hc
    · set cand := candOf st.steps st.advSlots st.remPool
      set sStar := argMaxFinset cand hc (score st.advSlots)
      have hs_pool : sStar ∈ st.remPool :=
        hcand_sub st.steps st.advSlots st.remPool hcond.2.2 (argMaxFinset_mem cand hc _)
      have hcard_erase : (st.remPool.erase sStar).card + 1 = st.remPool.card :=
        Finset.card_erase_add_one hs_pool
      have hcs : cand.card ≤ s := hcand_le st.steps st.advSlots st.remPool hcond.2.2
      let tagAlloc' : τ → Finset σ := fun t' =>
        if t' = tags[st.ptr % tags.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hcond.1))
        then insert sStar (st.tagAlloc t') else st.tagAlloc t'
      let st' : RRAdvState σ τ :=
        ⟨tagAlloc', insert sStar st.advSlots, st.remPool.erase sStar,
          (st.ptr + 1) % tags.length, st.steps + 1, st.evals + cand.card⟩
      have hrec := ih st'
      refine le_trans hrec ?_
      dsimp only [st']
      have hmul : st.remPool.card * s = (st.remPool.erase sStar).card * s + s := by
        rw [← hcard_erase, Nat.add_mul, one_mul]
      omega
    · exact le_rfl
    · exact le_rfl

/-- Output bundle of a full multi-advertiser round-robin pass (Algorithms 2 and 3):
per-advertiser-tag allocation `tagAlloc`, aggregate advertiser allocation `alloc`, remaining
unassigned billboard slot pool `remPool`, and cumulative slot evaluations `evals`. -/
structure RRRunResult (σ τ α : Type*) where
  /-- Per-advertiser, per-tag slot sets `S_{i,t}`. -/
  tagAlloc : α → τ → Finset σ
  /-- Aggregate advertiser slot sets `Z_i`. -/
  alloc : α → Finset σ
  /-- Remaining unassigned billboard slots `ℬ𝒮`. -/
  remPool : Finset σ
  /-- Total candidate-slot evaluations performed during the allocation phase. -/
  evals : ℕ

/-- Multi-advertiser outer loop processing a list of advertisers `advs` sequentially from an
initial `(tagAlloc, alloc, pool)` state. -/
noncomputable def rrMultiAdv {υ σ τ α : Type*} [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (refinedTags : α → List τ)
    (candOf : α → ℕ → Finset σ → Finset σ → Finset σ)
    (score : α → Finset σ → σ → ℝ) :
    List α → RRRunResult σ τ α → RRRunResult σ τ α
  | [], st => st
  | a :: rest, st =>
    let initAdv : RRAdvState σ τ := ⟨st.tagAlloc a, st.alloc a, st.remPool, 0, 0, 0⟩
    let outAdv := rrAdvLoop M a (refinedTags a) (candOf a) (score a) st.remPool.card initAdv
    let st' : RRRunResult σ τ α :=
      { tagAlloc := fun a' => if a' = a then outAdv.tagAlloc else st.tagAlloc a'
        alloc := fun a' => if a' = a then outAdv.advSlots else st.alloc a'
        remPool := outAdv.remPool
        evals := st.evals + outAdv.evals }
    rrMultiAdv M refinedTags candOf score rest st'

private theorem rrMultiAdv_invariants {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (candOf : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hcand_sub : ∀ a step Z pool, pool.Nonempty → candOf a step Z pool ⊆ pool)
    (hcand_ne : ∀ a step Z pool, pool.Nonempty → (candOf a step Z pool).Nonempty)
    (score : α → Finset σ → σ → ℝ) :
    ∀ (advs : List α) (st : RRRunResult σ τ α),
      advs.Nodup →
      (∀ a, st.alloc a ⊆ M.slots) →
      st.remPool ⊆ M.slots →
      (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (st.alloc a₁) (st.alloc a₂)) →
      (∀ a, Disjoint (st.alloc a) st.remPool) →
      (∀ a ∈ advs, ∀ t, st.tagAlloc a t = ∅) →
      let res := rrMultiAdv M refinedTags candOf score advs st
      (∀ a, res.alloc a ⊆ M.slots) ∧
      res.remPool ⊆ M.slots ∧
      (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (res.alloc a₁) (res.alloc a₂)) ∧
      (∀ a, Disjoint (res.alloc a) res.remPool) ∧
      (∀ a ∈ advs, ∀ j₁ j₂ : Fin (refinedTags a).length,
        ((res.tagAlloc a (refinedTags a)[j₁]).card : ℤ) -
          ((res.tagAlloc a (refinedTags a)[j₂]).card : ℤ) ≤ 1) ∧
      res.evals + res.remPool.card * (res.remPool.card + 1) / 2 ≤
        st.evals + st.remPool.card * (st.remPool.card + 1) / 2 := by
  intro advs
  induction advs with
  | nil =>
    intro st _ hsub hpool hdisj hdisj_p _
    exact ⟨hsub, hpool, hdisj, hdisj_p, fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | cons a rest ih =>
    intro st hnd hsub hpool hdisj hdisj_p htag_empty
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have htag_a : ∀ t, st.tagAlloc a t = ∅ := htag_empty a List.mem_cons_self
    have hinv_a := rrAdvLoop_invariants M a (refinedTags a) (hndTags a) (candOf a)
      (hcand_sub a) (hcand_ne a) (score a) st.remPool.card
      ⟨st.tagAlloc a, st.alloc a, st.remPool, 0, 0, 0⟩ le_rfl (hdisj_p a)
      (fun t => by dsimp only; rw [htag_a t]; exact Finset.empty_subset _)
      (fun _ => by simp)
      (fun j => by simp [htag_a, rrCount])
    let outAdv := rrAdvLoop M a (refinedTags a) (candOf a) (score a) st.remPool.card
      ⟨st.tagAlloc a, st.alloc a, st.remPool, 0, 0, 0⟩
    let st' : RRRunResult σ τ α :=
      { tagAlloc := fun a' => if a' = a then outAdv.tagAlloc else st.tagAlloc a'
        alloc := fun a' => if a' = a then outAdv.advSlots else st.alloc a'
        remPool := outAdv.remPool
        evals := st.evals + outAdv.evals }
    have hsub_out : outAdv.advSlots ⊆ st.alloc a ∪ st.remPool := by
      rw [← hinv_a.2.1]; exact Finset.subset_union_left
    have hsub' : ∀ a', st'.alloc a' ⊆ M.slots := fun a' => by
      dsimp only [st']
      split_ifs
      · exact hsub_out.trans (Finset.union_subset (hsub a) hpool)
      · exact hsub a'
    have hpool' : st'.remPool ⊆ M.slots := hinv_a.2.2.2.1.trans hpool
    have hdisj' : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (st'.alloc a₁) (st'.alloc a₂) := fun a₁ a₂ hne => by
      dsimp only [st']
      by_cases h1 : a₁ = a
      · subst h1
        rw [ite_eq_left rfl, ite_eq_right hne.symm]
        exact Finset.disjoint_of_subset_left hsub_out
          (Finset.disjoint_union_left.mpr ⟨hdisj a₁ a₂ hne, (hdisj_p a₂).symm⟩)
      · by_cases h2 : a₂ = a
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl]
          exact Finset.disjoint_of_subset_right hsub_out
            (Finset.disjoint_union_right.mpr ⟨hdisj a₁ a₂ hne, hdisj_p a₁⟩)
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact hdisj a₁ a₂ hne
    have hdisj_p' : ∀ a', Disjoint (st'.alloc a') st'.remPool := fun a' => by
      dsimp only [st']
      split_ifs
      · exact hinv_a.1
      · exact (hdisj_p a').mono_right hinv_a.2.2.2.1
    have htag_empty' : ∀ a' ∈ rest, ∀ t, st'.tagAlloc a' t = ∅ := fun a' ha' t => by
      have hne : a' ≠ a := fun heq => ha_not (heq ▸ ha')
      dsimp only [st']; rw [ite_eq_right hne]
      exact htag_empty a' (List.mem_cons_of_mem _ ha') t
    have hrec := ih st' hrest_nd hsub' hpool' hdisj' hdisj_p' htag_empty'
    -- Also show `a`'s `tagAlloc` is untouched by `rrMultiAdv ... rest st'`.
    have hpreserve_a : ∀ (L : List α) (s0 : RRRunResult σ τ α),
        a ∉ L → (rrMultiAdv M refinedTags candOf score L s0).tagAlloc a = s0.tagAlloc a := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons b tl ihl =>
        intro s0 hnot
        have hba : a ≠ b := fun h => hnot (h ▸ List.mem_cons_self)
        have htl : a ∉ tl := fun h => hnot (List.mem_cons_of_mem _ h)
        rw [rrMultiAdv, ihl _ htl]
        simp [hba]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun a' ha' j₁ j₂ => ?_, ?_⟩
    · rcases List.mem_cons.mp ha' with rfl | hrest
      · rw [rrMultiAdv, hpreserve_a rest st' ha_not]
        simp only [st', ↓reduceIte]
        have hc1 := hinv_a.2.2.2.2.2.2.1 j₁
        have hc2 := hinv_a.2.2.2.2.2.2.1 j₂
        dsimp only [outAdv] at hc1 hc2 ⊢
        rw [hc1, hc2]
        unfold rrCount
        split_ifs <;> omega
      · exact hrec.2.2.2.2.1 a' hrest j₁ j₂
    · have hev_a := hinv_a.2.2.2.2.2.2.2
      have hev_r := hrec.2.2.2.2.2
      rw [rrMultiAdv]
      dsimp only [st', outAdv] at hev_a hev_r ⊢
      omega

private theorem rrMultiAdv_invariants_init {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (candOf : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hcand_sub : ∀ a step Z pool, pool.Nonempty → candOf a step Z pool ⊆ pool)
    (hcand_ne : ∀ a step Z pool, pool.Nonempty → (candOf a step Z pool).Nonempty)
    (score : α → Finset σ → σ → ℝ) :
    let res := rrMultiAdv M refinedTags candOf score
      (sortAdvertisersByRatio M advs) ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩
    (∀ a, res.alloc a ⊆ M.slots) ∧
    res.remPool ⊆ M.slots ∧
    (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (res.alloc a₁) (res.alloc a₂)) ∧
    (∀ a, Disjoint (res.alloc a) res.remPool) ∧
    (∀ a ∈ sortAdvertisersByRatio M advs, ∀ j₁ j₂ : Fin (refinedTags a).length,
      ((res.tagAlloc a (refinedTags a)[j₁]).card : ℤ) -
        ((res.tagAlloc a (refinedTags a)[j₂]).card : ℤ) ≤ 1) ∧
    res.evals + res.remPool.card * (res.remPool.card + 1) / 2 ≤
      0 + M.slots.card * (M.slots.card + 1) / 2 :=
  rrMultiAdv_invariants M refinedTags hndTags candOf hcand_sub hcand_ne score
    (sortAdvertisersByRatio M advs) ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩
    (sortAdvertisersByRatio_nodup M hnd)
    (fun _ => Finset.empty_subset _) (Finset.Subset.refl _)
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)
    (fun _ _ _ => rfl)

private theorem rrMultiAdv_evals_le_sample {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (refinedTags : α → List τ)
    (candOf : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hcand_sub : ∀ a step Z pool, pool.Nonempty → candOf a step Z pool ⊆ pool)
    (s : ℕ) (hcand_le : ∀ a step Z pool, pool.Nonempty → (candOf a step Z pool).card ≤ s)
    (score : α → Finset σ → σ → ℝ) :
    ∀ (advs : List α) (st : RRRunResult σ τ α),
      let res := rrMultiAdv M refinedTags candOf score advs st
      res.evals + res.remPool.card * s ≤ st.evals + st.remPool.card * s := by
  intro advs
  induction advs with
  | nil => intro st; exact le_rfl
  | cons a rest ih =>
    intro st
    let outAdv := rrAdvLoop M a (refinedTags a) (candOf a) (score a) st.remPool.card
      ⟨st.tagAlloc a, st.alloc a, st.remPool, 0, 0, 0⟩
    let st' : RRRunResult σ τ α :=
      { tagAlloc := fun a' => if a' = a then outAdv.tagAlloc else st.tagAlloc a'
        alloc := fun a' => if a' = a then outAdv.advSlots else st.alloc a'
        remPool := outAdv.remPool
        evals := st.evals + outAdv.evals }
    have ha := rrAdvLoop_evals_le_sample M a (refinedTags a) (candOf a) (hcand_sub a) s
      (hcand_le a) (score a) st.remPool.card ⟨st.tagAlloc a, st.alloc a, st.remPool, 0, 0, 0⟩
    have hr := ih st'
    rw [rrMultiAdv]
    dsimp only [outAdv, st'] at ha hr ⊢
    omega

/-! ## Section 4.2: Algorithm 2 — Fairness-Aware Round-Robin Greedy (BG) -/

/-- **Algorithm 2 (`Algo:RR-Tag-Greedy`, BG, `main.tex:381–427`)**:
sorts `advs` in descending order of `u_i / σ_i`, refines each advertiser's tag set via AITS
(`refinedTags`), and greedily assigns slots from the full remaining pool `ℬ𝒮` in round-robin
order over `T'_i` maximizing `(R(Z_i) - R(Z_i ∪ {s})) / cost(s)`. -/
noncomputable def roundRobinGreedy {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (refinedTags : α → List τ) : RRRunResult σ τ α :=
  let sorted := sortAdvertisersByRatio M advs
  rrMultiAdv M refinedTags (fun _ _ _ pool => pool)
    (fun a Z s => regretGainPerCost M slotCost a Z s)
    sorted ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩

/-- **Algorithm 2 Disjointness**: `roundRobinGreedy` always returns a pairwise-disjoint allocation
(`IsDisjointAllocation`). -/
theorem roundRobinGreedy_isDisjointAllocation {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup) :
    M.IsDisjointAllocation (roundRobinGreedy M slotCost advs refinedTags).alloc := by
  have hinv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags (fun _ _ _ pool => pool)
    (fun _ _ _ _ _ => Finset.Subset.refl _) (fun _ _ _ _ h => h)
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  exact (TRMOAModel.isDisjointAllocation_iff M _).mpr
    ⟨fun a _ => hinv.1 a, fun a₁ _ a₂ _ hne => hinv.2.2.1 a₁ a₂ hne⟩

/-- **Algorithm 2 Inter-Tag Fairness (`main.tex:379`)**: for every advertiser `a ∈ advs` and any
two refined tags `t₁, t₂ ∈ T'_a`, the numbers of billboard slots assigned to `t₁` and `t₂` differ
by at most `1`. -/
theorem roundRobinGreedy_tag_fairness {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    {a : α} (ha : a ∈ advs) (j₁ j₂ : Fin (refinedTags a).length) :
    (((roundRobinGreedy M slotCost advs refinedTags).tagAlloc a (refinedTags a)[j₁]).card : ℤ) -
      (((roundRobinGreedy M slotCost advs refinedTags).tagAlloc a (refinedTags a)[j₂]).card : ℤ) ≤
      1 := by
  have hinv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags (fun _ _ _ pool => pool)
    (fun _ _ _ _ _ => Finset.Subset.refl _) (fun _ _ _ _ h => h)
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  exact hinv.2.2.2.2.1 a ((sortAdvertisersByRatio_perm M advs).mem_iff.mpr ha) j₁ j₂

/-- **Algorithm 2 Evaluation Complexity Bound (`main.tex:430`)**: the allocation phase of
`roundRobinGreedy` performs at most `|ℬ𝒮| · (|ℬ𝒮| + 1) / 2 ≤ |ℬ𝒮|²` slot evaluations, matching
`O(|ℬ𝒮|²)`. -/
theorem roundRobinGreedy_evals_le {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup) :
    (roundRobinGreedy M slotCost advs refinedTags).evals ≤ M.slots.card * (M.slots.card + 1) / 2 ∧
      (roundRobinGreedy M slotCost advs refinedTags).evals ≤ M.slots.card ^ 2 := by
  have hinv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags (fun _ _ _ pool => pool)
    (fun _ _ _ _ _ => Finset.Subset.refl _) (fun _ _ _ _ h => h)
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  have h1 : (roundRobinGreedy M slotCost advs refinedTags).evals ≤
      M.slots.card * (M.slots.card + 1) / 2 := by
    have hev := hinv.2.2.2.2.2
    unfold roundRobinGreedy
    dsimp only at hev ⊢
    omega
  have h2 : M.slots.card * (M.slots.card + 1) / 2 ≤ M.slots.card ^ 2 := by
    rw [sq]
    have : M.slots.card * (M.slots.card + 1) ≤ 2 * (M.slots.card * M.slots.card) := by
      cases M.slots.card with
      | zero => simp
      | succ m => nlinarith
    omega
  exact ⟨h1, le_trans h1 h2⟩

/-! ## Section 4.3: Algorithm 3 — Fairness-Aware Randomized Round-Robin Greedy (RG) -/

/-- Stochastic greedy sample-size formula `(m / k) * log (1 / ε)` (`main.tex:433`). -/
noncomputable def stochasticGreedySampleSize (m k ε : ℝ) : ℝ :=
  (m / k) * Real.log (1 / ε)

/-- Positivity of the stochastic greedy sample size for `m > 0`, `k > 0`, `0 < ε < 1`. -/
theorem stochasticGreedySampleSize_pos {m k ε : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < stochasticGreedySampleSize m k ε := by
  unfold stochasticGreedySampleSize
  have hdiv : 0 < m / k := div_pos hm hk
  have h1 : 1 < 1 / ε := (one_lt_div hε0).mpr hε1
  exact mul_pos hdiv (Real.log_pos h1)

/-- **Algorithm 3 (`Algo:RR-Randomized-Greedy`, RG, `main.tex:434–482`)**:
identical round-robin greedy framework to Algorithm 2, parameterized by a sampling schedule
`sample : α → ℕ → Finset σ → Finset σ → Finset σ` returning a nonempty sampled subset `ℬ𝒮' ⊆ ℬ𝒮`
of size at most `s`, plus optional initial state `(initTagAlloc, initAlloc, initPool)` (enabling
its reuse in Algorithm 4 Line 536 to allocate remaining unassigned slots `ℬ𝒮''`). -/
noncomputable def randomizedRoundRobinGreedyFrom {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (refinedTags : α → List τ)
    (sample : α → ℕ → Finset σ → Finset σ → Finset σ)
    (init : RRRunResult σ τ α) : RRRunResult σ τ α :=
  let sorted := sortAdvertisersByRatio M advs
  rrMultiAdv M refinedTags sample (fun a Z s => regretGainPerCost M slotCost a Z s) sorted init

/-- Standard invocation of Algorithm 3 (RG) starting from empty allocations and the full pool
`M.slots`. -/
noncomputable def randomizedRoundRobinGreedy {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (refinedTags : α → List τ)
    (sample : α → ℕ → Finset σ → Finset σ → Finset σ) : RRRunResult σ τ α :=
  randomizedRoundRobinGreedyFrom M slotCost advs refinedTags sample
    ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩

/-- **Algorithm 3 Disjointness**: `randomizedRoundRobinGreedy` returns a pairwise-disjoint
allocation disjoint from its returned remaining slot pool `remPool`. -/
theorem randomizedRoundRobinGreedy_isDisjointAllocation {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (sample : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsub : ∀ a step Z pool, pool.Nonempty → sample a step Z pool ⊆ pool)
    (hne : ∀ a step Z pool, pool.Nonempty → (sample a step Z pool).Nonempty) :
    let res := randomizedRoundRobinGreedy M slotCost advs refinedTags sample
    M.IsDisjointAllocation res.alloc ∧
      res.remPool ⊆ M.slots ∧
      ∀ a, Disjoint (res.alloc a) res.remPool := by
  have hinv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags sample hsub hne
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  exact ⟨(TRMOAModel.isDisjointAllocation_iff M _).mpr
      ⟨fun a _ => hinv.1 a, fun a₁ _ a₂ _ hne => hinv.2.2.1 a₁ a₂ hne⟩,
    hinv.2.1, hinv.2.2.2.1⟩

/-- **Algorithm 3 Inter-Tag Fairness**: for every advertiser `a ∈ advs` and any two refined tags
`t₁, t₂ ∈ T'_a`, `|S_{a,t₁}| - |S_{a,t₂}| ≤ 1`. -/
theorem randomizedRoundRobinGreedy_tag_fairness {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (sample : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsub : ∀ a step Z pool, pool.Nonempty → sample a step Z pool ⊆ pool)
    (hne : ∀ a step Z pool, pool.Nonempty → (sample a step Z pool).Nonempty)
    {a : α} (ha : a ∈ advs) (j₁ j₂ : Fin (refinedTags a).length) :
    (((randomizedRoundRobinGreedy M slotCost advs refinedTags sample).tagAlloc
        a (refinedTags a)[j₁]).card : ℤ) -
      (((randomizedRoundRobinGreedy M slotCost advs refinedTags sample).tagAlloc
        a (refinedTags a)[j₂]).card : ℤ) ≤ 1 := by
  have hinv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags sample hsub hne
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  exact hinv.2.2.2.2.1 a ((sortAdvertisersByRatio_perm M advs).mem_iff.mpr ha) j₁ j₂

/-- **Algorithm 3 Evaluation Complexity Bound (`main.tex:485`)**: when every sampled subset has
size at most `s`, the total allocation-phase evaluation count of `randomizedRoundRobinGreedy` is
at most `|ℬ𝒮| · s`, matching `O(|ℬ𝒮| · s)`. -/
theorem randomizedRoundRobinGreedy_evals_le {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (refinedTags : α → List τ)
    (sample : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsub : ∀ a step Z pool, pool.Nonempty → sample a step Z pool ⊆ pool)
    (s : ℕ) (hle : ∀ a step Z pool, pool.Nonempty → (sample a step Z pool).card ≤ s) :
    (randomizedRoundRobinGreedy M slotCost advs refinedTags sample).evals ≤ M.slots.card * s := by
  have h := rrMultiAdv_evals_le_sample M refinedTags sample hsub s hle
    (fun a Z s => regretGainPerCost M slotCost a Z s)
    (sortAdvertisersByRatio M advs) ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩
  unfold randomizedRoundRobinGreedy randomizedRoundRobinGreedyFrom
  dsimp only at h ⊢
  omega

/-! ## Section 4.4: Algorithm 4 — Randomized Local Search (RLS) -/

/-- One randomized round-robin construction pass inside Algorithm 4 (`Algo:RLS`, lines 508–529),
picking a single slot `pick a step pool ∈ pool` at each step (`|cand| = 1`). -/
noncomputable def rlsRandomPass {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (refinedTags : α → List τ)
    (pick : α → ℕ → Finset σ → σ) : RRRunResult σ τ α :=
  let sorted := sortAdvertisersByRatio M advs
  rrMultiAdv M refinedTags (fun a step _ pool => {pick a step pool}) (fun _ _ _ => 0)
    sorted ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩

/-- State tracked across the `N` iterations of Algorithm 4 (`Algo:RLS`): incumbent best result
`best` (holding `(S^best, ℬ𝒮'')`) and cumulative slot-step work `totalSteps`. -/
structure RLSState (σ τ α : Type*) where
  /-- Current incumbent best allocation and its remaining unassigned pool `ℬ𝒮''`. -/
  best : RRRunResult σ τ α
  /-- Cumulative slot-evaluation work across the initial RG pass and all iterations so far. -/
  totalWork : ℕ

/-- The `N`-iteration incumbent-tracking loop of Algorithm 4 (`Algo:RLS`, lines 507–534):
starting from `init` (the output of RG), run `N` randomized round-robin passes using schedule
`picks : ℕ → α → ℕ → Finset σ → σ`, replacing `(S^best, ℬ𝒮'')` whenever a candidate achieves
strictly smaller total regret `M.totalRegret`. -/
noncomputable def rlsLoop {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (refinedTags : α → List τ)
    (picks : ℕ → α → ℕ → Finset σ → σ) :
    ℕ → RLSState σ τ α → RLSState σ τ α
  | 0, st => st
  | iter + 1, st =>
    let stPrev := rlsLoop M advs refinedTags picks iter st
    let cand := rlsRandomPass M advs refinedTags (picks iter)
    let best' := if M.totalRegret cand.alloc < M.totalRegret stPrev.best.alloc
      then cand else stPrev.best
    ⟨best', stPrev.totalWork + cand.evals⟩

/-- **Algorithm 4 (`Algo:RLS`, `main.tex:490–539`)**:
constructs an initial solution via RG (`sampleInit`), performs `N` randomized local search
iterations keeping the lowest-regret incumbent `(S^best, ℬ𝒮'')`, and if `ℬ𝒮'' ≠ ∅` runs a final
RG completion pass (`sampleFinal`) on the remaining unassigned slots `ℬ𝒮''` from `S^best`. -/
noncomputable def randomizedLocalSearch {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (refinedTags : α → List τ)
    (sampleInit : α → ℕ → Finset σ → Finset σ → Finset σ)
    (picks : ℕ → α → ℕ → Finset σ → σ)
    (sampleFinal : α → ℕ → Finset σ → Finset σ → Finset σ)
    (N : ℕ) : RLSState σ τ α :=
  let initRG := randomizedRoundRobinGreedy M slotCost advs refinedTags sampleInit
  let afterLoop := rlsLoop M advs refinedTags picks N ⟨initRG, initRG.evals⟩
  if afterLoop.best.remPool.Nonempty then
    let completed := randomizedRoundRobinGreedyFrom M slotCost advs refinedTags sampleFinal
      ⟨fun _ _ => ∅, afterLoop.best.alloc, afterLoop.best.remPool, 0⟩
    ⟨completed, afterLoop.totalWork + completed.evals⟩
  else
    afterLoop

/-- **Algorithm 4 Monotone Improvement Over Initial RG Solution**: after `N` iterations of
`rlsLoop`, the incumbent total regret never exceeds the initial RG solution's regret. -/
theorem rlsLoop_regret_le_init {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (refinedTags : α → List τ)
    (picks : ℕ → α → ℕ → Finset σ → σ) (N : ℕ) (st : RLSState σ τ α) :
    M.totalRegret (rlsLoop M advs refinedTags picks N st).best.alloc ≤
      M.totalRegret st.best.alloc := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [rlsLoop]
    split_ifs with hlt
    · exact le_trans (le_of_lt hlt) ih
    · exact ih

/-- **Algorithm 4 Best-Across-All-Iterations Guarantee (`main.tex:488`)**: for every iteration
`j < N`, the incumbent returned by `rlsLoop` has total regret at most that of iteration `j`. -/
theorem rlsLoop_regret_le_iter {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (refinedTags : α → List τ)
    (picks : ℕ → α → ℕ → Finset σ → σ) (N : ℕ) (st : RLSState σ τ α)
    {j : ℕ} (hj : j < N) :
    M.totalRegret (rlsLoop M advs refinedTags picks N st).best.alloc ≤
      M.totalRegret (rlsRandomPass M advs refinedTags (picks j)).alloc := by
  induction N with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [rlsLoop]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · split_ifs with himp
      · exact le_trans (le_of_lt himp) (ih hlt)
      · exact ih hlt
    · split_ifs with himp
      · exact le_rfl
      · exact not_lt.mp himp

private theorem rlsLoop_disjoint_and_work {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (picks : ℕ → α → ℕ → Finset σ → σ)
    (hpicks : ∀ iter a step pool, pool.Nonempty → picks iter a step pool ∈ pool)
    (N : ℕ) (st : RLSState σ τ α)
    (hsub : ∀ a, st.best.alloc a ⊆ M.slots)
    (hpool : st.best.remPool ⊆ M.slots)
    (hdisj : ∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (st.best.alloc a₁) (st.best.alloc a₂))
    (hdisj_p : ∀ a, Disjoint (st.best.alloc a) st.best.remPool) :
    let res := rlsLoop M advs refinedTags picks N st
    (∀ a, res.best.alloc a ⊆ M.slots) ∧
    res.best.remPool ⊆ M.slots ∧
    (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (res.best.alloc a₁) (res.best.alloc a₂)) ∧
    (∀ a, Disjoint (res.best.alloc a) res.best.remPool) ∧
    res.totalWork ≤ st.totalWork + N * M.slots.card := by
  induction N with
  | zero => exact ⟨hsub, hpool, hdisj, hdisj_p, by simp [rlsLoop]⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hpass_inv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags
      (fun a step _ pool => {picks k a step pool})
      (fun a step _ pool hp => Finset.singleton_subset_iff.mpr (hpicks k a step pool hp))
      (fun _ _ _ _ _ => Finset.singleton_nonempty _)
      (fun _ _ _ => 0)
    have hpass_evals : (rlsRandomPass M advs refinedTags (picks k)).evals ≤ M.slots.card := by
      have h := rrMultiAdv_evals_le_sample M refinedTags
        (fun a step _ pool => {picks k a step pool})
        (fun a step _ pool hp => Finset.singleton_subset_iff.mpr (hpicks k a step pool hp))
        1 (fun _ _ _ _ _ => by simp) (fun _ _ _ => 0)
        (sortAdvertisersByRatio M advs) ⟨fun _ _ => ∅, fun _ => ∅, M.slots, 0⟩
      unfold rlsRandomPass
      dsimp only at h ⊢
      omega
    simp only [rlsLoop]
    split_ifs
    · refine ⟨hpass_inv.1, hpass_inv.2.1, hpass_inv.2.2.1, hpass_inv.2.2.2.1, ?_⟩
      rw [Nat.succ_mul]; omega
    · refine ⟨h1, h2, h3, h4, ?_⟩
      rw [Nat.succ_mul]; omega

/-- **Algorithm 4 Disjointness**: `randomizedLocalSearch` always returns a pairwise-disjoint
allocation (`IsDisjointAllocation`), including after the optional final RG completion pass on
`ℬ𝒮''`. -/
theorem randomizedLocalSearch_isDisjointAllocation {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (sampleInit : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsubInit : ∀ a step Z pool, pool.Nonempty → sampleInit a step Z pool ⊆ pool)
    (hneInit : ∀ a step Z pool, pool.Nonempty → (sampleInit a step Z pool).Nonempty)
    (picks : ℕ → α → ℕ → Finset σ → σ)
    (hpicks : ∀ iter a step pool, pool.Nonempty → picks iter a step pool ∈ pool)
    (sampleFinal : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsubFinal : ∀ a step Z pool, pool.Nonempty → sampleFinal a step Z pool ⊆ pool)
    (hneFinal : ∀ a step Z pool, pool.Nonempty → (sampleFinal a step Z pool).Nonempty)
    (N : ℕ) :
    M.IsDisjointAllocation
      (randomizedLocalSearch M slotCost advs refinedTags
        sampleInit picks sampleFinal N).best.alloc := by
  let initRG := randomizedRoundRobinGreedy M slotCost advs refinedTags sampleInit
  let afterLoop := rlsLoop M advs refinedTags picks N ⟨initRG, initRG.evals⟩
  have hinit := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags
    sampleInit hsubInit hneInit
    (fun a Z s => regretGainPerCost M slotCost a Z s)
  have hloop := rlsLoop_disjoint_and_work M advs hnd refinedTags hndTags picks hpicks N
    ⟨initRG, initRG.evals⟩ hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2.1
  unfold randomizedLocalSearch
  dsimp only
  split_ifs
  · have hfin := rrMultiAdv_invariants M refinedTags hndTags sampleFinal hsubFinal hneFinal
      (fun a Z s => regretGainPerCost M slotCost a Z s)
      (sortAdvertisersByRatio M advs)
      ⟨fun _ _ => ∅, afterLoop.best.alloc, afterLoop.best.remPool, 0⟩
      (sortAdvertisersByRatio_nodup M hnd)
      hloop.1 hloop.2.1 hloop.2.2.1 hloop.2.2.2.1 (fun _ _ _ => rfl)
    exact (TRMOAModel.isDisjointAllocation_iff M _).mpr
      ⟨fun a _ => hfin.1 a, fun a₁ _ a₂ _ hne => hfin.2.2.1 a₁ a₂ hne⟩
  · exact (TRMOAModel.isDisjointAllocation_iff M _).mpr
      ⟨fun a _ => hloop.1 a, fun a₁ _ a₂ _ hne => hloop.2.2.1 a₁ a₂ hne⟩

/-- **Algorithm 4 Slot-Work Complexity Bound (`main.tex:542`)**:
the cumulative slot-evaluation work of `randomizedLocalSearch` (initial RG pass + `N` randomized
round-robin passes + optional final RG completion pass) is bounded by
`2 · |ℬ𝒮| · s + N · |ℬ𝒮|`, matching the `O(|ℬ𝒮| · s + N · |ℬ𝒮|)` slot-allocation term in
`main.tex:542`. -/
theorem randomizedLocalSearch_work_le {υ σ τ α : Type*}
    [DecidableEq σ] [DecidableEq τ] [DecidableEq α]
    (M : TRMOAModel υ σ τ α) (slotCost : σ → ℝ)
    (advs : List α) (hnd : advs.Nodup)
    (refinedTags : α → List τ) (hndTags : ∀ a, (refinedTags a).Nodup)
    (s : ℕ)
    (sampleInit : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsubInit : ∀ a step Z pool, pool.Nonempty → sampleInit a step Z pool ⊆ pool)
    (hneInit : ∀ a step Z pool, pool.Nonempty → (sampleInit a step Z pool).Nonempty)
    (hleInit : ∀ a step Z pool, pool.Nonempty → (sampleInit a step Z pool).card ≤ s)
    (picks : ℕ → α → ℕ → Finset σ → σ)
    (hpicks : ∀ iter a step pool, pool.Nonempty → picks iter a step pool ∈ pool)
    (sampleFinal : α → ℕ → Finset σ → Finset σ → Finset σ)
    (hsubFinal : ∀ a step Z pool, pool.Nonempty → sampleFinal a step Z pool ⊆ pool)
    (hleFinal : ∀ a step Z pool, pool.Nonempty → (sampleFinal a step Z pool).card ≤ s)
    (N : ℕ) :
    (randomizedLocalSearch M slotCost advs refinedTags sampleInit picks sampleFinal N).totalWork ≤
      2 * (M.slots.card * s) + N * M.slots.card := by
  let initRG := randomizedRoundRobinGreedy M slotCost advs refinedTags sampleInit
  let afterLoop := rlsLoop M advs refinedTags picks N ⟨initRG, initRG.evals⟩
  have hinit_ev := randomizedRoundRobinGreedy_evals_le M slotCost advs refinedTags sampleInit
    hsubInit s hleInit
  have hinit_inv := rrMultiAdv_invariants_init M advs hnd refinedTags hndTags
    sampleInit hsubInit hneInit (fun a Z s => regretGainPerCost M slotCost a Z s)
  have hloop := rlsLoop_disjoint_and_work M advs hnd refinedTags hndTags picks hpicks N
    ⟨initRG, initRG.evals⟩ hinit_inv.1 hinit_inv.2.1 hinit_inv.2.2.1 hinit_inv.2.2.2.1
  unfold randomizedLocalSearch
  dsimp only
  split_ifs
  · have hfin_ev := rrMultiAdv_evals_le_sample M refinedTags sampleFinal hsubFinal s hleFinal
      (fun a Z s => regretGainPerCost M slotCost a Z s)
      (sortAdvertisersByRatio M advs)
      ⟨fun _ _ => ∅, afterLoop.best.alloc, afterLoop.best.remPool, 0⟩
    have hpool_le : afterLoop.best.remPool.card ≤ M.slots.card := Finset.card_le_card hloop.2.1
    have hmul_le : afterLoop.best.remPool.card * s ≤ M.slots.card * s :=
      Nat.mul_le_mul_right s hpool_le
    have hlw := hloop.2.2.2.2
    unfold randomizedRoundRobinGreedyFrom
    dsimp only [afterLoop, initRG] at hfin_ev hlw hmul_le ⊢
    omega
  · have hlw := hloop.2.2.2.2
    dsimp only [afterLoop, initRG] at hlw ⊢
    omega

/-! ## Section 5.2: Experimental Parameter Relations (`main.tex:585–598`) -/

/-- Total influence demand `σ^d = ∑_{a ∈ A} σ_a` (Section 5.2, `main.tex:586`). -/
def totalDemand {α : Type*} (A : Finset α) (demand : α → ℝ) : ℝ :=
  ∑ a ∈ A, demand a

/-- Total influence supply `σ^s = ∑_{b ∈ BS} σ(b)` (Section 5.2, `main.tex:586`). -/
def totalSupply {σ : Type*} (BS : Finset σ) (slotSupply : σ → ℝ) : ℝ :=
  ∑ b ∈ BS, slotSupply b

/-- Demand-supply ratio `α = σ^d / σ^s` (Section 5.2, `main.tex:586`). -/
noncomputable def demandSupplyRatio {α σ : Type*}
    (A : Finset α) (demand : α → ℝ) (BS : Finset σ) (slotSupply : σ → ℝ) : ℝ :=
  totalDemand A demand / totalSupply BS slotSupply

/-- Average individual demand ratio `β = (σ^d / |A|) / σ^s` (Section 5.2, `main.tex:588`). -/
noncomputable def avgIndivDemandRatio {α σ : Type*}
    (A : Finset α) (demand : α → ℝ) (BS : Finset σ) (slotSupply : σ → ℝ) : ℝ :=
  (totalDemand A demand / (A.card : ℝ)) / totalSupply BS slotSupply

/-- Exact identity relating `α` and `β` in Section 5.2 (`main.tex:586–588`): `β = α / |A|`. -/
theorem avgIndivDemandRatio_eq_alpha_div_card {α σ : Type*}
    (A : Finset α) (demand : α → ℝ) (BS : Finset σ) (slotSupply : σ → ℝ) :
    avgIndivDemandRatio A demand BS slotSupply =
      demandSupplyRatio A demand BS slotSupply / (A.card : ℝ) := by
  unfold avgIndivDemandRatio demandSupplyRatio
  rw [div_div, div_div, mul_comm]

/-! ## Non-Vacuity Witness on Example 1 (`example1Model (1 / 2)`) -/

/-- Non-vacuity witness: running Algorithm 2 (`roundRobinGreedy`) on `example1Model (1 / 2)`
produces a valid pairwise-disjoint allocation on 5 slots and 3 advertisers using at most `15`
slot evaluations. -/
theorem example1_roundRobinGreedy_witness :
    let res := roundRobinGreedy (example1Model (1 / 2)) (fun s => (example1SlotWeight s : ℝ))
      ([0, 1, 2] : List (Fin 3)) (fun _ => [()])
    (example1Model (1 / 2)).IsDisjointAllocation res.alloc ∧ res.evals ≤ 15 := by
  have hnd : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hndT : ∀ _ : Fin 3, ([()] : List Unit).Nodup := fun _ => List.nodup_singleton ()
  refine ⟨roundRobinGreedy_isDisjointAllocation _ _ _ hnd _ hndT, ?_⟩
  have hev := (roundRobinGreedy_evals_le (example1Model (1 / 2))
    (fun s => (example1SlotWeight s : ℝ)) [0, 1, 2] hnd (fun _ => [()]) hndT).1
  rw [example1Model_slots_card] at hev
  exact hev

end Papers.arxiv_2603_06405

