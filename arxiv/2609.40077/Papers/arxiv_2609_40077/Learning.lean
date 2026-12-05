module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_40077.RegretCalibration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Single-Switch Pilot-and-Commit Learning for Online Matching in Growing Trees

This module formalizes Section 6.2 of Gałązka and Wdowicka, *Robust and Learned Online Matching in
Growing Trees* (`arXiv:2609.40077v1`), building on `RegretCalibration` and `LeafEstimation`:

1. **Conditional expectation and the oracle pilot bound**: `condExpect`, the tower law
   `expect_condExpect`, and `optOn_le_div_two_add_expect_optContValue`.
2. **Passive pilot-and-commit policies**: `pilotCommitPolicy`, `canonicalPilotCommitPolicy`, and
   the computable rational bisection policy `bisectPilotCommitPolicy`, together with post-switch
   continuation equivalence and unknown-parameter finite-sample regret bounds.
3. **Balanced $O(n^{2/3})$ pilot schedule**: `pilotCommitRegretBound`, `pilotSize`, finite-sample
   worst-case mixture regret bounds, and `Asymptotics.IsBigO` $O(n^{2/3})$ guarantees directly on
   `worstCaseMixtureRegret`.

## Main declarations

* `Papers.arxiv_2609_40077.condExpect`, `Papers.arxiv_2609_40077.expect_condExpect`,
  `Papers.arxiv_2609_40077.optOn_le_div_two_add_expect_optContValue`: conditional expectation,
  tower law, and oracle pilot truncation bound.
* `Papers.arxiv_2609_40077.pilotCommitPolicy`,
  `Papers.arxiv_2609_40077.canonicalPilotCommitPolicy`,
  `Papers.arxiv_2609_40077.bisectPilotCommitPolicy`: single-switch passive pilot-and-commit
  online matching policies `A_{k, \eta}`.
* `Papers.arxiv_2609_40077.expectedMatchingCard_pilotCommitPolicy`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_pilotCommitPolicy_le`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_canonicalPilotCommitPolicy_le`,
  `Papers.arxiv_2609_40077.optOn_sub_expectedMatchingCard_bisectPilotCommitPolicy_le`:
  post-switch continuation identity and finite-sample unknown-parameter regret guarantees.
* `Papers.arxiv_2609_40077.pilotCommitRegretBound`, `Papers.arxiv_2609_40077.pilotSize`,
  `Papers.arxiv_2609_40077.worstCaseMixtureRegret_bisectPilotCommitPolicy_pilotSize_le`,
  `Papers.arxiv_2609_40077.isBigO_worstCaseMixtureRegret_bisectPilotCommitPolicy`,
  `Papers.arxiv_2609_40077.isBigO_worstCaseMixtureRegret_canonicalPilotCommitPolicy`,
  `Papers.arxiv_2609_40077.isBigO_pilotCommitRegretBound_pilotSize`: balanced pilot schedule
  and $O(n^{2/3})$ worst-case mixture regret theorems.

## Source correspondence

* `\label{sec:learning}` (Section 6.2): `pilotCommitPolicy`, `canonicalPilotCommitPolicy`,
  `bisectPilotCommitPolicy`, `policyContValue_pilotCommitPolicy_of_le`,
  `expectedMatchingCard_pilotCommitPolicy`.
* `\label{thm:learning}` (Theorem 6.3), `\label{eq:learning-regret}`:
  `optOn_sub_expectedMatchingCard_pilotCommitPolicy_le`,
  `optOn_sub_expectedMatchingCard_canonicalPilotCommitPolicy_le`,
  `optOn_sub_expectedMatchingCard_bisectPilotCommitPolicy_le`, `pilotSize`,
  `pilotCommitRegretBound_pilotSize_le`,
  `worstCaseMixtureRegret_bisectPilotCommitPolicy_pilotSize_le`,
  `isBigO_worstCaseMixtureRegret_bisectPilotCommitPolicy`,
  `isBigO_worstCaseMixtureRegret_canonicalPilotCommitPolicy`,
  `isBigO_pilotCommitRegretBound_pilotSize`.
* `\label{eq:pilot-oracle}`: `optOn_le_div_two_add_expect_optContValue`,
  `optOn_mixtureLaw_le_div_two_add_expect_optContValue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Conditional expectation from an intermediate time and the oracle pilot bound -/

/-- Conditional expectation `\mathbb{E}_P[f(T_k) \mid T_t = h]` of a time-`k` observable
`f : TreeHistory k → ℝ` given a history `h : TreeHistory t`. -/
noncomputable def condExpect (P : GrowthLaw) (k : ℕ) (f : TreeHistory k → ℝ) :
    ∀ (t : ℕ), TreeHistory t → ℝ
  | t, h =>
    if t < k then
      ∑ v : Fin t, P.parentProb t h v * condExpect P k f (t + 1) (extendHistory h v)
    else if hkt : k ≤ t then
      f (truncateHistory k hkt h)
    else 0
termination_by t => k - t

/-- At time `t = k`, `condExpect P k f k` coincides with `f`. -/
@[simp]
theorem condExpect_self (P : GrowthLaw) (k : ℕ) (f : TreeHistory k → ℝ) (h : TreeHistory k) :
    condExpect P k f k h = f h := by
  rw [condExpect]
  simp

/-- For `t < k`, `condExpect P k f t h` unfolds to the one-step conditional expectation of
`condExpect P k f (t + 1)`. -/
theorem condExpect_of_lt (P : GrowthLaw) {k t : ℕ} (htk : t < k) (f : TreeHistory k → ℝ)
    (h : TreeHistory t) :
    condExpect P k f t h =
      ∑ v : Fin t, P.parentProb t h v * condExpect P k f (t + 1) (extendHistory h v) := by
  conv_lhs => rw [condExpect]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot htk).elim)

/-- Tower law for `condExpect`: for `2 ≤ t ≤ k`, the unconditional expectation of
`condExpect P k f t` equals `P.expect f`. -/
theorem expect_condExpect (P : GrowthLaw) {k t : ℕ} (ht2 : 2 ≤ t) (htk : t ≤ k)
    (f : TreeHistory k → ℝ) :
    P.expect (condExpect P k f t) = P.expect f := by
  rcases eq_or_lt_of_le htk with hEq | hlt
  · subst hEq
    have hfun : condExpect P t f t = f := funext (condExpect_self P t f)
    rw [hfun]
  · have hfun : condExpect P k f t =
        fun h : TreeHistory t ↦
          ∑ v : Fin t, P.parentProb t h v * condExpect P k f (t + 1) (extendHistory h v) :=
      funext (condExpect_of_lt P hlt f)
    rw [hfun, ← expect_succ ht2 P (condExpect P k f (t + 1))]
    exact expect_condExpect P (Nat.le_succ_of_le ht2) (Nat.succ_le_of_lt hlt) f
termination_by k - t

/-- At the initial time `t = 2` (for `2 ≤ k`), evaluating `condExpect P k f 2` at `initHistory`
recovers the unconditional expectation `P.expect f`. -/
theorem condExpect_two_initHistory (P : GrowthLaw) {k : ℕ} (hk2 : 2 ≤ k)
    (f : TreeHistory k → ℝ) :
    condExpect P k f 2 initHistory = P.expect f := by
  rw [← expect_two P (condExpect P k f 2), expect_condExpect P le_rfl hk2 f]

/-- Rejecting an arrival when all current vertices are unmatched leaves all vertices at time
`t + 1` unmatched. -/
@[simp]
theorem rejectUnmatched_univ (t : ℕ) :
    rejectUnmatched (Finset.univ : Finset (Fin t)) = Finset.univ := by
  ext x
  simp only [rejectUnmatched_def, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
    Fin.castSuccEmb_apply, true_and, iff_true]
  exact Fin.lastCases (Or.inl rfl) (fun u ↦ Or.inr ⟨u, rfl⟩) x

/-- Rejecting an arrival increases the number of unmatched vertices by `1`. -/
@[simp]
theorem card_rejectUnmatched {t : ℕ} (U : Finset (Fin t)) :
    (rejectUnmatched U).card = U.card + 1 := by
  rw [rejectUnmatched_def, Finset.card_insert_of_notMem (notMem_map_castSuccEmb_last U),
    Finset.card_map]

/-- Accepting an arrival attached to `v ∈ U` decreases the number of unmatched vertices by `1`. -/
theorem card_acceptUnmatched_add_one {t : ℕ} {U : Finset (Fin t)} {v : Fin t} (hv : v ∈ U) :
    (acceptUnmatched U v).card + 1 = U.card := by
  rw [acceptUnmatched_def, Finset.card_map, Finset.card_erase_add_one hv]

/-- Backward dynamic-programming pilot truncation inequality: at any time `2 ≤ t ≤ k ≤ n`, if a
trajectory has accumulated `m` matched edges and currently has unmatched set `U : Finset (Fin t)`
satisfying `2 * m + U.card = t`, then `m + optContValue P n t h U` is at most
`\lfloor k / 2 \rfloor` plus the conditional expectation of `optContValue P n k · Finset.univ`. -/
theorem add_optContValue_le_div_two_add_condExpect (P : GrowthLaw) {n k t : ℕ}
    (ht2 : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (m : ℕ) (h : TreeHistory t)
    (U : Finset (Fin t)) (hinv : 2 * m + U.card = t) :
    (m : ℝ) + optContValue P n t h U ≤
      ((k / 2 : ℕ) : ℝ) +
        condExpect P k (fun hk : TreeHistory k ↦ optContValue P n k hk Finset.univ) t h := by
  rcases eq_or_lt_of_le htk with rfl | hlt
  · rw [condExpect_self]
    have hm : m ≤ t / 2 := by omega
    have hm_real : (m : ℝ) ≤ ((t / 2 : ℕ) : ℝ) := by exact_mod_cast hm
    have hmono : optContValue P n t h U ≤ optContValue P n t h Finset.univ :=
      optContValue_mono_unmatched P n ht2 h (Finset.subset_univ U)
    linarith
  · have htn : t < n := lt_of_lt_of_le hlt hkn
    rw [optContValue_of_lt P htn, condExpect_of_lt P hlt]
    have hrewrite_lhs :
        (m : ℝ) +
          ∑ v : Fin t, P.parentProb t h v *
            (if v ∈ U then
              max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
                (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
            else
              optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U)) =
        ∑ v : Fin t, P.parentProb t h v *
          ((m : ℝ) +
            if v ∈ U then
              max (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
                (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U))
            else
              optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_parentProb ht2 h, one_mul]
    have hrewrite_rhs :
        ((k / 2 : ℕ) : ℝ) +
          ∑ v : Fin t, P.parentProb t h v *
            condExpect P k (fun hk : TreeHistory k ↦ optContValue P n k hk Finset.univ)
              (t + 1) (extendHistory h v) =
        ∑ v : Fin t, P.parentProb t h v *
          (((k / 2 : ℕ) : ℝ) +
            condExpect P k (fun hk : TreeHistory k ↦ optContValue P n k hk Finset.univ)
              (t + 1) (extendHistory h v)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_parentProb ht2 h, one_mul]
    rw [hrewrite_lhs, hrewrite_rhs]
    refine Finset.sum_le_sum (fun v _ ↦
      mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg ht2 h v))
    have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
    have htk' : t + 1 ≤ k := Nat.succ_le_of_lt hlt
    have hrej_inv : 2 * m + (rejectUnmatched U).card = t + 1 := by
      rw [card_rejectUnmatched]; omega
    have hrej := add_optContValue_le_div_two_add_condExpect P ht2' htk' hkn m
      (extendHistory h v) (rejectUnmatched U) hrej_inv
    split_ifs with hv
    · have hcard_acc := card_acceptUnmatched_add_one hv
      have hacc_inv : 2 * (m + 1) + (acceptUnmatched U v).card = t + 1 := by omega
      have hacc := add_optContValue_le_div_two_add_condExpect P ht2' htk' hkn (m + 1)
        (extendHistory h v) (acceptUnmatched U v) hacc_inv
      push_cast at hacc
      rcases le_total
        (1 + optContValue P n (t + 1) (extendHistory h v) (acceptUnmatched U v))
        (optContValue P n (t + 1) (extendHistory h v) (rejectUnmatched U)) with hle | hle
      · rw [max_eq_right hle]; exact hrej
      · rw [max_eq_left hle]; linarith
    · exact hrej
termination_by k - t

/-- Oracle pilot-phase bound under an arbitrary growth law `P`: for `2 ≤ k ≤ n`,
`\mathrm{OPT}_{\mathrm{on}}(P) \le \lfloor k / 2 \rfloor +
\mathbb{E}_P V_k^P(T_k, [k])`. -/
theorem optOn_le_div_two_add_expect_optContValue (P : GrowthLaw) {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    optOn P n ≤
      ((k / 2 : ℕ) : ℝ) +
        P.expect (fun h : TreeHistory k ↦ optContValue P n k h Finset.univ) := by
  rw [optOn_eq_optInitValue', optInitValue_def P (le_trans hk2 hkn),
    ← condExpect_two_initHistory P hk2]
  have hacc := add_optContValue_le_div_two_add_condExpect P le_rfl hk2 hkn
    1 initHistory ∅ (by simp)
  have hrej := add_optContValue_le_div_two_add_condExpect P le_rfl hk2 hkn 0 initHistory
    Finset.univ (by simp)
  push_cast at hacc hrej
  rw [zero_add] at hrej
  exact max_le hacc hrej

/-- Oracle pilot-phase bound in the uniform--preferential attachment mixture family `P_θ`: for
`2 ≤ k ≤ n` and `θ ∈ [0, 1]`,
`\mathrm{OPT}_{\mathrm{on}}(P_\theta) \le \lfloor k / 2 \rfloor +
\mathbb{E}_\theta V_k^\theta(T_k, [k])`. -/
theorem optOn_mixtureLaw_le_div_two_add_expect_optContValue {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n ≤
      ((k / 2 : ℕ) : ℝ) +
        (mixtureLaw θ hθ0 hθ1).expect
          (fun h : TreeHistory k ↦ optContValue (mixtureLaw θ hθ0 hθ1) n k h Finset.univ) :=
  optOn_le_div_two_add_expect_optContValue (mixtureLaw θ hθ0 hθ1) hk2 hkn

/-! ### 2. The pilot-and-commit policy and unknown-parameter regret guarantee -/

/-- The single-switch passive pilot-and-commit policy `A_{k, \eta}` on horizon `n` with pilot
horizon `k` and parameter estimator `θhat : TreeHistory k → ℝ` taking values in `[0, 1]`. It
rejects the seed edge and all arrivals prior to time `k`, extracts the pilot history
`h_k = truncateHistory k hkt h` at times `t ≥ k`, and commits to the degree-threshold policy for
`mixtureForecast n (θhat h_k)` on all subsequent arrivals. -/
noncomputable def pilotCommitPolicy (n k : ℕ) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1) : OnlinePolicy where
  seedProb := 0
  seedProb_nonneg := le_rfl
  seedProb_le_one := zero_le_one
  acceptProb t h U v :=
    if hkt : k ≤ t then
      let hk := truncateHistory k hkt h
      (thresholdPolicy (mixtureForecast n (θhat hk) (hθhat0 hk) (hθhat1 hk))).acceptProb t h U v
    else 0
  acceptProb_nonneg t h U v := by
    by_cases hkt : k ≤ t
    · simp only [hkt, ↓reduceDIte]
      exact (thresholdPolicy _).acceptProb_nonneg t h U v
    · simp [hkt]
  acceptProb_le_one t h U v := by
    by_cases hkt : k ≤ t
    · simp only [hkt, ↓reduceDIte]
      exact (thresholdPolicy _).acceptProb_le_one t h U v
    · simp [hkt]

/-- The pilot-and-commit policy rejects the initial seed edge (`seedProb = 0`). -/
@[simp]
theorem pilotCommitPolicy_seedProb (n k : ℕ) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1) :
    (pilotCommitPolicy n k θhat hθhat0 hθhat1).seedProb = 0 := by
  unfold pilotCommitPolicy; rfl

/-- During the passive pilot phase (`t < k`), `pilotCommitPolicy` rejects every arrival. -/
@[simp]
theorem pilotCommitPolicy_acceptProb_of_lt (n k : ℕ) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    {t : ℕ} (htk : t < k) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (pilotCommitPolicy n k θhat hθhat0 hθhat1).acceptProb t h U v = 0 := by
  unfold pilotCommitPolicy
  simp only [not_le_of_gt htk, ↓reduceDIte]

/-- After the pilot phase (`k ≤ t`), `pilotCommitPolicy` applies the threshold policy for the
constant mixture forecast determined by the pilot estimate `θhat (truncateHistory k hkt h)`. -/
theorem pilotCommitPolicy_acceptProb_of_le (n k : ℕ) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    {t : ℕ} (hkt : k ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    (pilotCommitPolicy n k θhat hθhat0 hθhat1).acceptProb t h U v =
      (thresholdPolicy
        (mixtureForecast n (θhat (truncateHistory k hkt h))
          (hθhat0 (truncateHistory k hkt h))
          (hθhat1 (truncateHistory k hkt h)))).acceptProb t h U v := by
  unfold pilotCommitPolicy; simp only [hkt, ↓reduceDIte]

/-- Canonical specialization of `pilotCommitPolicy` using the exact clipped inverse leaf-count
estimator `\widetilde{\theta}_k(L_k)` from time `k`. -/
noncomputable def canonicalPilotCommitPolicy (n k : ℕ) : OnlinePolicy :=
  pilotCommitPolicy n k (fun h : TreeHistory k ↦ clippedLeafEstimator k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ))

/-- Definitional expansion of `canonicalPilotCommitPolicy`. -/
theorem canonicalPilotCommitPolicy_def (n k : ℕ) :
    canonicalPilotCommitPolicy n k =
      pilotCommitPolicy n k (fun h : TreeHistory k ↦ clippedLeafEstimator k (leafCount h : ℝ))
        (fun h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
        (fun h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ)) := by
  unfold canonicalPilotCommitPolicy; rfl

/-- Computable rational bisection specialization of `pilotCommitPolicy` using
`bisectLeafEstimator k (leafCount h : ℚ) η` at time `k`. -/
noncomputable def bisectPilotCommitPolicy (n k : ℕ) (η : ℚ) : OnlinePolicy :=
  pilotCommitPolicy n k
    (fun h : TreeHistory k ↦ (bisectLeafEstimator k (leafCount h : ℚ) η : ℝ))
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) η)
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) η)

/-- Definitional expansion of `bisectPilotCommitPolicy`. -/
theorem bisectPilotCommitPolicy_def (n k : ℕ) (η : ℚ) :
    bisectPilotCommitPolicy n k η =
      pilotCommitPolicy n k
        (fun h : TreeHistory k ↦ (bisectLeafEstimator k (leafCount h : ℚ) η : ℝ))
        (fun h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) η)
        (fun h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) η) := by
  unfold bisectPilotCommitPolicy; rfl

/-- From any time `t ≥ k` onward, the continuation value of `pilotCommitPolicy` coincides with the
continuation value of the committed threshold policy for `θhat (truncateHistory k hkt h)`. -/
theorem policyContValue_pilotCommitPolicy_of_le (P : GrowthLaw) (n k : ℕ)
    (θhat : TreeHistory k → ℝ) (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    {t : ℕ} (hkt : k ≤ t) (h : TreeHistory t) (U : Finset (Fin t)) :
    policyContValue P (pilotCommitPolicy n k θhat hθhat0 hθhat1) n t h U =
      policyContValue P
        (thresholdPolicy
          (mixtureForecast n (θhat (truncateHistory k hkt h))
            (hθhat0 (truncateHistory k hkt h))
            (hθhat1 (truncateHistory k hkt h))))
        n t h U := by
  by_cases htn : t < n
  · rw [policyContValue_of_lt P _ htn, policyContValue_of_lt P _ htn]
    refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
    have hkt' : k ≤ t + 1 := Nat.le_succ_of_le hkt
    have htrunc : truncateHistory k hkt' (extendHistory h v) = truncateHistory k hkt h :=
      truncateHistory_extendHistory hkt h v
    have hrej := policyContValue_pilotCommitPolicy_of_le P n k θhat hθhat0 hθhat1 hkt'
      (extendHistory h v) (rejectUnmatched U)
    have hacc := policyContValue_pilotCommitPolicy_of_le P n k θhat hθhat0 hθhat1 hkt'
      (extendHistory h v) (acceptUnmatched U v)
    simp only [htrunc] at hrej hacc
    rw [pilotCommitPolicy_acceptProb_of_le n k θhat hθhat0 hθhat1 hkt h U v, hrej, hacc]
  · simp [le_of_not_gt htn]
termination_by n - t

/-- At the switch time `t = k`, the continuation value of `pilotCommitPolicy` from `(h, U)` equals
the continuation value of the threshold policy for `mixtureForecast n (θhat h)`. -/
theorem policyContValue_pilotCommitPolicy_self (P : GrowthLaw) (n k : ℕ)
    (θhat : TreeHistory k → ℝ) (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    policyContValue P (pilotCommitPolicy n k θhat hθhat0 hθhat1) n k h U =
      policyContValue P
        (thresholdPolicy (mixtureForecast n (θhat h) (hθhat0 h) (hθhat1 h))) n k h U := by
  simpa only [truncateHistory_rfl] using
    policyContValue_pilotCommitPolicy_of_le P n k θhat hθhat0 hθhat1 le_rfl h U

/-- During the passive pilot phase (`t ≤ k ≤ n`), the continuation value of `pilotCommitPolicy`
from `(h, Finset.univ)` equals the conditional expectation `condExpect` of its switch-time
continuation value at time `k` with all vertices unmatched (`Finset.univ`). -/
theorem policyContValue_pilotCommitPolicy_univ_of_le (P : GrowthLaw) {n k t : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1) (h : TreeHistory t) :
    policyContValue P (pilotCommitPolicy n k θhat hθhat0 hθhat1) n t h Finset.univ =
      condExpect P k
        (fun hk : TreeHistory k ↦
          policyContValue P
            (thresholdPolicy (mixtureForecast n (θhat hk) (hθhat0 hk) (hθhat1 hk)))
            n k hk Finset.univ)
        t h := by
  rcases eq_or_lt_of_le htk with rfl | hlt
  · rw [condExpect_self, policyContValue_pilotCommitPolicy_self]
  · have htn : t < n := lt_of_lt_of_le hlt hkn
    rw [policyContValue_of_lt P _ htn, condExpect_of_lt P hlt]
    refine Finset.sum_congr rfl (fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_)
    rw [pilotCommitPolicy_acceptProb_of_lt n k θhat hθhat0 hθhat1 hlt,
      zero_mul, sub_zero, one_mul, zero_add, ite_self, rejectUnmatched_univ]
    exact policyContValue_pilotCommitPolicy_univ_of_le P (Nat.succ_le_of_lt hlt) hkn
      θhat hθhat0 hθhat1 (extendHistory h v)
termination_by k - t

/-- For `2 ≤ k ≤ n`, the expected total matching cardinality of `pilotCommitPolicy` under `P`
equals the expectation over time-`k` pilot histories `h : TreeHistory k` of the continuation value
of the committed threshold policy starting from `(h, Finset.univ)`. -/
theorem expectedMatchingCard_pilotCommitPolicy (P : GrowthLaw) {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1) :
    expectedMatchingCard P (pilotCommitPolicy n k θhat hθhat0 hθhat1) n =
      P.expect (fun h : TreeHistory k ↦
        policyContValue P
          (thresholdPolicy (mixtureForecast n (θhat h) (hθhat0 h) (hθhat1 h)))
          n k h Finset.univ) := by
  rw [expectedMatchingCard_def P _ (le_trans hk2 hkn), pilotCommitPolicy_seedProb, zero_mul,
    sub_zero, one_mul, zero_add,
    policyContValue_pilotCommitPolicy_univ_of_le P hk2 hkn θhat hθhat0 hθhat1 initHistory,
    condExpect_two_initHistory P hk2]

/-- Unknown-parameter finite-sample regret guarantee for the pilot-and-commit policy `A_{k, \eta}`
in terms of `estErrorBound k η`: for `4 ≤ k ≤ n`, `η ≥ 0`, `θ ∈ [0, 1]`, and any `[0, 1]`-valued
estimator `θhat` within `η` of `clippedLeafEstimator k (leafCount h : ℝ)`,
`\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_\theta |M_n^{A_{k, \eta}}| \le
\lfloor k / 2 \rfloor + (n - k) \mathrm{estErrorBound}(k, \eta)`. -/
theorem optOn_sub_expectedMatchingCard_pilotCommitPolicy_le_estErrorBound {n k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h, |θhat h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ η) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1)
          (pilotCommitPolicy n k θhat hθhat0 hθhat1) n ≤
      ((k / 2 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) * estErrorBound k η := by
  have hk2 : 2 ≤ k := by omega
  let P := mixtureLaw θ hθ0 hθ1
  have horacle := optOn_mixtureLaw_le_div_two_add_expect_optContValue hk2 hkn θ hθ0 hθ1
  have hpolicy := expectedMatchingCard_pilotCommitPolicy P hk2 hkn θhat hθhat0 hθhat1
  have hdiff :
      optOn P n - expectedMatchingCard P (pilotCommitPolicy n k θhat hθhat0 hθhat1) n ≤
        ((k / 2 : ℕ) : ℝ) +
          P.expect (fun h : TreeHistory k ↦
            optContValue P n k h Finset.univ -
              policyContValue P
                (thresholdPolicy (mixtureForecast n (θhat h) (hθhat0 h) (hθhat1 h)))
                n k h Finset.univ) := by
    rw [expect_sub]; linarith
  have hsuffix :
      P.expect (fun h : TreeHistory k ↦
        optContValue P n k h Finset.univ -
          policyContValue P
            (thresholdPolicy (mixtureForecast n (θhat h) (hθhat0 h) (hθhat1 h)))
            n k h Finset.univ) ≤
      ((n - k : ℕ) : ℝ) * P.expect (fun h : TreeHistory k ↦ |θhat h - θ|) := by
    rw [← expect_const_mul]
    refine expect_mono P (fun h ↦ ?_)
    rw [abs_sub_comm (θhat h) θ]
    exact optContValue_sub_policyContValue_mixture_le hk2 hkn θ (θhat h)
      hθ0 hθ1 (hθhat0 h) (hθhat1 h) h Finset.univ
  have hest := expect_abs_sub_le_estErrorBound hk4 θ hθ0 hθ1 hη θhat hθhat0 hθhat1 happrox
  have hmul : ((n - k : ℕ) : ℝ) * P.expect (fun h : TreeHistory k ↦ |θhat h - θ|) ≤
      ((n - k : ℕ) : ℝ) * estErrorBound k η :=
    mul_le_mul_of_nonneg_left hest (Nat.cast_nonneg _)
  linarith

/-- Unknown-parameter finite-sample regret guarantee for `pilotCommitPolicy` for `4 ≤ k ≤ n`,
`η ≥ 0`, `θ ∈ [0, 1]`, and any `[0, 1]`-valued estimator `θhat` within `η` of
`clippedLeafEstimator k (leafCount h : ℝ)`. -/
theorem optOn_sub_expectedMatchingCard_pilotCommitPolicy_le {n k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h, |θhat h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ η) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1)
          (pilotCommitPolicy n k θhat hθhat0 hθhat1) n ≤
      ((k / 2 : ℕ) : ℝ) +
        ((n - k : ℕ) : ℝ) * min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + η) := by
  rw [← estErrorBound_def]
  exact optOn_sub_expectedMatchingCard_pilotCommitPolicy_le_estErrorBound
    hk4 hkn θ hθ0 hθ1 hη θhat hθhat0 hθhat1 happrox

/-- Unknown-parameter regret guarantee for `canonicalPilotCommitPolicy n k` using the exact
clipped inverse leaf-count estimator with tolerance `η = 0`. -/
theorem optOn_sub_expectedMatchingCard_canonicalPilotCommitPolicy_le {n k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (canonicalPilotCommitPolicy n k) n ≤
      ((k / 2 : ℕ) : ℝ) +
        ((n - k : ℕ) : ℝ) * min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3)) := by
  have h :=
    optOn_sub_expectedMatchingCard_pilotCommitPolicy_le hk4 hkn θ hθ0 hθ1 le_rfl
      (fun h : TreeHistory k ↦ clippedLeafEstimator k (leafCount h : ℝ))
      (fun h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
      (fun h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ))
      (fun _ ↦ by simp)
  simpa only [canonicalPilotCommitPolicy_def, add_zero] using h

/-- Unknown-parameter finite-sample regret guarantee for the computable rational bisection
pilot-and-commit policy `bisectPilotCommitPolicy n k η` for `4 ≤ k ≤ n` and `0 < η`. -/
theorem optOn_sub_expectedMatchingCard_bisectPilotCommitPolicy_le {n k : ℕ}
    (hk4 : 4 ≤ k) (hkn : k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {η : ℚ} (hη : 0 < η) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1) (bisectPilotCommitPolicy n k η) n ≤
      ((k / 2 : ℕ) : ℝ) +
        ((n - k : ℕ) : ℝ) *
          min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + (η : ℝ)) := by
  rw [bisectPilotCommitPolicy_def]
  refine optOn_sub_expectedMatchingCard_pilotCommitPolicy_le hk4 hkn θ hθ0 hθ1
    (by exact_mod_cast le_of_lt hη)
    (fun h : TreeHistory k ↦ (bisectLeafEstimator k (leafCount h : ℚ) η : ℝ))
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) η)
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) η)
    (fun h ↦ ?_)
  have hcast : ((leafCount h : ℚ) : ℝ) = (leafCount h : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact abs_bisectLeafEstimator_sub_clippedLeafEstimator_le hk4 (leafCount h : ℚ) hη

/-! ### 3. The balanced $O(n^{2/3})$ pilot schedule and worst-case mixture regret -/

/-- Explicit finite-sample regret upper bound expression
`\lfloor k / 2 \rfloor + (n - k) \min\{1, \frac{4 \sqrt{k - 2}}{k - 3} + \eta\}` for the
pilot-and-commit policy on horizon `n` with pilot size `k` and numerical tolerance `η`. -/
noncomputable def pilotCommitRegretBound (n k : ℕ) (η : ℝ) : ℝ :=
  ((k / 2 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) * estErrorBound k η

/-- Definitional expansion of `pilotCommitRegretBound`. -/
theorem pilotCommitRegretBound_def (n k : ℕ) (η : ℝ) :
    pilotCommitRegretBound n k η =
      ((k / 2 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) * estErrorBound k η := by
  unfold pilotCommitRegretBound; rfl

/-- For `k ≥ 4` and `η ≥ 0`, `pilotCommitRegretBound n k η` is nonnegative. -/
theorem pilotCommitRegretBound_nonneg (n : ℕ) {k : ℕ} (hk4 : 4 ≤ k) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ pilotCommitRegretBound n k η := by
  rw [pilotCommitRegretBound_def]
  exact add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (estErrorBound_nonneg hk4 hη))

/-- Balanced pilot horizon choice `k(n) = \min\{n, \max\{4, \lceil n^{2/3} \rceil\}\}` balancing
pilot-phase edge loss against post-switch estimation error. -/
noncomputable def pilotSize (n : ℕ) : ℕ :=
  min n (max 4 ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊)

/-- Definitional expansion of `pilotSize`. -/
theorem pilotSize_def (n : ℕ) :
    pilotSize n = min n (max 4 ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) := by
  unfold pilotSize; rfl

/-- For every `n ≥ 4`, the balanced pilot size satisfies `4 ≤ pilotSize n`. -/
theorem four_le_pilotSize {n : ℕ} (hn : 4 ≤ n) : 4 ≤ pilotSize n := by
  rw [pilotSize_def]; exact le_min hn (le_max_left 4 _)

/-- For every `n : ℕ`, the balanced pilot size satisfies `pilotSize n ≤ n`. -/
theorem pilotSize_le (n : ℕ) : pilotSize n ≤ n := by
  rw [pilotSize_def]; exact min_le_left n _

/-- Cube-root decomposition of `(n : ℝ) ^ ((2 : ℝ) / 3)` and `(n : ℝ)`. -/
theorem rpow_one_div_three_sq_and_cube (n : ℕ) :
    ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor <;> [rw [← Real.rpow_natCast, ← Real.rpow_mul hn0];
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]] <;> norm_num

/-- For every `n ≥ 1`, `1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3)` and `(n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ)`. -/
theorem one_le_rpow_two_div_three_and_le {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) ∧ (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
  let r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrc := rpow_one_div_three_sq_and_cube n
  have hr2 : r ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := hrc.1
  have hr3 : r ^ 3 = (n : ℝ) := hrc.2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : 1 ≤ r := by nlinarith
  rw [← hr2, ← hr3]
  constructor <;> nlinarith

/-- For every `n ≥ 4`, `pilotSize n = max 4 ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊`. -/
theorem pilotSize_eq_max {n : ℕ} (hn : 4 ≤ n) :
    pilotSize n = max 4 ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
  rw [pilotSize_def]
  exact min_eq_right (max_le hn
    (Nat.ceil_le.mpr (one_le_rpow_two_div_three_and_le (by omega)).2))

/-- For every `n ≥ 4`, `(n : ℝ) ^ ((2 : ℝ) / 3) ≤ (pilotSize n : ℝ)`. -/
theorem rpow_two_div_three_le_pilotSize {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (pilotSize n : ℝ) := by
  rw [pilotSize_eq_max hn]
  refine le_trans (Nat.le_ceil _) ?_
  exact_mod_cast le_max_right 4 ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊

/-- For every `n ≥ 4`, `(pilotSize n : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3)`. -/
theorem pilotSize_le_four_mul_rpow {n : ℕ} (hn : 4 ≤ n) :
    (pilotSize n : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [pilotSize_eq_max hn, Nat.cast_max, Nat.cast_ofNat]
  have h1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := (one_le_rpow_two_div_three_and_le (by omega)).1
  have hceil : (⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  exact max_le (by linarith) (by linarith)

/-- For every `k ≥ 4`, `4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) ≤ 16 / Real.sqrt (k : ℝ)`. -/
theorem four_mul_sqrt_sub_two_div_sub_three_le {k : ℕ} (hk4 : 4 ≤ k) :
    4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) ≤ 16 / Real.sqrt (k : ℝ) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  rw [div_le_div_iff₀ hk3_pos hsqrt_pos]
  have hsqrt_le : Real.sqrt ((k : ℝ) - 2) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hmul : 4 * Real.sqrt ((k : ℝ) - 2) * Real.sqrt (k : ℝ) ≤
      4 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by nlinarith
  rw [Real.mul_self_sqrt (le_of_lt hk_pos)] at hmul
  linarith

/-- Explicit finite-sample $O(n^{2/3})$ bound on the pilot-and-commit regret bound under the
balanced pilot schedule `k = pilotSize n` and precision `η = 1 / n`: for every `n ≥ 4`,
`pilotCommitRegretBound n (pilotSize n) (1 / (n : ℝ)) ≤ 19 * (n : ℝ) ^ ((2 : ℝ) / 3)`. -/
theorem pilotCommitRegretBound_pilotSize_le {n : ℕ} (hn : 4 ≤ n) :
    pilotCommitRegretBound n (pilotSize n) (1 / (n : ℝ)) ≤ 19 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  let k := pilotSize n
  have hk4 : 4 ≤ k := four_le_pilotSize hn
  have hk_lo : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (k : ℝ) := rpow_two_div_three_le_pilotSize hn
  have hk_hi : (k : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := pilotSize_le_four_mul_rpow hn
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_rpow : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := (one_le_rpow_two_div_three_and_le (by omega)).1
  have hterm1 : ((k / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hdiv : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    linarith
  let r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrc := rpow_one_div_three_sq_and_cube n
  have hr2 : r ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := hrc.1
  have hr3 : r ^ 3 = (n : ℝ) := hrc.2
  have hr_le_sqrt : r ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := lt_of_lt_of_le (by nlinarith) hr_le_sqrt
  have hratio : (n : ℝ) * (16 / Real.sqrt (k : ℝ)) ≤ 16 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [mul_div_assoc', div_le_iff₀ hsqrt_pos, ← hr2, ← hr3]
    have hmul := mul_le_mul_of_nonneg_left hr_le_sqrt
      (by positivity : (0 : ℝ) ≤ 16 * r ^ 2)
    linarith
  have hest : estErrorBound k (1 / (n : ℝ)) ≤ 16 / Real.sqrt (k : ℝ) + 1 / (n : ℝ) := by
    rw [estErrorBound_def]
    exact le_trans (min_le_right _ _) (by linarith [four_mul_sqrt_sub_two_div_sub_three_le hk4])
  have hsub_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hterm2 : ((n - k : ℕ) : ℝ) * estErrorBound k (1 / (n : ℝ)) ≤
      17 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      ((n - k : ℕ) : ℝ) * estErrorBound k (1 / (n : ℝ))
        ≤ (n : ℝ) * estErrorBound k (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsub_le (estErrorBound_nonneg hk4 (by positivity))
      _ ≤ (n : ℝ) * (16 / Real.sqrt (k : ℝ) + 1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hest (by positivity)
      _ = (n : ℝ) * (16 / Real.sqrt (k : ℝ)) + 1 := by
          rw [mul_add, mul_one_div_cancel (by linarith)]
      _ ≤ 17 * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  rw [pilotCommitRegretBound_def]
  linarith

/-- Explicit finite-sample $O(n^{2/3})$ regret guarantee for the pilot-and-commit policy under the
balanced pilot schedule `k = pilotSize n` and precision `η = 1 / n`: for every `n ≥ 4`,
`θ ∈ [0, 1]`, and any `[0, 1]`-valued estimator `θhat` within `1 / n` of
`clippedLeafEstimator (pilotSize n) (leafCount h : ℝ)`, regret is at most `19 n^{2/3}`. -/
theorem optOn_sub_expectedMatchingCard_pilotCommitPolicy_pilotSize_le {n : ℕ} (hn : 4 ≤ n)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θhat : TreeHistory (pilotSize n) → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h,
      |θhat h - clippedLeafEstimator (pilotSize n) (leafCount h : ℝ)| ≤ 1 / (n : ℝ)) :
    optOn (mixtureLaw θ hθ0 hθ1) n -
        expectedMatchingCard (mixtureLaw θ hθ0 hθ1)
          (pilotCommitPolicy n (pilotSize n) θhat hθhat0 hθhat1) n ≤
      19 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
  le_trans
    (optOn_sub_expectedMatchingCard_pilotCommitPolicy_le_estErrorBound
      (four_le_pilotSize hn) (pilotSize_le n) θ hθ0 hθ1 (by positivity)
      θhat hθhat0 hθhat1 happrox)
    (pilotCommitRegretBound_pilotSize_le hn)

/-- Explicit finite-sample $O(n^{2/3})$ bound on `worstCaseMixtureRegret` for the computable
rational bisection pilot-and-commit policy under the balanced schedule `k = pilotSize n` and
tolerance `η = 1 / n`. -/
theorem worstCaseMixtureRegret_bisectPilotCommitPolicy_pilotSize_le {n : ℕ} (hn : 4 ≤ n) :
    worstCaseMixtureRegret n (bisectPilotCommitPolicy n (pilotSize n) (1 / (n : ℚ))) ≤
      19 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine worstCaseMixtureRegret_le (fun θ hθ0 hθ1 ↦ ?_)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hle := optOn_sub_expectedMatchingCard_bisectPilotCommitPolicy_le
    (four_le_pilotSize hn) (pilotSize_le n) θ hθ0 hθ1 (one_div_pos.mpr hn_pos)
  have hcast : ((1 / (n : ℚ) : ℚ) : ℝ) = 1 / (n : ℝ) := by push_cast; rfl
  rw [hcast, ← estErrorBound_def, ← pilotCommitRegretBound_def] at hle
  exact le_trans hle (pilotCommitRegretBound_pilotSize_le hn)

/-- Explicit finite-sample $O(n^{2/3})$ bound on `worstCaseMixtureRegret` for
`canonicalPilotCommitPolicy n (pilotSize n)`. -/
theorem worstCaseMixtureRegret_canonicalPilotCommitPolicy_pilotSize_le {n : ℕ} (hn : 4 ≤ n) :
    worstCaseMixtureRegret n (canonicalPilotCommitPolicy n (pilotSize n)) ≤
      19 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine worstCaseMixtureRegret_le (fun θ hθ0 hθ1 ↦ ?_)
  have hle := optOn_sub_expectedMatchingCard_canonicalPilotCommitPolicy_le
    (four_le_pilotSize hn) (pilotSize_le n) θ hθ0 hθ1
  have hmono :
      min 1 (4 * Real.sqrt ((pilotSize n : ℝ) - 2) / ((pilotSize n : ℝ) - 3)) ≤
        estErrorBound (pilotSize n) (1 / (n : ℝ)) := by
    rw [estErrorBound_def]
    exact min_le_min le_rfl (le_add_of_nonneg_right (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (n - pilotSize n))
  have hbound :
      ((pilotSize n / 2 : ℕ) : ℝ) +
          ((n - pilotSize n : ℕ) : ℝ) * estErrorBound (pilotSize n) (1 / (n : ℝ)) ≤
        19 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← pilotCommitRegretBound_def]; exact pilotCommitRegretBound_pilotSize_le hn
  linarith

/-- Asymptotic $O(n^{2/3})$ worst-case mixture regret rate for the computable rational bisection
pilot-and-commit policy under `k = pilotSize n` and precision `η = 1 / n`. -/
theorem isBigO_worstCaseMixtureRegret_bisectPilotCommitPolicy :
    (fun n : ℕ ↦
        worstCaseMixtureRegret n (bisectPilotCommitPolicy n (pilotSize n) (1 / (n : ℚ))))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 19 (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (worstCaseMixtureRegret_nonneg n _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact worstCaseMixtureRegret_bisectPilotCommitPolicy_pilotSize_le hn

/-- Asymptotic $O(n^{2/3})$ worst-case mixture regret rate for `canonicalPilotCommitPolicy` under
the balanced schedule `k = pilotSize n`. -/
theorem isBigO_worstCaseMixtureRegret_canonicalPilotCommitPolicy :
    (fun n : ℕ ↦ worstCaseMixtureRegret n (canonicalPilotCommitPolicy n (pilotSize n)))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 19 (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (worstCaseMixtureRegret_nonneg n _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact worstCaseMixtureRegret_canonicalPilotCommitPolicy_pilotSize_le hn

/-- Asymptotic $O(n^{2/3})$ rate for the pilot-and-commit regret bound under the balanced schedule
`k(n) = \min\{n, \max\{4, \lceil n^{2/3} \rceil\}\}` and precision `\eta = 1 / n`. -/
theorem isBigO_pilotCommitRegretBound_pilotSize :
    (fun n : ℕ ↦ pilotCommitRegretBound n (pilotSize n) (1 / (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine Asymptotics.IsBigO.of_bound 19 (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  have hnonneg : 0 ≤ pilotCommitRegretBound n (pilotSize n) (1 / (n : ℝ)) :=
    pilotCommitRegretBound_nonneg n (four_le_pilotSize hn) (by positivity)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact pilotCommitRegretBound_pilotSize_le hn

end Papers.arxiv_2609_40077

end
