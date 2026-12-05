module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04946.MatroidRun

/-!
# Deletion Robustness and Approximation Analysis of `ConsistentMatroid` (Section 4)

This module proves the expected deletion-robustness and approximation guarantees for
`ConsistentMatroid` at non-transition times:
* **Claim 4.2** (`cl:U_after_deletions`, `main.tex:590-593`): deletion robustness of the
  cumulative added set `U`.
* **Lemma 4.1** (`lem:deletion_rob_matroid`, `main.tex:581-610`): deletion robustness of the
  maintained solution `ALG_t` relative to `ALG_t^T`.
* **Lemma 4.4** (`lem:approx`, `main.tex:613-637`): `(1/4 - 2ε)`-approximation at every
  non-transition time step.

## Main definitions
* `Papers.arxiv_2606_04946.ancState`
* `Papers.arxiv_2606_04946.prevAncState`

## Main results
* `Papers.arxiv_2606_04946.claim_U_after_deletions`
* `Papers.arxiv_2606_04946.lemma_deletion_robust_matroid`
* `Papers.arxiv_2606_04946.lemma_approx_matroid`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Section 4 & Appendix A).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability

public section

section MatroidApproximation

variable {α : Type*} [DecidableEq α]

/-- Ancestor swap state at robustness level `i` for a target time `t`. -/
@[expose] noncomputable def ancState {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) (t i : ℕ) : SwapState α :=
  (lookupRobustRef S state.robustOut (lastTransBefore P τ i t)).1

theorem ancState_of_lastTransBefore_none {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) {t i : ℕ}
    (h : lastTransBefore P τ i t = none) :
    ancState P τ S state t i = SwapState.empty := by
  simp [ancState, h]

theorem ancState_of_lastTransBefore_some_eq {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) {t i u : ℕ}
    {p : SwapState α × Finset α} (h : lastTransBefore P τ i t = some u)
    (hp : state.robustOut u = some p) :
    ancState P τ S state t i = p.1 := by
  simp [ancState, h, lookupRobustRef_some_eq S state.robustOut hp]

theorem ancState_eq_of_lastTransBefore_eq {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) {t₁ t₂ i₁ i₂ : ℕ}
    (h : lastTransBefore P τ i₁ t₁ = lastTransBefore P τ i₂ t₂) :
    ancState P τ S state t₁ i₁ = ancState P τ S state t₂ i₂ := by
  simp [ancState, h]

theorem ancState_eq_lookup_of_lastTransBefore_eq {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) {t i : ℕ} {t' : Option ℕ}
    (h : lastTransBefore P τ i t = t') :
    ancState P τ S state t i = (lookupRobustRef S state.robustOut t').1 := by
  simp [ancState, h]

/-- Parent ancestor swap state immediately preceding level `i` for target time `t`
(`SwapState.empty` when `i = 0`). -/
@[expose] noncomputable def prevAncState {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (state : MatroidStepState α) (t i : ℕ) : SwapState α :=
  if i = 0 then SwapState.empty else ancState P τ S state t (i - 1)

/-- Single-level deletion robustness at robustness level `i ≤ P.maxLevel` for a fixed
non-transition time `t < n`: the expected surviving weight of elements added at level `i`
is at least `(1 - ε)` times their expected total weight. -/
theorem level_deletion_robust {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) {t i : ℕ} (ht : t < n) (hnt : isNonTrans P τ t)
    (hi : i ≤ P.maxLevel) :
    (1 - ε) * expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st => ∑ x ∈ (ancState P τ S st t i).added \ (prevAncState P τ S st t i).added,
          (ancState P τ S st t i).weight x) ≤
      expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          ∑ x ∈ ((ancState P τ S st t i).added \ (prevAncState P τ S st t i).added) ∩
              S.activeSet t,
            (ancState P τ S st t i).weight x) := by
  have hdist := schedule_last_transition_dist P τ hnt hi
  cases hlast : lastTransBefore P τ i t with
  | none =>
    have hprev_none : ∀ st : MatroidStepState α,
        (ancState P τ S st t i).added \ (prevAncState P τ S st t i).added = ∅ := by
      intro st
      simp only [ancState_of_lastTransBefore_none P τ S st hlast, SwapState.empty_added,
        Finset.empty_sdiff]
    have hfin := support_runMatroidPrefix_finite P τ S M f ε n
    have h0L : expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st => ∑ x ∈ (ancState P τ S st t i).added \ (prevAncState P τ S st t i).added,
          (ancState P τ S st t i).weight x) = 0 := by
      rw [← expectedVal_const hfin 0]
      exact expectedVal_congr hfin (fun st _ => by simp [hprev_none st])
    have h0R : expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          ∑ x ∈ ((ancState P τ S st t i).added \ (prevAncState P τ S st t i).added) ∩
              S.activeSet t,
            (ancState P τ S st t i).weight x) = 0 := by
      rw [← expectedVal_const hfin 0]
      exact expectedVal_congr hfin (fun st _ => by simp [hprev_none st])
    rw [h0L, h0R, mul_zero]
  | some u =>
    rw [hlast] at hdist
    obtain ⟨hut, htu_le⟩ := hdist
    have hu_start : isTransStart P τ i u := ((lastTransBefore_eq_some_iff P τ i t u).mp hlast).2.1
    have hpar_eq : (if i = 0 then none else lastTransBefore P τ (i - 1) t) =
        (if i = 0 then none else lastTransBefore P τ (i - 1) u) := by
      split_ifs with hi0
      · rfl
      · have hanc := lastTransBefore_ancestor_eq P τ hnt (i := i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub, hlast] at hanc
        exact hanc
    have hprev_rewrite : ∀ st : MatroidStepState α,
        prevAncState P τ S st t i =
          (lookupRobustRef S st.robustOut
            (if i = 0 then none else lastTransBefore P τ (i - 1) u)).1 := by
      intro st
      unfold prevAncState ancState
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        have hpar : lastTransBefore P τ (i - 1) t = lastTransBefore P τ (i - 1) u := by
          simpa [hi0] using hpar_eq
        rw [hpar]
    have hdep_le : ∀ st₁ st₂ : MatroidStepState α,
        (∀ w < u + 1, st₁.robustOut w = st₂.robustOut w) →
        ancState P τ S st₁ t i = ancState P τ S st₂ t i ∧
          prevAncState P τ S st₁ t i = prevAncState P τ S st₂ t i := by
      intro st₁ st₂ hrob
      constructor
      · simp only [ancState, hlast]
        exact congrArg Prod.fst (lookupRobustRef_congr S fun w hw => by
          cases hw; exact hrob u (Nat.lt_succ_self u))
      · rw [hprev_rewrite st₁, hprev_rewrite st₂]
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]
          apply congrArg Prod.fst
          apply lookupRobustRef_congr S
          intro w hw
          have hwu : w < u := ((lastTransBefore_eq_some_iff P τ (i - 1) u w).mp hw).1
          exact hrob w (Nat.lt_succ_of_lt hwu)
    have hun : u + 1 ≤ n := by omega
    rw [expectedVal_runMatroidPrefix_congr_tail P τ S M f ε hun _
        (fun st₁ st₂ hr _ => by obtain ⟨h1, h2⟩ := hdep_le st₁ st₂ hr; rw [h1, h2]),
      expectedVal_runMatroidPrefix_congr_tail P τ S M f ε hun _
        (fun st₁ st₂ hr _ => by obtain ⟨h1, h2⟩ := hdep_le st₁ st₂ hr; rw [h1, h2])]
    rw [runMatroidPrefix_succ,
      expectedVal_bind (support_runMatroidPrefix_finite P τ S M f ε u)
        (fun st _ => support_stepMatroid_finite P τ S M f ε u st),
      expectedVal_bind (support_runMatroidPrefix_finite P τ S M f ε u)
        (fun st _ => support_stepMatroid_finite P τ S M f ε u st),
      ← expectedVal_const_mul (support_runMatroidPrefix_finite P τ S M f ε u)]
    apply expectedVal_mono (support_runMatroidPrefix_finite P τ S M f ε u)
    intro prev hprev_supp
    have hinv := runMatroidPrefix_invariant P τ S M f hf hε u hprev_supp
    let t' : Option ℕ := if i = 0 then none else lastTransBefore P τ (i - 1) u
    have ht'_spec : match t' with
        | none => True
        | some w => w < u ∧ ∃ j, isTransStart P τ j w := by
      change match (if i = 0 then none else lastTransBefore P τ (i - 1) u) with
        | none => True | some w => w < u ∧ ∃ j, isTransStart P τ j w
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
      · simp only [hi0, ↓reduceIte]
        cases hpar : lastTransBefore P τ (i - 1) u with
        | none => trivial
        | some w =>
          have hs := (lastTransBefore_eq_some_iff P τ (i - 1) u w).mp hpar
          exact ⟨hs.1, i - 1, hs.2.1⟩
    let ref := lookupRobustRef S prev.robustOut t'
    let cand := S.activeSet u \ (ref.2.2 \ ref.2.1)
    have hstep_eq : stepMatroid P τ S M f ε u prev =
        (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand).map fun p =>
          let B := p.1.sol ∩ S.activeSet u
          let algS := safeChunkedTransition M (prevAlg prev.alg u) B (P.winLen i) 0 ∩
            S.activeSet u
          { robustOut := Function.update prev.robustOut u (some p)
            alg := Function.update prev.alg u algS } :=
      stepMatroid_of_transStart P τ S M f ε hu_start prev
    rw [hstep_eq,
      expectedVal_map (support_robustSwapPMF_finite _ _ _ _ _),
      expectedVal_map (support_robustSwapPMF_finite _ _ _ _ _)]
    have hlu_eq : ∀ p : SwapState α × Finset α,
        lookupRobustRef S (Function.update prev.robustOut u (some p)) t' = ref := by
      intro p
      apply lookupRobustRef_congr S
      intro w hw
      have hwu : w < u := by
        have htmp : match some w with
            | none => True | some w => w < u ∧ ∃ j, isTransStart P τ j w := hw ▸ ht'_spec
        exact htmp.1
      exact Function.update_of_ne (Nat.ne_of_lt hwu) _ _
    obtain ⟨hinv_ref, _, _, _, hdisj_cand⟩ := lookupRobustRef_inv hf hinv le_rfl t' ht'_spec
    have hthresh : 0 < (P.d i : ℝ) / ε := div_pos (by exact_mod_cast P.d_pos i) hε
    let D := S.activeSet u \ S.activeSet t
    have hD_le : (D.card : ℝ) ≤ ε * ((P.d i : ℝ) / ε) := by
      have hcard : D.card ≤ P.d i :=
        le_trans (S.card_activeSet_sdiff_le (le_of_lt hut)) htu_le
      have hcast : (D.card : ℝ) ≤ (P.d i : ℝ) := by exact_mod_cast hcard
      have hne : ε ≠ 0 := ne_of_gt hε
      rwa [mul_div_cancel₀ _ hne]
    have hrob := robustSwapPMF_deletion_robust hf hthresh (le_of_lt hε) D hD_le ref.1 cand
      hinv_ref hdisj_cand
    have hfin_rs := support_robustSwapPMF_finite M f ((P.d i : ℝ) / ε) ref.1 cand
    have hcongrL :
        expectedVal (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand)
          (fun p => ∑ x ∈ (ancState P τ S
              { robustOut := Function.update prev.robustOut u (some p)
                alg := Function.update prev.alg u
                  (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                    (P.winLen i) 0 ∩ S.activeSet u) } t i).added \
              (prevAncState P τ S
                { robustOut := Function.update prev.robustOut u (some p)
                  alg := Function.update prev.alg u
                    (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                      (P.winLen i) 0 ∩ S.activeSet u) } t i).added,
            (ancState P τ S
              { robustOut := Function.update prev.robustOut u (some p)
                alg := Function.update prev.alg u
                  (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                    (P.winLen i) 0 ∩ S.activeSet u) } t i).weight x) =
        expectedVal (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand)
          (fun p => ∑ x ∈ p.1.added \ ref.1.added, p.1.weight x) := by
      apply expectedVal_congr hfin_rs
      intro p _
      rw [hprev_rewrite]
      have hlu : lookupRobustRef S (Function.update prev.robustOut u (some p))
          (if i = 0 then none else lastTransBefore P τ (i - 1) u) = ref := hlu_eq p
      dsimp only [ancState]
      rw [hlu, hlast, lookupRobustRef_some_eq S _ (Function.update_self u (some p) prev.robustOut)]
    have hcongrR :
        expectedVal (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand)
          (fun p => ∑ x ∈ ((ancState P τ S
              { robustOut := Function.update prev.robustOut u (some p)
                alg := Function.update prev.alg u
                  (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                    (P.winLen i) 0 ∩ S.activeSet u) } t i).added \
              (prevAncState P τ S
                { robustOut := Function.update prev.robustOut u (some p)
                  alg := Function.update prev.alg u
                    (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                      (P.winLen i) 0 ∩ S.activeSet u) } t i).added) ∩ S.activeSet t,
            (ancState P τ S
              { robustOut := Function.update prev.robustOut u (some p)
                alg := Function.update prev.alg u
                  (safeChunkedTransition M (prevAlg prev.alg u) (p.1.sol ∩ S.activeSet u)
                    (P.winLen i) 0 ∩ S.activeSet u) } t i).weight x) =
        expectedVal (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand)
          (fun p => ∑ x ∈ (p.1.added \ ref.1.added) \ D, p.1.weight x) := by
      apply expectedVal_congr hfin_rs
      intro p hp
      have hspec := robustSwapPMF_spec hf hthresh hinv_ref hdisj_cand hp
      have hsub_u : p.1.added \ ref.1.added ⊆ S.activeSet u := by
        intro x hx
        have hmem := hspec.2.2.2.2.1 hx
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
      have hset_eq : (p.1.added \ ref.1.added) ∩ S.activeSet t = (p.1.added \ ref.1.added) \ D := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, D]
        constructor
        · rintro ⟨hx, hxt⟩; exact ⟨hx, fun h => h.2 hxt⟩
        · rintro ⟨hx, hnot⟩
          refine ⟨hx, ?_⟩
          by_contra hxt
          exact hnot ⟨hsub_u (Finset.mem_sdiff.mpr hx), hxt⟩
      rw [hprev_rewrite]
      have hlu : lookupRobustRef S (Function.update prev.robustOut u (some p))
          (if i = 0 then none else lastTransBefore P τ (i - 1) u) = ref := hlu_eq p
      dsimp only [ancState]
      rw [hlu, hlast, lookupRobustRef_some_eq S _ (Function.update_self u (some p) prev.robustOut)]
      rw [hset_eq]
    rw [hcongrL, hcongrR]
    exact hrob

/-- Telescoping decomposition of the cumulative added weight and surviving added weight at
ancestor level `k ≤ P.maxLevel` for every realization in the support of `runMatroidPrefix`. -/
private theorem ancState_weight_telescope {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} {ε : ℝ}
    {state : MatroidStepState α} (hinv : MatroidRunInvariant P τ S M f ε n state)
    {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    ∀ k ≤ P.maxLevel,
      (∑ x ∈ (ancState P τ S state t k).added, (ancState P τ S state t k).weight x =
        ∑ i ∈ Finset.range (k + 1),
          ∑ x ∈ (ancState P τ S state t i).added \ (prevAncState P τ S state t i).added,
            (ancState P τ S state t i).weight x) ∧
      (∑ x ∈ (ancState P τ S state t k).added ∩ S.activeSet t,
          (ancState P τ S state t k).weight x =
        ∑ i ∈ Finset.range (k + 1),
          ∑ x ∈ ((ancState P τ S state t i).added \ (prevAncState P τ S state t i).added) ∩
              S.activeSet t,
            (ancState P τ S state t i).weight x) := by
  intro k hk
  induction k with
  | zero =>
    simp [prevAncState]
  | succ k ih =>
    obtain ⟨ih_tot, ih_surv⟩ := ih (Nat.le_of_succ_le hk)
    have hanc := lastTransBefore_ancestor_eq P τ hnt (by omega : k < P.maxLevel)
    have hprev_eq : prevAncState P τ S state t (k + 1) = ancState P τ S state t k := by
      simp [prevAncState]
    cases hlast : lastTransBefore P τ (k + 1) t with
    | none =>
      rw [hlast] at hanc
      constructor
      · rw [Finset.sum_range_succ, ← ih_tot, hprev_eq]
        simp [ancState_of_lastTransBefore_none P τ S state hlast,
          ancState_of_lastTransBefore_none P τ S state hanc]
      · rw [Finset.sum_range_succ, ← ih_surv, hprev_eq]
        simp [ancState_of_lastTransBefore_none P τ S state hlast,
          ancState_of_lastTransBefore_none P τ S state hanc]
    | some u =>
      rw [hlast] at hanc
      have hspec_u := (lastTransBefore_eq_some_iff P τ (k + 1) t u).mp hlast
      obtain ⟨p, hp_eq, _, _, _, _, _, hmon⟩ :=
        hinv.robust_spec u (lt_trans hspec_u.1 ht) (k + 1) hspec_u.2.1
      have hst_cur : ancState P τ S state t (k + 1) = p.1 :=
        ancState_of_lastTransBefore_some_eq P τ S state hlast hp_eq
      have hst_prev : ancState P τ S state t k =
          (lookupRobustRef S state.robustOut (lastTransBefore P τ k u)).1 := by
        simp [ancState, hanc]
      have hmon' : (ancState P τ S state t k).added ⊆ p.1.added ∧
          (∀ x ∈ (ancState P τ S state t k).added,
            p.1.weight x = (ancState P τ S state t k).weight x) := by
        rw [hst_prev]
        simpa using ⟨hmon.1, hmon.2.2.2.1⟩
      set A := (ancState P τ S state t k).added
      have hunion_tot : A ∪ (p.1.added \ A) = p.1.added := Finset.union_sdiff_of_subset hmon'.1
      have hdisj_tot : Disjoint A (p.1.added \ A) := Finset.disjoint_sdiff
      have hunion_surv : (A ∩ S.activeSet t) ∪ ((p.1.added \ A) ∩ S.activeSet t) =
          p.1.added ∩ S.activeSet t := by
        rw [← Finset.union_inter_distrib_right, hunion_tot]
      have hdisj_surv : Disjoint (A ∩ S.activeSet t) ((p.1.added \ A) ∩ S.activeSet t) :=
        hdisj_tot.mono Finset.inter_subset_left Finset.inter_subset_left
      constructor
      · rw [Finset.sum_range_succ, ← ih_tot, hprev_eq, hst_cur]
        conv_lhs => rw [← hunion_tot]
        rw [Finset.sum_union hdisj_tot]
        congr 1
        exact Finset.sum_congr rfl fun x hx => hmon'.2 x hx
      · rw [Finset.sum_range_succ, ← ih_surv, hprev_eq, hst_cur]
        conv_lhs => rw [← hunion_surv]
        rw [Finset.sum_union hdisj_surv]
        congr 1
        exact Finset.sum_congr rfl fun x hx => hmon'.2 x (Finset.mem_inter.mp hx).1

/-- Shared invariant extraction for `lastTransBefore P τ P.maxLevel t` on the support of
`runMatroidPrefix`. -/
private theorem matroid_maxLevel_ref_inv {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : t < n) {st : MatroidStepState α}
    (hst : st ∈ (runMatroidPrefix P τ S M f ε n).support) :
    let ref := lookupRobustRef S st.robustOut (lastTransBefore P τ P.maxLevel t)
    MatroidRunInvariant P τ S M f ε n st ∧
    SwapInvariant M f ref.1 ∧
    Disjoint ref.2.1 ref.1.added ∧
    (∀ x ∈ ref.1.added, ∀ s', t ≤ s' → x ∈ S.activeSet s' → x ∈ ref.2.2) ∧
    ref.2.2 \ ref.2.1 ⊆ ref.1.added ∪ ref.1.rejected ∧
    Disjoint (S.activeSet t \ (ref.2.2 \ ref.2.1)) ref.1.added := by
  have hinv := runMatroidPrefix_invariant P τ S M f hf hε n hst
  have hlt_ref : match lastTransBefore P τ P.maxLevel t with
      | none => True
      | some w => w < t ∧ ∃ j, isTransStart P τ j w := by
    cases h : lastTransBefore P τ P.maxLevel t with
    | none => trivial
    | some w =>
      have hs := (lastTransBefore_eq_some_iff P τ P.maxLevel t w).mp h
      exact ⟨hs.1, P.maxLevel, hs.2.1⟩
  exact ⟨hinv, lookupRobustRef_inv hf hinv (le_of_lt ht) _ hlt_ref⟩

/-- **Claim 4.2** (`cl:U_after_deletions`, `main.tex:590-593`): At any non-transition time `t < n`
under fixed schedule `(P, τ)`, the expected weight of surviving elements `U' = U ∩ X_t` is at least
`(1 - 4ε)` (in fact `(1 - ε)`) times the expected weight of all added elements `U`. -/
theorem claim_U_after_deletions {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    (1 - 4 * ε) * expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ stT.added, stT.weight x) ≤
      expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ stT.added ∩ S.activeSet t, stT.weight x) := by
  set μ := runMatroidPrefix P τ S M f ε n
  have hfin := support_runMatroidPrefix_finite P τ S M f ε n
  have hsplit : ∀ st ∈ μ.support,
      let stT := matroidTempState P τ S M f st.robustOut t
      let anc := ancState P τ S st t P.maxLevel
      (∑ x ∈ stT.added, stT.weight x =
        (∑ i ∈ Finset.range (P.maxLevel + 1),
          ∑ x ∈ (ancState P τ S st t i).added \ (prevAncState P τ S st t i).added,
            (ancState P τ S st t i).weight x) +
        ∑ x ∈ stT.added \ anc.added, stT.weight x) ∧
      (∑ x ∈ stT.added ∩ S.activeSet t, stT.weight x =
        (∑ i ∈ Finset.range (P.maxLevel + 1),
          ∑ x ∈ ((ancState P τ S st t i).added \ (prevAncState P τ S st t i).added) ∩
              S.activeSet t,
            (ancState P τ S st t i).weight x) +
        ∑ x ∈ stT.added \ anc.added, stT.weight x) ∧
      0 ≤ ∑ x ∈ stT.added \ anc.added, stT.weight x ∧
      0 ≤ ∑ x ∈ stT.added, stT.weight x := by
    intro st hst
    obtain ⟨hinv, hinv_ref, _, _, _, hdisj_ref⟩ := matroid_maxLevel_ref_inv hf hε ht hst
    have hspec_nr := nonRobustSwap_spec hf hinv_ref hdisj_ref
    obtain ⟨htel_tot, htel_surv⟩ := ancState_weight_telescope hinv ht hnt P.maxLevel le_rfl
    set stT := matroidTempState P τ S M f st.robustOut t
    set anc := ancState P τ S st t P.maxLevel
    have hsub_add : anc.added ⊆ stT.added := hspec_nr.2.1
    have hsub_B : stT.added \ anc.added ⊆ S.activeSet t :=
      Finset.Subset.trans hspec_nr.2.2.1 Finset.sdiff_subset
    have hB_inter : (stT.added \ anc.added) ∩ S.activeSet t = stT.added \ anc.added :=
      Finset.inter_eq_left.mpr hsub_B
    have hwt_anc : ∀ x ∈ anc.added, stT.weight x = anc.weight x := hspec_nr.2.2.2.2.2.1
    have hunion_tot : anc.added ∪ (stT.added \ anc.added) = stT.added :=
      Finset.union_sdiff_of_subset hsub_add
    have hdisj_tot : Disjoint anc.added (stT.added \ anc.added) := Finset.disjoint_sdiff
    have hunion_surv : (anc.added ∩ S.activeSet t) ∪ ((stT.added \ anc.added) ∩ S.activeSet t) =
        stT.added ∩ S.activeSet t := by
      rw [← Finset.union_inter_distrib_right, hunion_tot]
    have hdisj_surv : Disjoint (anc.added ∩ S.activeSet t)
        ((stT.added \ anc.added) ∩ S.activeSet t) :=
      hdisj_tot.mono Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [← hunion_tot]
      rw [Finset.sum_union hdisj_tot, ← htel_tot]
      congr 1
      exact Finset.sum_congr rfl fun x hx => hwt_anc x hx
    · conv_lhs => rw [← hunion_surv]
      rw [Finset.sum_union hdisj_surv, hB_inter, ← htel_surv]
      congr 1
      exact Finset.sum_congr rfl fun x hx => hwt_anc x (Finset.mem_inter.mp hx).1
    · exact Finset.sum_nonneg fun x hx => hspec_nr.1.weight_nonneg x (Finset.mem_sdiff.mp hx).1
    · exact Finset.sum_nonneg fun x hx => hspec_nr.1.weight_nonneg x hx
  have h1eps :
      (1 - ε) * expectedVal μ
          (fun st =>
            let stT := matroidTempState P τ S M f st.robustOut t
            ∑ x ∈ stT.added, stT.weight x) ≤
        expectedVal μ
          (fun st =>
            let stT := matroidTempState P τ S M f st.robustOut t
            ∑ x ∈ stT.added ∩ S.activeSet t, stT.weight x) := by
    rw [expectedVal_congr hfin (fun st hst => (hsplit st hst).1),
      expectedVal_congr hfin (fun st hst => (hsplit st hst).2.1),
      expectedVal_add hfin, expectedVal_add hfin,
      expectedVal_finset_sum hfin, expectedVal_finset_sum hfin,
      mul_add, Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i hi
      exact level_deletion_robust P τ S M f hf hε ht hnt
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · have hB_nn : 0 ≤ expectedVal μ
          (fun st =>
            let stT := matroidTempState P τ S M f st.robustOut t
            ∑ x ∈ stT.added \ (ancState P τ S st t P.maxLevel).added, stT.weight x) :=
        expectedVal_nonneg hfin fun st hst => (hsplit st hst).2.2.1
      nlinarith
  have htot_nn : 0 ≤ expectedVal μ
      (fun st =>
        let stT := matroidTempState P τ S M f st.robustOut t
        ∑ x ∈ stT.added, stT.weight x) :=
    expectedVal_nonneg hfin fun st hst => (hsplit st hst).2.2.2
  nlinarith

/-- **Lemma 4.1** (`lem:deletion_rob_matroid`, `main.tex:581-610`): At any non-transition time
`t < n` under fixed schedule `(P, τ)`,
`𝔼[w(ALG_t)] ≥ (1 - 8ε) · 𝔼[w(ALG_t^T)]`. -/
theorem lemma_deletion_robust_matroid {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    (1 - 8 * ε) * expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ stT.sol, stT.weight x) ≤
      expectedVal (runMatroidPrefix P τ S M f ε n)
        (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ st.alg t, stT.weight x) := by
  set μ := runMatroidPrefix P τ S M f ε n
  have hfin := support_runMatroidPrefix_finite P τ S M f ε n
  have hU := claim_U_after_deletions P τ S M f hf hε ht hnt
  have hpoint : ∀ st ∈ μ.support,
      let stT := matroidTempState P τ S M f st.robustOut t
      (∑ x ∈ stT.added, stT.weight x =
        (∑ x ∈ stT.sol, stT.weight x) + (∑ x ∈ stT.evicted, stT.weight x)) ∧
      (∑ x ∈ stT.added ∩ S.activeSet t, stT.weight x =
        (∑ x ∈ st.alg t, stT.weight x) + (∑ x ∈ stT.evicted ∩ S.activeSet t, stT.weight x)) ∧
      (∑ x ∈ stT.evicted ∩ S.activeSet t, stT.weight x ≤ ∑ x ∈ stT.evicted, stT.weight x) ∧
      (∑ x ∈ stT.evicted, stT.weight x ≤ ∑ x ∈ stT.sol, stT.weight x) := by
    intro st hst
    obtain ⟨hinv, hinv_ref, _, _, _, hdisj_ref⟩ := matroid_maxLevel_ref_inv hf hε ht hst
    have hspec_nr := nonRobustSwap_spec hf hinv_ref hdisj_ref
    set stT := matroidTempState P τ S M f st.robustOut t
    have halg_eq : st.alg t = stT.sol ∩ S.activeSet t := hinv.alg_nonTrans t ht hnt
    have hunion : stT.sol ∪ stT.evicted = stT.added := hspec_nr.1.sol_union_evicted
    have hdisj : Disjoint stT.sol stT.evicted := hspec_nr.1.disjoint_sol_evicted
    have hunion_inter : (stT.sol ∩ S.activeSet t) ∪ (stT.evicted ∩ S.activeSet t) =
        stT.added ∩ S.activeSet t := by
      rw [← Finset.union_inter_distrib_right, hunion]
    have hdisj_inter : Disjoint (stT.sol ∩ S.activeSet t) (stT.evicted ∩ S.activeSet t) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨?_, ?_, ?_, claim_swapping hspec_nr.1⟩
    · rw [← hunion, Finset.sum_union hdisj]
    · rw [halg_eq, ← hunion_inter, Finset.sum_union hdisj_inter]
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun x hx _ => hspec_nr.1.weight_nonneg x (hspec_nr.1.evicted_subset_added hx)
  rw [expectedVal_congr hfin (fun st hst => (hpoint st hst).1),
    expectedVal_congr hfin (fun st hst => (hpoint st hst).2.1),
    expectedVal_add hfin, expectedVal_add hfin] at hU
  have hK'K : expectedVal μ (fun st =>
      let stT := matroidTempState P τ S M f st.robustOut t
      ∑ x ∈ stT.evicted ∩ S.activeSet t, stT.weight x) ≤
      expectedVal μ (fun st =>
        let stT := matroidTempState P τ S M f st.robustOut t
        ∑ x ∈ stT.evicted, stT.weight x) :=
    expectedVal_mono hfin fun st hst => (hpoint st hst).2.2.1
  have hKI : expectedVal μ (fun st =>
      let stT := matroidTempState P τ S M f st.robustOut t
      ∑ x ∈ stT.evicted, stT.weight x) ≤
      expectedVal μ (fun st =>
        let stT := matroidTempState P τ S M f st.robustOut t
        ∑ x ∈ stT.sol, stT.weight x) :=
    expectedVal_mono hfin fun st hst => (hpoint st hst).2.2.2
  nlinarith

/-- **Lemma 4.4** (`lem:approx`, `main.tex:613-637`): At any non-transition time `t < n` under
fixed schedule `(P, τ)`,
`𝔼[f(ALG_t)] ≥ (1/4 - 2ε) · f(OPT_t)`. -/
theorem lemma_approx_matroid {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    (1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t) ≤
      expectedVal (runMatroidPrefix P τ S M f ε n) (fun st => f (st.alg t)) := by
  set μ := runMatroidPrefix P τ S M f ε n
  have hfin := support_runMatroidPrefix_finite P τ S M f ε n
  by_cases hneg : 1 - 8 * ε ≤ 0
  · have hopt_nn : 0 ≤ matroidOpt M f (S.activeSet t) :=
      matroidOpt_nonneg M (hf.nonneg ∅) (S.activeSet t)
    have hf_nn : 0 ≤ expectedVal μ (fun st => f (st.alg t)) :=
      expectedVal_nonneg hfin fun st _ => hf.nonneg _
    nlinarith
  · have hpos : 0 ≤ 1 - 8 * ε := le_of_not_ge hneg
    obtain ⟨O, hOsub, hOind, hOeq⟩ := exists_matroidOpt_eq M f (S.activeSet t)
    have hpoint : ∀ st ∈ μ.support,
        let stT := matroidTempState P τ S M f st.robustOut t
        (∑ x ∈ st.alg t, stT.weight x ≤ f (st.alg t)) ∧
        (matroidOpt M f (S.activeSet t) ≤ 4 * ∑ x ∈ stT.sol, stT.weight x) := by
      intro st hst
      obtain ⟨hinv, hinv_ref, _, _, hcov_ref, hdisj_ref⟩ := matroid_maxLevel_ref_inv hf hε ht hst
      have hspec_nr := nonRobustSwap_spec hf hinv_ref hdisj_ref
      set stT := matroidTempState P τ S M f st.robustOut t
      have halg_sub : st.alg t ⊆ stT.sol := by
        rw [hinv.alg_nonTrans t ht hnt]
        exact Finset.inter_subset_left
      have hX_cov : S.activeSet t ⊆ stT.added ∪ stT.rejected := by
        intro x hx
        set ref := lookupRobustRef S st.robustOut (lastTransBefore P τ P.maxLevel t)
        by_cases hxr : x ∈ ref.2.2 \ ref.2.1
        · have hp := hcov_ref hxr
          rw [Finset.mem_union] at hp ⊢
          exact hp.elim (fun h => Or.inl (hspec_nr.2.1 h))
            (fun h => Or.inr (hspec_nr.2.2.2.1 h))
        · exact hspec_nr.2.2.2.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
      refine ⟨claim_f_ge_weight hspec_nr.1 halg_sub, ?_⟩
      rw [← hOeq]
      exact claim_four_mul_weight_ge_f hf hspec_nr.1 hOind (Finset.Subset.trans hOsub hX_cov)
    have hf_ge_w : expectedVal μ (fun st =>
        let stT := matroidTempState P τ S M f st.robustOut t
        ∑ x ∈ st.alg t, stT.weight x) ≤
        expectedVal μ (fun st => f (st.alg t)) :=
      expectedVal_mono hfin fun st hst => (hpoint st hst).1
    have hrob := lemma_deletion_robust_matroid P τ S M f hf hε ht hnt
    have hw_ge_opt : matroidOpt M f (S.activeSet t) / 4 ≤
        expectedVal μ (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ stT.sol, stT.weight x) := by
      rw [← expectedVal_const hfin (matroidOpt M f (S.activeSet t) / 4)]
      apply expectedVal_mono hfin
      intro st hst
      linarith [(hpoint st hst).2]
    have hmul : (1 - 8 * ε) * (matroidOpt M f (S.activeSet t) / 4) ≤
        (1 - 8 * ε) * expectedVal μ (fun st =>
          let stT := matroidTempState P τ S M f st.robustOut t
          ∑ x ∈ stT.sol, stT.weight x) :=
      mul_le_mul_of_nonneg_left hw_ge_opt hpos
    linarith

end MatroidApproximation

end

end Papers.arxiv_2606_04946
