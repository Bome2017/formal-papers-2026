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

public import Papers.arxiv_2606_04946.MatroidMain

/-!
# Consistency Analysis and Main Theorem for `ConsistentMatroid` (Section 4)

This module proves:
* **Lemma 4.6** (`lem:consistenty`, `main.tex:639-677`): realization-wise `O((log k) / ε²)`
  consistency across all transition and non-transition steps.
* **Theorem 4.8** (`main.tex:679-690`): full feasibility, `(1/4 - 3ε)` (and verbatim
  `(1/4 - 7ε)`) expected approximation, and `O((log k) / ε²)` consistency for every finite-rank
  matroid, every precision `ε ∈ (0, 1)`, and every dynamic stream.

## Main results
* `Papers.arxiv_2606_04946.lemma_consistency_matroid`
* `Papers.arxiv_2606_04946.consistentMatroid_approx_and_consistent`
* `Papers.arxiv_2606_04946.consistentMatroid_approx_seven_eps`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Section 4).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability
open scoped symmDiff

public section

section MatroidConsistencyAndMain

variable {α : Type*} [DecidableEq α]

/-- Candidate-set cardinality bound for any call at time `s` referencing `t'` at robustness level
`j` (within distance `P.d j`). -/
private theorem cand_card_le_two_div_eps {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {state : MatroidStepState α}
    (hinv : MatroidRunInvariant P τ S M f ε n state)
    {s j : ℕ} (hs : s < n) (t' : Option ℕ)
    (ht' : match t' with
      | none => s < P.d j
      | some u => u < s ∧ isTransStart P τ j u ∧ s - u ≤ P.d j) :
    let ref := lookupRobustRef S state.robustOut t'
    ((S.activeSet s \ (ref.2.2 \ ref.2.1)).card : ℝ) ≤ 2 * (P.d j : ℝ) / ε := by
  have hd_nn : (0 : ℝ) ≤ (P.d j : ℝ) := by positivity
  have hd_le_div : (P.d j : ℝ) ≤ (P.d j : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  cases t' with
  | none =>
    simp only [lookupRobustRef_none, Finset.sdiff_empty]
    have hcard : (S.activeSet s).card ≤ P.d j := le_trans (S.card_activeSet_le s) ht'
    have hcast : ((S.activeSet s).card : ℝ) ≤ (P.d j : ℝ) := by exact_mod_cast hcard
    have htwo : 2 * (P.d j : ℝ) / ε = (P.d j : ℝ) / ε + (P.d j : ℝ) / ε := by ring
    linarith
  | some u =>
    obtain ⟨hus, hju, hsu_le⟩ := ht'
    obtain ⟨p, hp_eq, _, hp_Clt, _, _, _, _⟩ := hinv.robust_spec u (lt_trans hus hs) j hju
    simp only [lookupRobustRef_some_eq S state.robustOut hp_eq]
    have hsub : S.activeSet s \ (S.activeSet u \ p.2) ⊆ (S.activeSet s \ S.activeSet u) ∪ p.2 := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
    have hcard : (S.activeSet s \ (S.activeSet u \ p.2)).card ≤
        (S.activeSet s \ S.activeSet u).card + p.2.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hnew : (S.activeSet s \ S.activeSet u).card ≤ P.d j :=
      le_trans (S.card_sdiff_activeSet_le (le_of_lt hus)) hsu_le
    have hcast1 : ((S.activeSet s \ (S.activeSet u \ p.2)).card : ℝ) ≤
        ((S.activeSet s \ S.activeSet u).card : ℝ) + (p.2.card : ℝ) := by exact_mod_cast hcard
    have hcast2 : ((S.activeSet s \ S.activeSet u).card : ℝ) ≤ (P.d j : ℝ) := by exact_mod_cast hnew
    have htwo : 2 * (P.d j : ℝ) / ε = (P.d j : ℝ) / ε + (P.d j : ℝ) / ε := by ring
    linarith

/-- Geometric sum bound `∑_{j=i}^{maxLevel} d_j ≤ 2 * d_i` for `ScheduleParams.d`. -/
private theorem sum_d_tail_le (P : ScheduleParams) {i : ℕ} (hi : i ≤ P.maxLevel) :
    ∑ j ∈ Finset.Icc i P.maxLevel, P.d j ≤ 2 * P.d i := by
  have hrec : ∀ m : ℕ, m ≤ P.maxLevel →
      ∑ j ∈ Finset.Icc (P.maxLevel - m) P.maxLevel, P.d j ≤ 2 * P.d (P.maxLevel - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
      omega
    | succ m ih =>
      intro hm
      have hsucc : P.maxLevel - (m + 1) + 1 = P.maxLevel - m := by omega
      have hsplit : Finset.Icc (P.maxLevel - (m + 1)) P.maxLevel =
          insert (P.maxLevel - (m + 1)) (Finset.Icc (P.maxLevel - m) P.maxLevel) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : P.maxLevel - (m + 1) ∉ Finset.Icc (P.maxLevel - m) P.maxLevel := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have ih' := ih (by omega)
      have hd2 := P.d_eq_two_mul_succ (i := P.maxLevel - (m + 1)) (by omega)
      rw [hsucc] at hd2
      omega
  have heq : P.maxLevel - (P.maxLevel - i) = i := by omega
  simpa [heq] using hrec (P.maxLevel - i) (Nat.sub_le _ _)

/-- Helper: symmetric-difference distance along the ancestor chain from `matroidTempState` at a
non-transition time `s` up to `ancState` at any level `r ≤ P.maxLevel`. -/
private theorem symmDiff_temp_anc_le {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {state : MatroidStepState α}
    (hinv : MatroidRunInvariant P τ S M f ε n state)
    {s : ℕ} (hs : s < n) (hnt : isNonTrans P τ s) :
    ∀ r ≤ P.maxLevel,
      (((matroidTempState P τ S M f state.robustOut s).sol ∆
          (ancState P τ S state s r).sol).card : ℝ) ≤
        (4 / ε) * ((∑ j ∈ Finset.Icc r P.maxLevel, P.d j : ℕ) : ℝ) := by
  have hstep_nr :
      (((matroidTempState P τ S M f state.robustOut s).sol ∆
          (ancState P τ S state s P.maxLevel).sol).card : ℝ) ≤
        (4 / ε) * (P.d P.maxLevel : ℝ) := by
    have hlt_ref : match lastTransBefore P τ P.maxLevel s with
        | none => True
        | some w => w < s ∧ ∃ j, isTransStart P τ j w := by
      cases h : lastTransBefore P τ P.maxLevel s with
      | none => trivial
      | some w =>
        have hsp := (lastTransBefore_eq_some_iff P τ P.maxLevel s w).mp h
        exact ⟨hsp.1, P.maxLevel, hsp.2.1⟩
    obtain ⟨hinv_ref, _, _, _, hdisj_ref⟩ :=
      lookupRobustRef_inv hf hinv (le_of_lt hs) _ hlt_ref
    have hstab := claim_stability_nonRobustSwap hf hinv_ref hdisj_ref
    have hdist := schedule_last_transition_dist P τ hnt le_rfl
    have hcand := cand_card_le_two_div_eps hε0 hε1 hinv hs (lastTransBefore P τ P.maxLevel s) (by
      cases h : lastTransBefore P τ P.maxLevel s with
      | none => simpa [h] using hdist
      | some w =>
        rw [h] at hdist
        exact ⟨hdist.1, ((lastTransBefore_eq_some_iff P τ P.maxLevel s w).mp h).2.1, hdist.2⟩)
    have hcast : (((matroidTempState P τ S M f state.robustOut s).sol ∆
        (ancState P τ S state s P.maxLevel).sol).card : ℝ) ≤
        2 * ((S.activeSet s \ ((lookupRobustRef S state.robustOut
          (lastTransBefore P τ P.maxLevel s)).2.2 \ (lookupRobustRef S state.robustOut
          (lastTransBefore P τ P.maxLevel s)).2.1)).card : ℝ) := by
      have : ((matroidTempState P τ S M f state.robustOut s).sol ∆
          (ancState P τ S state s P.maxLevel).sol).card ≤
          2 * (S.activeSet s \ ((lookupRobustRef S state.robustOut
            (lastTransBefore P τ P.maxLevel s)).2.2 \ (lookupRobustRef S state.robustOut
            (lastTransBefore P τ P.maxLevel s)).2.1)).card := hstab
      exact_mod_cast this
    have hring : 2 * (2 * (P.d P.maxLevel : ℝ) / ε) = (4 / ε) * (P.d P.maxLevel : ℝ) := by ring
    linarith
  have hrec : ∀ m : ℕ, m ≤ P.maxLevel →
      (((matroidTempState P τ S M f state.robustOut s).sol ∆
          (ancState P τ S state s (P.maxLevel - m)).sol).card : ℝ) ≤
        (4 / ε) * ((∑ j ∈ Finset.Icc (P.maxLevel - m) P.maxLevel, P.d j : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hstep_nr
    | succ m ih =>
      intro hm
      set r := P.maxLevel - (m + 1)
      have hr_lt : r < P.maxLevel := by omega
      have hr_succ : r + 1 = P.maxLevel - m := by omega
      have ih' := ih (by omega)
      rw [← hr_succ] at ih'
      have htri := card_symmDiff_triangle
        (matroidTempState P τ S M f state.robustOut s).sol
        (ancState P τ S state s (r + 1)).sol
        (ancState P τ S state s r).sol
      have htri_r :
          (((matroidTempState P τ S M f state.robustOut s).sol ∆
              (ancState P τ S state s r).sol).card : ℝ) ≤
            (((matroidTempState P τ S M f state.robustOut s).sol ∆
              (ancState P τ S state s (r + 1)).sol).card : ℝ) +
            (((ancState P τ S state s (r + 1)).sol ∆
              (ancState P τ S state s r).sol).card : ℝ) := by
        exact_mod_cast htri
      have hstep_r :
          (((ancState P τ S state s (r + 1)).sol ∆ (ancState P τ S state s r).sol).card : ℝ) ≤
            (4 / ε) * (P.d r : ℝ) := by
        have hanc := lastTransBefore_ancestor_eq P τ hnt hr_lt
        cases hlast : lastTransBefore P τ (r + 1) s with
        | none =>
          rw [hlast] at hanc
          dsimp only at hanc
          simp only [ancState_of_lastTransBefore_none P τ S state hlast,
            ancState_of_lastTransBefore_none P τ S state hanc, symmDiff_self, Finset.bot_eq_empty,
            Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hε0)) (Nat.cast_nonneg _)
        | some u =>
          rw [hlast] at hanc
          have hsp := (lastTransBefore_eq_some_iff P τ (r + 1) s u).mp hlast
          obtain ⟨p, hp_eq, _, _, _, _, _, hmon⟩ :=
            hinv.robust_spec u (lt_trans hsp.1 hs) (r + 1) hsp.2.1
          have hcur : ancState P τ S state s (r + 1) = p.1 :=
            ancState_of_lastTransBefore_some_eq P τ S state hlast hp_eq
          have hpar : ancState P τ S state s r =
              (lookupRobustRef S state.robustOut (lastTransBefore P τ r u)).1 :=
            ancState_eq_lookup_of_lastTransBefore_eq P τ S state hanc
          have hstab_u : (p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ r u)).1.sol).card ≤
              2 * (S.activeSet u \ ((lookupRobustRef S state.robustOut
                (lastTransBefore P τ r u)).2.2 \ (lookupRobustRef S state.robustOut
                (lastTransBefore P τ r u)).2.1)).card := by
            simpa using hmon.2.2.2.2
          have hpdist := schedule_parent_transition_dist P τ hr_lt hsp.2.1
          have hcand := cand_card_le_two_div_eps hε0 hε1 hinv (lt_trans hsp.1 hs)
            (lastTransBefore P τ r u) (by
              cases h : lastTransBefore P τ r u with
              | none => simpa [h] using hpdist
              | some w =>
                rw [h] at hpdist
                exact ⟨hpdist.1, ((lastTransBefore_eq_some_iff P τ r u w).mp h).2.1, hpdist.2⟩)
          rw [hcur, hpar]
          have hcast : ((p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ r u)).1.sol).card : ℝ) ≤
              2 * ((S.activeSet u \ ((lookupRobustRef S state.robustOut
                (lastTransBefore P τ r u)).2.2 \ (lookupRobustRef S state.robustOut
                (lastTransBefore P τ r u)).2.1)).card : ℝ) := by
            exact_mod_cast hstab_u
          have hring : 2 * (2 * (P.d r : ℝ) / ε) = (4 / ε) * (P.d r : ℝ) := by ring
          linarith
      have hsplit : Finset.Icc r P.maxLevel = insert r (Finset.Icc (r + 1) P.maxLevel) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : r ∉ Finset.Icc (r + 1) P.maxLevel := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.cast_add, mul_add]
      linarith
  intro r hr
  have heq : P.maxLevel - (P.maxLevel - r) = r := by omega
  simpa [heq] using hrec (P.maxLevel - r) (Nat.sub_le _ _)

/-- **Lemma 4.6** (`lem:consistenty`, `main.tex:639-677`): For any realization in the support of
`runMatroidPrefix P τ S M f ε n` with `P.baseWindow = 1`, `M.eRank ≤ k`, and `k < 2 * P.period`,
every consecutive pair of solutions differs in at most `48 * P.baseRobust / ε + 5` elements. -/
theorem lemma_consistency_matroid {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrank : M.eRank ≤ (k : ℕ∞)) (hk_per : k < 2 * P.period) (hbw : P.baseWindow = 1)
    {state : MatroidStepState α}
    (hsupp : state ∈ (runMatroidPrefix P τ S M f ε n).support) :
    IsConsistent state.alg n (48 * (P.baseRobust : ℝ) / ε + 5) := by
  have hinv := runMatroidPrefix_invariant P τ S M f hf hε0 n hsupp
  have hbr_pos : (0 : ℝ) < (P.baseRobust : ℝ) := by exact_mod_cast P.baseRobust_pos
  have hbr_le_div : (P.baseRobust : ℝ) ≤ (P.baseRobust : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hind_card_le : ∀ I : Finset α, M.Indep (I : Set α) → I.card ≤ k := by
    intro I hI
    have h1 : (I.card : ℕ∞) ≤ M.eRank := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact hI.encard_le_eRank
    exact Nat.cast_le.mp (le_trans h1 hrank)
  -- Helper bound for transitioning from `prevAlg state.alg s₀` to `p.1.sol ∩ X_{s₀}` at `s₀ ∈ T_i`
  have htrans_total_bound : ∀ {i s₀ : ℕ}, s₀ < n → isTransStart P τ i s₀ →
      ∀ p : SwapState α × Finset α, state.robustOut s₀ = some p →
      (((prevAlg state.alg s₀) ∆ (p.1.sol ∩ S.activeSet s₀)).card : ℝ) ≤
        24 * (P.d i : ℝ) / ε + 1 := by
    intro i s₀ hs₀ hstart p hp_eq
    have hi : i ≤ P.maxLevel := hstart.1
    cases i with
    | zero =>
      have hA_le : (prevAlg state.alg s₀).card ≤ k :=
        hind_card_le _ (prevAlg_indep_of_inv hinv (le_of_lt hs₀))
      obtain ⟨p', hp'_eq, hp'_inv, _, _, _, _, _⟩ := hinv.robust_spec s₀ hs₀ 0 hstart
      rw [hp_eq, Option.some.injEq] at hp'_eq
      subst hp'_eq
      have hB_le : (p.1.sol ∩ S.activeSet s₀).card ≤ k :=
        hind_card_le _ (hp'_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left))
      have hle : ((prevAlg state.alg s₀) ∆ (p.1.sol ∩ S.activeSet s₀)).card ≤ 4 * P.d 0 := by
        have h1 := card_symmDiff_le_card_add (prevAlg state.alg s₀) (p.1.sol ∩ S.activeSet s₀)
        have hper : P.period = P.d 0 := rfl
        omega
      have hcast : (((prevAlg state.alg s₀) ∆ (p.1.sol ∩ S.activeSet s₀)).card : ℝ) ≤
          4 * (P.d 0 : ℝ) := by exact_mod_cast hle
      have hd0_le : (P.d 0 : ℝ) ≤ (P.d 0 : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith [show (0 : ℝ) ≤ P.d 0 by positivity]
      have hring : 24 * (P.d 0 : ℝ) / ε = 24 * ((P.d 0 : ℝ) / ε) := by ring
      linarith
    | succ i' =>
      by_cases hs₀0 : s₀ = 0
      · subst hs₀0
        have hle : ((prevAlg state.alg 0) ∆ (p.1.sol ∩ S.activeSet 0)).card ≤ 1 := by
          simp only [prevAlg_zero]
          rw [symmDiff_comm, card_symmDiff_empty_right]
          exact le_trans (Finset.card_le_card Finset.inter_subset_right) (S.card_activeSet_le 0)
        have hcast : (((prevAlg state.alg 0) ∆ (p.1.sol ∩ S.activeSet 0)).card : ℝ) ≤ 1 := by
          exact_mod_cast hle
        have hpos : (0 : ℝ) ≤ 24 * (P.d (i' + 1) : ℝ) / ε := by positivity
        linarith
      · have hs₀_pos : 0 < s₀ := Nat.pos_of_ne_zero hs₀0
        have hpa : prevAlg state.alg s₀ = state.alg (s₀ - 1) := by
          cases s₀ with
          | zero => omega
          | succ s' => rfl
        rw [hpa]
        obtain ⟨p', hp'_eq, _, _, _, _, _, hmon⟩ := hinv.robust_spec s₀ hs₀ (i' + 1) hstart
        rw [hp_eq, Option.some.injEq] at hp'_eq
        subst hp'_eq
        have hstep_s₀ :
            ((p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ i' s₀)).1.sol).card : ℝ) ≤ 4 * (P.d i' : ℝ) / ε := by
          have hstab : (p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ i' s₀)).1.sol).card ≤
              2 * (S.activeSet s₀ \ ((lookupRobustRef S state.robustOut
                (lastTransBefore P τ i' s₀)).2.2 \ (lookupRobustRef S state.robustOut
                (lastTransBefore P τ i' s₀)).2.1)).card := by
            simpa using hmon.2.2.2.2
          have hpdist := schedule_parent_transition_dist P τ (by omega : i' < P.maxLevel) hstart
          have hcand := cand_card_le_two_div_eps hε0 hε1 hinv hs₀ (lastTransBefore P τ i' s₀) (by
            cases h : lastTransBefore P τ i' s₀ with
            | none => simpa [h] using hpdist
            | some w =>
              rw [h] at hpdist
              exact ⟨hpdist.1, ((lastTransBefore_eq_some_iff P τ i' s₀ w).mp h).2.1, hpdist.2⟩)
          have hcast : ((p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ i' s₀)).1.sol).card : ℝ) ≤
              2 * ((S.activeSet s₀ \ ((lookupRobustRef S state.robustOut
                (lastTransBefore P τ i' s₀)).2.2 \ (lookupRobustRef S state.robustOut
                (lastTransBefore P τ i' s₀)).2.1)).card : ℝ) := by exact_mod_cast hstab
          have hring : 2 * (2 * (P.d i' : ℝ) / ε) = 4 * (P.d i' : ℝ) / ε := by ring
          linarith
        have hd_rel : P.d i' = 2 * P.d (i' + 1) := P.d_eq_two_mul_succ (by omega)
        have hd_rel_r : (P.d i' : ℝ) = 2 * (P.d (i' + 1) : ℝ) := by exact_mod_cast hd_rel
        rcases pred_of_transStart P τ hs₀_pos hstart with hnt_pred | ⟨_, hpred_win⟩
        · -- Predecessor `s₀ - 1` is non-transition
          have halg_pred := hinv.alg_nonTrans (s₀ - 1) (by omega) hnt_pred
          set stT := matroidTempState P τ S M f state.robustOut (s₀ - 1)
          have hstep_X : (S.activeSet (s₀ - 1) ∆ S.activeSet s₀).card ≤ 1 := by
            have h1 := S.card_symmDiff_activeSet_step s₀
            have heq : S.activeSetBefore s₀ = S.activeSet (s₀ - 1) := by
              cases s₀ with
              | zero => omega
              | succ s' => exact S.activeSetBefore_succ s'
            rw [heq, symmDiff_comm] at h1
            exact h1
          have htri1 := card_symmDiff_triangle (stT.sol ∩ S.activeSet (s₀ - 1))
            (stT.sol ∩ S.activeSet s₀) (p.1.sol ∩ S.activeSet s₀)
          have h1 := card_symmDiff_inter_left_le stT.sol (S.activeSet (s₀ - 1)) (S.activeSet s₀)
          have h2 := card_symmDiff_inter_right_le stT.sol p.1.sol (S.activeSet s₀)
          have hlast_eq : lastTransBefore P τ i' (s₀ - 1) = lastTransBefore P τ i' s₀ :=
            (lastTransBefore_pred_of_nonTrans P τ hs₀_pos hnt_pred).symm
          have hchain := symmDiff_temp_anc_le hf hε0 hε1 hinv (by omega : s₀ - 1 < n) hnt_pred
            i' (by omega)
          have hsum_d := sum_d_tail_le P (by omega : i' ≤ P.maxLevel)
          have hsum_d_r : ((∑ j ∈ Finset.Icc i' P.maxLevel, P.d j : ℕ) : ℝ) ≤
              2 * (P.d i' : ℝ) := by exact_mod_cast hsum_d
          have htri2 := card_symmDiff_triangle stT.sol
            (ancState P τ S state (s₀ - 1) i').sol p.1.sol
          have hanc_eq : ancState P τ S state (s₀ - 1) i' =
              (lookupRobustRef S state.robustOut (lastTransBefore P τ i' s₀)).1 :=
            ancState_eq_lookup_of_lastTransBefore_eq P τ S state hlast_eq
          rw [hanc_eq] at htri2
          have hsymm : ((lookupRobustRef S state.robustOut (lastTransBefore P τ i' s₀)).1.sol ∆
              p.1.sol).card = (p.1.sol ∆ (lookupRobustRef S state.robustOut
              (lastTransBefore P τ i' s₀)).1.sol).card := by rw [symmDiff_comm]
          rw [halg_pred]
          have hcast_all : (((stT.sol ∩ S.activeSet (s₀ - 1)) ∆
              (p.1.sol ∩ S.activeSet s₀)).card : ℝ) ≤
              1 + ((stT.sol ∆ (ancState P τ S state (s₀ - 1) i').sol).card : ℝ) +
              ((p.1.sol ∆ (lookupRobustRef S state.robustOut
                (lastTransBefore P τ i' s₀)).1.sol).card : ℝ) := by
            rw [hanc_eq]
            have : ((stT.sol ∩ S.activeSet (s₀ - 1)) ∆ (p.1.sol ∩ S.activeSet s₀)).card ≤
                1 + (stT.sol ∆ (lookupRobustRef S state.robustOut
                  (lastTransBefore P τ i' s₀)).1.sol).card +
                (p.1.sol ∆ (lookupRobustRef S state.robustOut
                  (lastTransBefore P τ i' s₀)).1.sol).card := by
              rw [← hsymm]; omega
            exact_mod_cast this
          have hchain_bound : (4 / ε) * ((∑ j ∈ Finset.Icc i' P.maxLevel, P.d j : ℕ) : ℝ) ≤
              (4 / ε) * (2 * (P.d i' : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_d_r (by positivity)
          have hring : (4 / ε) * (2 * (P.d i' : ℝ)) + 4 * (P.d i' : ℝ) / ε =
              24 * (P.d (i' + 1) : ℝ) / ε := by rw [hd_rel_r]; ring
          linarith
        · -- Predecessor `s₀ - 1` is at end of level-`i'` window
          simp only [Nat.add_sub_cancel] at hpred_win
          rcases hpred_win with ⟨hwle, hprev_start, hlast_eq⟩ | ⟨hlt_w, hlast_none, hprev_all⟩
          · set s_prev := s₀ - P.winLen i'
            have hcov_prev : activeWindowCover P τ (s₀ - 1) = some (i', s_prev) :=
              (activeWindowCover_eq_some_iff P τ (s₀ - 1) i' s_prev).mpr
                ⟨hprev_start, by have := P.winLen_pos i'; omega, by omega⟩
            obtain ⟨q, hq_eq, halg_prev⟩ := hinv.alg_covered (s₀ - 1) (by omega) i' s_prev hcov_prev
            obtain ⟨q', hq'_eq, hq'_inv, _, _, _, _, _⟩ :=
              hinv.robust_spec s_prev (by have := P.winLen_pos i'; omega) i' hprev_start
            rw [hq_eq, Option.some.injEq] at hq'_eq
            subst hq'_eq
            have hA_ind := prevAlg_indep_of_inv hinv
              (by have := P.winLen_pos i'; omega : s_prev ≤ n)
            have hB_ind : M.Indep ((q.1.sol ∩ S.activeSet s_prev : Finset α) : Set α) :=
              hq'_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
            have hlast_idx : s₀ - 1 - s_prev = P.winLen i' - 1 := by omega
            rw [safeChunkedTransition_eq M hA_ind hB_ind, hlast_idx,
              chunkedTransition_last M hA_ind hB_ind (P.winLen_pos i')] at halg_prev
            have htri1 := card_symmDiff_triangle
              ((q.1.sol ∩ S.activeSet s_prev) ∩ S.activeSet (s₀ - 1))
              (q.1.sol ∩ S.activeSet s₀)
              (p.1.sol ∩ S.activeSet s₀)
            have htri_X := card_symmDiff_triangle
              (S.activeSet s_prev ∩ S.activeSet (s₀ - 1))
              (S.activeSet (s₀ - 1))
              (S.activeSet s₀)
            have hX1 : ((S.activeSet s_prev ∩ S.activeSet (s₀ - 1)) ∆
                S.activeSet (s₀ - 1)).card ≤ s₀ - 1 - s_prev := by
              have hsub : (S.activeSet s_prev ∩ S.activeSet (s₀ - 1)) ∆ S.activeSet (s₀ - 1) ⊆
                  S.activeSet (s₀ - 1) \ S.activeSet s_prev := by
                intro x hx
                simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
                tauto
              exact le_trans (Finset.card_le_card hsub)
                (S.card_sdiff_activeSet_le (by have := P.winLen_pos i'; omega))
            have hX2 : (S.activeSet (s₀ - 1) ∆ S.activeSet s₀).card ≤ 1 := by
              have h1 := S.card_symmDiff_activeSet_step s₀
              have heq : S.activeSetBefore s₀ = S.activeSet (s₀ - 1) := by
                cases s₀ with
                | zero => omega
                | succ s' => exact S.activeSetBefore_succ s'
              rw [heq, symmDiff_comm] at h1
              exact h1
            have hleft : (((q.1.sol ∩ S.activeSet s_prev) ∩ S.activeSet (s₀ - 1)) ∆
                (q.1.sol ∩ S.activeSet s₀)).card ≤ P.d i' := by
              rw [Finset.inter_assoc]
              have hle1 := card_symmDiff_inter_left_le q.1.sol
                (S.activeSet s_prev ∩ S.activeSet (s₀ - 1)) (S.activeSet s₀)
              have hw_le_d : P.winLen i' ≤ P.d i' :=
                le_of_lt (lt_of_lt_of_le (P.winLen_lt_delta (by omega)) (P.delta_le_d i'))
              have hw_pos := P.winLen_pos i'
              omega
            have hright : ((q.1.sol ∩ S.activeSet s₀) ∆ (p.1.sol ∩ S.activeSet s₀)).card ≤
                (p.1.sol ∆ q.1.sol).card := by
              rw [symmDiff_comm p.1.sol q.1.sol]
              exact card_symmDiff_inter_right_le q.1.sol p.1.sol (S.activeSet s₀)
            have hlu_q :
                (lookupRobustRef S state.robustOut (lastTransBefore P τ i' s₀)).1 = q.1 := by
              rw [hlast_eq, lookupRobustRef_some_eq S state.robustOut hq_eq]
            rw [hlu_q] at hstep_s₀
            rw [halg_prev]
            have hcast : ((((q.1.sol ∩ S.activeSet s_prev) ∩ S.activeSet (s₀ - 1)) ∆
                (p.1.sol ∩ S.activeSet s₀)).card : ℝ) ≤
                (P.d i' : ℝ) + ((p.1.sol ∆ q.1.sol).card : ℝ) := by
              have : (((q.1.sol ∩ S.activeSet s_prev) ∩ S.activeSet (s₀ - 1)) ∆
                  (p.1.sol ∩ S.activeSet s₀)).card ≤ P.d i' + (p.1.sol ∆ q.1.sol).card := by omega
              exact_mod_cast this
            have hdi'_le : (P.d i' : ℝ) ≤ (P.d i' : ℝ) / ε := by
              rw [le_div_iff₀ hε0]; nlinarith [show (0 : ℝ) ≤ P.d i' by positivity]
            have hnn : (0 : ℝ) ≤ (P.d (i' + 1) : ℝ) / ε := by positivity
            rw [hd_rel_r] at hdi'_le hstep_s₀
            simp only [mul_div_assoc] at hdi'_le hstep_s₀ ⊢
            linarith
          · -- Wrapped before 0
            have hcov_none := activeWindowCover_none_of_wrapped_pred P τ hs₀_pos
              (by omega : i' < P.maxLevel) hstart hlast_none
            have hnot_nt : ¬ isNonTrans P τ (s₀ - 1) := by
              intro hnt
              exact hnt (hprev_all (s₀ - 1) (by omega))
            have halg_empty : state.alg (s₀ - 1) = ∅ :=
              hinv.alg_wrapped (s₀ - 1) (by omega) hnot_nt hcov_none
            rw [halg_empty, symmDiff_comm, card_symmDiff_empty_right]
            have hw_le_d : P.winLen i' ≤ P.d i' :=
              le_of_lt (lt_of_lt_of_le (P.winLen_lt_delta (by omega)) (P.delta_le_d i'))
            have hcard : (p.1.sol ∩ S.activeSet s₀).card ≤ P.d i' :=
              le_trans (Finset.card_le_card Finset.inter_subset_right)
                (le_trans (S.card_activeSet_le s₀) (by omega))
            have hcast : ((p.1.sol ∩ S.activeSet s₀).card : ℝ) ≤ (P.d i' : ℝ) := by
              exact_mod_cast hcard
            have hdi'_le : (P.d i' : ℝ) ≤ (P.d i' : ℝ) / ε := by
              rw [le_div_iff₀ hε0]; nlinarith [show (0 : ℝ) ≤ P.d i' by positivity]
            have hnn : (0 : ℝ) ≤ (P.d (i' + 1) : ℝ) / ε := by positivity
            rw [hd_rel_r] at hdi'_le
            simp only [mul_div_assoc] at hdi'_le ⊢
            linarith
  -- Now prove per-step consistency for every `t < n`
  rw [isConsistent_iff]
  intro t ht
  have hstep_X_t : ∀ (_hpos : 0 < t), (S.activeSet t ∆ S.activeSet (t - 1)).card ≤ 1 := by
    intro hpos
    have h1 := S.card_symmDiff_activeSet_step t
    have heq : S.activeSetBefore t = S.activeSet (t - 1) := by
      cases t with
      | zero => omega
      | succ s' => exact S.activeSetBefore_succ s'
    rwa [heq] at h1
  cases hcov : activeWindowCover P τ t with
  | some q =>
    rcases q with ⟨i, s₀⟩
    obtain ⟨hstart, hs₀_le, ht_lt⟩ := (activeWindowCover_eq_some_iff P τ t i s₀).mp hcov
    obtain ⟨p, hp_eq, halg_t⟩ := hinv.alg_covered t ht i s₀ hcov
    obtain ⟨p', hp'_eq, hp'_inv, _, _, _, _, _⟩ :=
      hinv.robust_spec s₀ (lt_of_le_of_lt hs₀_le ht) i hstart
    rw [hp_eq, Option.some.injEq] at hp'_eq
    subst hp'_eq
    have hA_ind := prevAlg_indep_of_inv hinv (le_of_lt (lt_of_le_of_lt hs₀_le ht))
    have hB_ind : M.Indep ((p.1.sol ∩ S.activeSet s₀ : Finset α) : Set α) :=
      hp'_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
    have hratio : (P.d i : ℝ) / (P.winLen i : ℝ) = (P.baseRobust : ℝ) :=
      P.d_div_winLen_of_baseWindow_one hbw i
    have htot := htrans_total_bound (lt_of_le_of_lt hs₀_le ht) hstart p hp_eq
    have hw_pos_r : (1 : ℝ) ≤ (P.winLen i : ℝ) := by exact_mod_cast P.winLen_pos i
    have hdiv_bound :
        (((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card / P.winLen i : ℕ) : ℝ) ≤
          24 * (P.baseRobust : ℝ) / ε + 1 := by
      have h1 : (((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card /
          P.winLen i : ℕ) : ℝ) ≤
          (((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card : ℝ) /
            (P.winLen i : ℝ)) := Nat.cast_div_le
      have h2 : (((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card : ℝ) /
          (P.winLen i : ℝ)) ≤
          (24 * (P.d i : ℝ) / ε + 1) / (P.winLen i : ℝ) :=
        div_le_div_of_nonneg_right htot (by positivity)
      have h3 : (24 * (P.d i : ℝ) / ε + 1) / (P.winLen i : ℝ) =
          24 * ((P.d i : ℝ) / (P.winLen i : ℝ)) / ε + 1 / (P.winLen i : ℝ) := by ring
      have h4 : 1 / (P.winLen i : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hw_pos_r
      rw [hratio] at h3
      linarith
    by_cases hts₀ : t = s₀
    · subst hts₀
      rw [halg_t, safeChunkedTransition_eq M hA_ind hB_ind, Nat.sub_self]
      by_cases ht0 : t = 0
      · subst ht0
        have hpa0 : prevAlg state.alg 0 = ∅ := rfl
        have hle : ((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet 0) ∆
            prevAlg state.alg 0).card ≤ 1 := by
          have h1 : ((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet 0) ∆ ∅).card
              ≤ 1 := by
            rw [card_symmDiff_empty_right]
            exact le_trans (Finset.card_le_card Finset.inter_subset_right) (S.card_activeSet_le 0)
          simpa only [← hpa0] using h1
        have hcast : (((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet 0) ∆
            prevAlg state.alg 0).card : ℝ) ≤ 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ 48 * (P.baseRobust : ℝ) / ε := by positivity
        linarith
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hpa_sub : prevAlg state.alg t ⊆ S.activeSet (t - 1) := by
          cases t with
          | zero => omega
          | succ s' => exact hinv.alg_subset_active s' (by omega)
        have hpa_inter : prevAlg state.alg t = prevAlg state.alg t ∩ S.activeSet (t - 1) :=
          (Finset.inter_eq_left.mpr hpa_sub).symm
        have htri := card_symmDiff_triangle
          (chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t)
          (prevAlg state.alg t ∩ S.activeSet t)
          (prevAlg state.alg t ∩ S.activeSet (t - 1))
        have h1 := card_symmDiff_inter_right_le
          (chunkedTransition M hA_ind hB_ind (P.winLen i) 0) (prevAlg state.alg t) (S.activeSet t)
        have h2 := card_symmDiff_inter_left_le (prevAlg state.alg t)
          (S.activeSet t) (S.activeSet (t - 1))
        have hch := chunkedTransition_first_symmDiff_le M hA_ind hB_ind (P.winLen_pos i)
        have hX := hstep_X_t ht_pos
        have hnat : ((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t) ∆
            prevAlg state.alg t).card ≤
            2 * ((prevAlg state.alg t ∆ (p.1.sol ∩ S.activeSet t)).card / P.winLen i + 1) + 1 := by
          have heq : (chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t) ∆
              prevAlg state.alg t =
              (chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t) ∆
                (prevAlg state.alg t ∩ S.activeSet (t - 1)) := by
            congr 1
          rw [heq]
          omega
        have hcast : (((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t) ∆
            prevAlg state.alg t).card : ℝ) ≤
            2 * (((prevAlg state.alg t ∆ (p.1.sol ∩ S.activeSet t)).card /
              P.winLen i : ℕ) : ℝ) + 3 := by
          have : (((chunkedTransition M hA_ind hB_ind (P.winLen i) 0 ∩ S.activeSet t) ∆
              prevAlg state.alg t).card : ℝ) ≤
              ((2 * ((prevAlg state.alg t ∆ (p.1.sol ∩ S.activeSet t)).card /
                P.winLen i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this
          linarith
        simp only [mul_div_assoc] at hdiv_bound ⊢
        linarith
    · have ht_pos : 0 < t := by omega
      have hcov_prev : activeWindowCover P τ (t - 1) = some (i, s₀) :=
        (activeWindowCover_eq_some_iff P τ (t - 1) i s₀).mpr ⟨hstart, by omega, by omega⟩
      obtain ⟨p2, hp2_eq, halg_prev⟩ := hinv.alg_covered (t - 1) (by omega) i s₀ hcov_prev
      rw [hp_eq, Option.some.injEq] at hp2_eq
      subst hp2_eq
      have hpa : prevAlg state.alg t = state.alg (t - 1) := by
        cases t with
        | zero => omega
        | succ s' => rfl
      rw [hpa, halg_t, halg_prev,
        safeChunkedTransition_eq M hA_ind hB_ind, safeChunkedTransition_eq M hA_ind hB_ind]
      have hidx : t - s₀ = (t - 1 - s₀) + 1 := by omega
      rw [hidx]
      have htri := card_symmDiff_triangle
        (chunkedTransition M hA_ind hB_ind (P.winLen i) ((t - 1 - s₀) + 1) ∩ S.activeSet t)
        (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀) ∩ S.activeSet t)
        (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀) ∩ S.activeSet (t - 1))
      have h1 := card_symmDiff_inter_right_le
        (chunkedTransition M hA_ind hB_ind (P.winLen i) ((t - 1 - s₀) + 1))
        (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀)) (S.activeSet t)
      have h2 := card_symmDiff_inter_left_le
        (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀))
        (S.activeSet t) (S.activeSet (t - 1))
      have hch := chunkedTransition_step_symmDiff_le M hA_ind hB_ind (L := P.winLen i)
        (j := t - 1 - s₀) (P.winLen_pos i) (by omega)
      have hX := hstep_X_t ht_pos
      have hnat : ((chunkedTransition M hA_ind hB_ind (P.winLen i) ((t - 1 - s₀) + 1) ∩
            S.activeSet t) ∆
          (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀) ∩
            S.activeSet (t - 1))).card ≤
          2 * ((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card / P.winLen i + 1) + 1 := by
        omega
      have hcast : (((chunkedTransition M hA_ind hB_ind (P.winLen i) ((t - 1 - s₀) + 1) ∩
            S.activeSet t) ∆
          (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀) ∩
            S.activeSet (t - 1))).card : ℝ) ≤
          2 * (((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card /
            P.winLen i : ℕ) : ℝ) + 3 := by
        have : (((chunkedTransition M hA_ind hB_ind (P.winLen i) ((t - 1 - s₀) + 1) ∩
              S.activeSet t) ∆
            (chunkedTransition M hA_ind hB_ind (P.winLen i) (t - 1 - s₀) ∩
              S.activeSet (t - 1))).card : ℝ) ≤
            ((2 * ((prevAlg state.alg s₀ ∆ (p.1.sol ∩ S.activeSet s₀)).card /
              P.winLen i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      simp only [mul_div_assoc] at hdiv_bound ⊢
      linarith
  | none =>
    by_cases hnt : isNonTrans P τ t
    · -- Case 1: Non-transition time `t`
      by_cases ht0 : t = 0
      · subst ht0
        simp only [prevAlg_zero]
        rw [card_symmDiff_empty_right]
        have hle : (state.alg 0).card ≤ 1 :=
          le_trans (Finset.card_le_card (hinv.alg_subset_active 0 ht)) (S.card_activeSet_le 0)
        have hcast : ((state.alg 0).card : ℝ) ≤ 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ 48 * (P.baseRobust : ℝ) / ε := by positivity
        linarith
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hpa : prevAlg state.alg t = state.alg (t - 1) := by
          cases t with
          | zero => omega
          | succ s' => rfl
        rw [hpa]
        have hstep_t :
            (((matroidTempState P τ S M f state.robustOut t).sol ∆
                (ancState P τ S state t P.maxLevel).sol).card : ℝ) ≤
              4 * (P.baseRobust : ℝ) / ε := by
          have h := symmDiff_temp_anc_le hf hε0 hε1 hinv ht hnt P.maxLevel le_rfl
          simp only [Finset.Icc_self, Finset.sum_singleton, P.d_maxLevel] at h
          have hring : (4 / ε) * (P.baseRobust : ℝ) = 4 * (P.baseRobust : ℝ) / ε := by ring
          linarith
        by_cases hnt_prev : isNonTrans P τ (t - 1)
        · -- Subcase 1b: `t - 1` is also non-transition
          have hstep_prev :
              (((matroidTempState P τ S M f state.robustOut (t - 1)).sol ∆
                  (ancState P τ S state (t - 1) P.maxLevel).sol).card : ℝ) ≤
                4 * (P.baseRobust : ℝ) / ε := by
            have h := symmDiff_temp_anc_le hf hε0 hε1 hinv (by omega) hnt_prev P.maxLevel le_rfl
            simp only [Finset.Icc_self, Finset.sum_singleton, P.d_maxLevel] at h
            have hring : (4 / ε) * (P.baseRobust : ℝ) = 4 * (P.baseRobust : ℝ) / ε := by ring
            linarith
          have hanc_eq : ancState P τ S state t P.maxLevel =
              ancState P τ S state (t - 1) P.maxLevel :=
            ancState_eq_of_lastTransBefore_eq P τ S state
              (lastTransBefore_pred_of_nonTrans P τ ht_pos hnt_prev)
          rw [hinv.alg_nonTrans t ht hnt, hinv.alg_nonTrans (t - 1) (by omega) hnt_prev]
          set stT := matroidTempState P τ S M f state.robustOut t
          set stP := matroidTempState P τ S M f state.robustOut (t - 1)
          have htri1 := card_symmDiff_triangle (stT.sol ∩ S.activeSet t)
            (stP.sol ∩ S.activeSet t) (stP.sol ∩ S.activeSet (t - 1))
          have h1 := card_symmDiff_inter_right_le stT.sol stP.sol (S.activeSet t)
          have h2 := card_symmDiff_inter_left_le stP.sol (S.activeSet t) (S.activeSet (t - 1))
          have htri2 := card_symmDiff_triangle stT.sol
            (ancState P τ S state t P.maxLevel).sol stP.sol
          have hsymm : ((ancState P τ S state t P.maxLevel).sol ∆ stP.sol).card =
              (stP.sol ∆ (ancState P τ S state (t - 1) P.maxLevel).sol).card := by
            rw [hanc_eq, symmDiff_comm]
          have hX := hstep_X_t ht_pos
          have hcast : (((stT.sol ∩ S.activeSet t) ∆ (stP.sol ∩ S.activeSet (t - 1))).card : ℝ) ≤
              ((stT.sol ∆ (ancState P τ S state t P.maxLevel).sol).card : ℝ) +
              ((stP.sol ∆ (ancState P τ S state (t - 1) P.maxLevel).sol).card : ℝ) + 1 := by
            have : ((stT.sol ∩ S.activeSet t) ∆ (stP.sol ∩ S.activeSet (t - 1))).card ≤
                (stT.sol ∆ (ancState P τ S state t P.maxLevel).sol).card +
                (stP.sol ∆ (ancState P τ S state (t - 1) P.maxLevel).sol).card + 1 := by
              rw [← hsymm]; omega
            exact_mod_cast this
          have hnn : (0 : ℝ) ≤ (P.baseRobust : ℝ) / ε := by positivity
          simp only [mul_div_assoc] at hstep_t hstep_prev ⊢
          linarith
        · -- Subcase 1c: `t - 1` is the end of a level-`maxLevel` transition window
          have hprev_win : isInTransWindow P τ (t - 1) :=
            isInTransWindow_of_not_isNonTrans hnt_prev
          rcases pred_of_nonTrans_of_inTransWindow P τ ht_pos hnt hprev_win with
            ⟨hwle, hstart_l, hlast_l, hcov_prev⟩ | ⟨hlt_w, _, hcov_prev⟩
          · set s₀ := t - P.winLen P.maxLevel
            obtain ⟨q, hq_eq, halg_prev⟩ :=
              hinv.alg_covered (t - 1) (by omega) P.maxLevel s₀ hcov_prev
            obtain ⟨q', hq'_eq, hq'_inv, _, _, _, _, _⟩ :=
              hinv.robust_spec s₀ (by have := P.winLen_pos P.maxLevel; omega) P.maxLevel hstart_l
            rw [hq_eq, Option.some.injEq] at hq'_eq
            subst hq'_eq
            have hA_ind := prevAlg_indep_of_inv hinv
              (by have := P.winLen_pos P.maxLevel; omega : s₀ ≤ n)
            have hB_ind : M.Indep ((q.1.sol ∩ S.activeSet s₀ : Finset α) : Set α) :=
              hq'_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
            have hlast_idx : t - 1 - s₀ = P.winLen P.maxLevel - 1 := by omega
            rw [safeChunkedTransition_eq M hA_ind hB_ind, hlast_idx,
              chunkedTransition_last M hA_ind hB_ind (P.winLen_pos P.maxLevel)] at halg_prev
            rw [hinv.alg_nonTrans t ht hnt, halg_prev]
            set stT := matroidTempState P τ S M f state.robustOut t
            have hanc_q : ancState P τ S state t P.maxLevel = q.1 :=
              ancState_of_lastTransBefore_some_eq P τ S state hlast_l hq_eq
            rw [hanc_q] at hstep_t
            have htri1 := card_symmDiff_triangle (stT.sol ∩ S.activeSet t)
              (q.1.sol ∩ S.activeSet t) ((q.1.sol ∩ S.activeSet s₀) ∩ S.activeSet (t - 1))
            have h1 := card_symmDiff_inter_right_le stT.sol q.1.sol (S.activeSet t)
            have htri_X := card_symmDiff_triangle (S.activeSet t) (S.activeSet (t - 1))
              (S.activeSet s₀ ∩ S.activeSet (t - 1))
            have hX1 := hstep_X_t ht_pos
            have hX2 : (S.activeSet (t - 1) ∆ (S.activeSet s₀ ∩ S.activeSet (t - 1))).card ≤
                t - 1 - s₀ := by
              have hsub : S.activeSet (t - 1) ∆ (S.activeSet s₀ ∩ S.activeSet (t - 1)) ⊆
                  S.activeSet (t - 1) \ S.activeSet s₀ := by
                intro x hx
                simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
                tauto
              exact le_trans (Finset.card_le_card hsub)
                (S.card_sdiff_activeSet_le (by have := P.winLen_pos P.maxLevel; omega))
            have h2 : ((q.1.sol ∩ S.activeSet t) ∆
                ((q.1.sol ∩ S.activeSet s₀) ∩ S.activeSet (t - 1))).card ≤ P.baseRobust := by
              rw [Finset.inter_assoc]
              have hle := card_symmDiff_inter_left_le q.1.sol (S.activeSet t)
                (S.activeSet s₀ ∩ S.activeSet (t - 1))
              have hwl : P.winLen P.maxLevel = 1 := by rw [P.winLen_maxLevel, hbw]
              have hbr := P.baseRobust_pos
              omega
            have hcast : (((stT.sol ∩ S.activeSet t) ∆
                ((q.1.sol ∩ S.activeSet s₀) ∩ S.activeSet (t - 1))).card : ℝ) ≤
                ((stT.sol ∆ q.1.sol).card : ℝ) + (P.baseRobust : ℝ) := by
              have : ((stT.sol ∩ S.activeSet t) ∆
                  ((q.1.sol ∩ S.activeSet s₀) ∩ S.activeSet (t - 1))).card ≤
                  (stT.sol ∆ q.1.sol).card + P.baseRobust := by omega
              exact_mod_cast this
            have hnn : (0 : ℝ) ≤ (P.baseRobust : ℝ) / ε := by positivity
            simp only [mul_div_assoc] at hstep_t ⊢
            linarith
          · have halg_prev := hinv.alg_wrapped (t - 1) (by omega) hnt_prev hcov_prev
            rw [halg_prev, card_symmDiff_empty_right]
            have hwl : P.winLen P.maxLevel = 1 := by rw [P.winLen_maxLevel, hbw]
            have hcard : (state.alg t).card ≤ P.baseRobust :=
              le_trans (Finset.card_le_card (hinv.alg_subset_active t ht))
                (le_trans (S.card_activeSet_le t) (by have := P.baseRobust_pos; omega))
            have hcast : ((state.alg t).card : ℝ) ≤ (P.baseRobust : ℝ) := by exact_mod_cast hcard
            have hnn : (0 : ℝ) ≤ (P.baseRobust : ℝ) / ε := by positivity
            simp only [mul_div_assoc]
            linarith
    · -- Wrapped-before-0 window step `t`
      have halg_t := hinv.alg_wrapped t ht hnt hcov
      rw [halg_t, symmDiff_comm, card_symmDiff_empty_right]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [prevAlg_zero, Finset.card_empty, Nat.cast_zero]
        positivity
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hpa : prevAlg state.alg t = state.alg (t - 1) := by
          cases t with
          | zero => omega
          | succ s' => rfl
        have hemp : state.alg (t - 1) = ∅ := by
          have hprev_win : isInTransWindow P τ t :=
            isInTransWindow_of_not_isNonTrans hnt
          obtain ⟨i, hi, _, j, hj, hlo, hhi⟩ := hprev_win
          have hoff : t < unshiftedPos P τ t - P.baseStart i j := by
            by_contra hle
            have hle' : unshiftedPos P τ t - P.baseStart i j ≤ t := Nat.le_of_not_lt hle
            set s₀ := t - (unshiftedPos P τ t - P.baseStart i j)
            have hs₀_start : isTransStart P τ i s₀ := by
              refine ⟨hi, j, hj, ?_⟩
              rw [unshiftedPos_sub P τ hle' (by omega)]
              omega
            have hcov_some := (activeWindowCover_eq_some_iff P τ t i s₀).mpr
              ⟨hs₀_start, by omega, by omega⟩
            rw [hcov] at hcov_some
            cases hcov_some
          have hpred_u : unshiftedPos P τ (t - 1) = unshiftedPos P τ t - 1 :=
            unshiftedPos_sub P τ (by omega) (by omega)
          have hpred_win : inLevelWindow P τ i (t - 1) := ⟨hi, j, hj, by omega, by omega⟩
          have hnot_nt_p : ¬ isNonTrans P τ (t - 1) := fun h => h ⟨i, hi, hpred_win⟩
          have hcov_p : activeWindowCover P τ (t - 1) = none := by
            rw [activeWindowCover_eq_none_iff]
            intro i' s₀ hs₀ hs₀_le
            by_contra hlt_c
            have hcs := (activeWindowCover_eq_some_iff P τ (t - 1) i' s₀).mpr
              ⟨hs₀, hs₀_le, Nat.lt_of_not_ge hlt_c⟩
            have hi'_eq : i' = i :=
              schedule_windows_disjoint P τ (inLevelWindow_of_activeWindowCover P τ hcs) hpred_win
            subst hi'_eq
            have hcs_t : activeWindowCover P τ t = some (i', s₀) := by
              obtain ⟨⟨_, j', hj', hus₀⟩, _, hlt'⟩ :=
                (activeWindowCover_eq_some_iff P τ (t - 1) i' s₀).mp hcs
              have hlt_per : P.baseStart i' j' + (t - 1 - s₀) < P.period := by
                have := P.winLen_lt_delta hi
                have := P.baseStart_add_delta_le_period i' hi j' hj'
                omega
              have hu_p : unshiftedPos P τ (t - 1) = P.baseStart i' j' + (t - 1 - s₀) := by
                have h := unshiftedPos_add P τ (t := s₀) (δ := t - 1 - s₀)
                  (by rw [hus₀]; exact hlt_per)
                rwa [Nat.add_sub_cancel' hs₀_le, hus₀] at h
              have hj'_eq : j' = j := P.base_block_index_unique hi hj' hj
                ⟨by omega, lt_trans (by omega : unshiftedPos P τ (t - 1) <
                  P.baseStart i' j' + P.winLen i')
                  (Nat.add_lt_add_left (P.winLen_lt_delta hi) _)⟩
                ⟨by omega, lt_trans (by omega : unshiftedPos P τ (t - 1) <
                  P.baseStart i' j + P.winLen i')
                  (Nat.add_lt_add_left (P.winLen_lt_delta hi) _)⟩
              subst hj'_eq
              omega
            rw [hcov] at hcs_t
            cases hcs_t
          exact hinv.alg_wrapped (t - 1) (by omega) hnot_nt_p hcov_p
        rw [hpa, hemp, Finset.card_empty, Nat.cast_zero]
        positivity

/-! ## Theorem 4.8 (`ConsistentMatroid` Main Guarantee, `main.tex:679-690`) -/

/-- **Theorem 4.8** (`main.tex:679-690`, sharp `(1/4 - 3ε)` bound from proof line 687):
For every matroid `M` of rank `≤ k`, every normalized monotone submodular function `f`, every
precision `ε ∈ (0, 1)`, and every dynamic stream `S` of length `n`, `ConsistentMatroid` maintains
a feasible dynamic solution with expected value at least `(1/4 - 3ε) · f(OPT_t)` at every step
`t < n` and realization-wise consistency at most `144 * (⌊log₂ k⌋ + 1) / ε² + 5` (i.e.,
`O((log k) / ε²)`). -/
theorem consistentMatroid_approx_and_consistent {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    (hf : IsNormMonoSubmod f) {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrank : M.eRank ≤ (k : ℕ∞)) (S : DynamicStream α n) :
    (∀ alg ∈ (consistentMatroidPMF M f k ε hε0 hε1 S).support,
      (∀ t < n, M.Indep (alg t : Set α) ∧ alg t ⊆ S.activeSet t) ∧
      IsConsistent alg n (144 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 + 5)) ∧
    (∀ t < n,
      (1 / 4 - 3 * ε) * matroidOpt M f (S.activeSet t) ≤
        expectedVal (consistentMatroidPMF M f k ε hε0 hε1 S) (fun alg => f (alg t))) := by
  by_cases hk : matroidBaseRobust k ε ≤ k
  · rw [consistentMatroidPMF_of_ge M f hε0 hε1 S hk]
    dsimp only
    set P := matroidScheduleParams k ε hε0 hε1 hk
    have hP_per := matroidScheduleParams_period_bounds k hε0 hε1 hk
    have hP_eps := matroidScheduleParams_effEps_le k hε0 hε1 hk
    have hP_bw : P.baseWindow = 1 := rfl
    have hbr_le := matroidBaseRobust_le k hε0 hε1
    have hcons_le : 48 * (P.baseRobust : ℝ) / ε + 5 ≤
        144 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 + 5 := by
      have hbr_eq : (P.baseRobust : ℝ) = (matroidBaseRobust k ε : ℝ) := rfl
      rw [hbr_eq]
      have hdiv : 48 * (matroidBaseRobust k ε : ℝ) / ε ≤
          48 * (3 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) / ε :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_le (by norm_num)) (le_of_lt hε0)
      have hring : 48 * (3 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) / ε =
          144 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 := by ring
      linarith
    constructor
    · intro alg halg
      rw [PMF.mem_support_bind_iff] at halg
      obtain ⟨τ, _, hmap⟩ := halg
      rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨st, hst, rfl⟩ := hmap
      have hinv := runMatroidPrefix_invariant P τ S M f hf hε0 n hst
      have hcons := lemma_consistency_matroid P τ S M f hf hε0 hε1 hrank hP_per.2 hP_bw hst
      refine ⟨fun t ht => ⟨hinv.alg_indep t ht, hinv.alg_subset_active t ht⟩, ?_⟩
      rw [isConsistent_iff] at hcons ⊢
      exact fun t ht => le_trans (hcons t ht) hcons_le
    · intro t ht
      rw [expectedVal_bind (support_randomSchedulingPMF_finite P)
          (fun τ _ => support_map_finite (support_runMatroidPrefix_finite P τ S M f ε n) _)]
      have hopt_nn := matroidOpt_nonneg M (hf.nonneg ∅) (S.activeSet t)
      by_cases hneg : 1 / 4 - 2 * ε ≤ 0
      · have hnn : 0 ≤ expectedVal (randomSchedulingPMF P)
            (fun τ => expectedVal ((runMatroidPrefix P τ S M f ε n).map (fun st => st.alg))
              (fun alg => f (alg t))) :=
          expectedVal_nonneg (support_randomSchedulingPMF_finite P) fun τ _ =>
            expectedVal_nonneg
              (support_map_finite (support_runMatroidPrefix_finite P τ S M f ε n) _)
              fun alg _ => hf.nonneg _
        nlinarith
      · have hpos : 0 ≤ 1 / 4 - 2 * ε := le_of_not_ge hneg
        have hstep : ∀ τ ∈ (randomSchedulingPMF P).support,
            ((if isNonTrans P τ t then (1 : ℝ) else 0) *
              ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t))) ≤
            expectedVal ((runMatroidPrefix P τ S M f ε n).map (fun st => st.alg))
              (fun alg => f (alg t)) := by
          intro τ _
          rw [expectedVal_map (support_runMatroidPrefix_finite P τ S M f ε n)]
          by_cases hnt : isNonTrans P τ t
          · simp only [hnt, ↓reduceIte, one_mul]
            exact lemma_approx_matroid P τ S M f hf hε0 ht hnt
          · simp only [hnt, ↓reduceIte, zero_mul]
            exact expectedVal_nonneg (support_runMatroidPrefix_finite P τ S M f ε n)
              fun st _ => hf.nonneg _
        have hmono := expectedVal_mono (support_randomSchedulingPMF_finite P) hstep
        have hmul_c : expectedVal (randomSchedulingPMF P)
            (fun τ => (if isNonTrans P τ t then (1 : ℝ) else 0) *
              ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t))) =
            (1 - P.effEps) * ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t)) := by
          have hcomm : expectedVal (randomSchedulingPMF P)
              (fun τ => (if isNonTrans P τ t then (1 : ℝ) else 0) *
                ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t))) =
              expectedVal (randomSchedulingPMF P)
                (fun τ => ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t)) *
                  (if isNonTrans P τ t then (1 : ℝ) else 0)) :=
            expectedVal_congr (support_randomSchedulingPMF_finite P) fun τ _ => mul_comm _ _
          rw [hcomm, expectedVal_const_mul (support_randomSchedulingPMF_finite P),
            schedule_nontransition_prob P t, mul_comm]
        have heps_mul : (1 - ε) * ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t)) ≤
            (1 - P.effEps) * ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hpos hopt_nn)
        have hquad : (1 / 4 - 3 * ε) * matroidOpt M f (S.activeSet t) ≤
            (1 - ε) * ((1 / 4 - 2 * ε) * matroidOpt M f (S.activeSet t)) := by
          have hcoeff : 1 / 4 - 3 * ε ≤ (1 - ε) * (1 / 4 - 2 * ε) := by nlinarith
          have : (1 / 4 - 3 * ε) * matroidOpt M f (S.activeSet t) ≤
              ((1 - ε) * (1 / 4 - 2 * ε)) * matroidOpt M f (S.activeSet t) :=
            mul_le_mul_of_nonneg_right hcoeff hopt_nn
          linarith
        linarith
  · -- Small-rank regime `k < matroidBaseRobust k ε`: deterministic `Swap` from `∅`
    rw [consistentMatroidPMF_of_lt M f hε0 hε1 S hk]
    have hk_lt : k < matroidBaseRobust k ε := Nat.lt_of_not_ge hk
    have hbr_le := matroidBaseRobust_le k hε0 hε1
    have hind_card_le : ∀ I : Finset α, M.Indep (I : Set α) → I.card ≤ k := by
      intro I hI
      have h1 : (I.card : ℕ∞) ≤ M.eRank := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact hI.encard_le_eRank
      exact Nat.cast_le.mp (le_trans h1 hrank)
    have hspec_t : ∀ t : ℕ,
        let st := nonRobustSwap M f SwapState.empty (S.activeSet t)
        M.Indep (st.sol : Set α) ∧ st.sol ⊆ S.activeSet t ∧
        (1 / 4) * matroidOpt M f (S.activeSet t) ≤ f st.sol := by
      intro t
      have hnr := nonRobustSwap_spec hf (swapInvariant_empty hf) (Finset.disjoint_empty_right _)
        (M := M) (C := S.activeSet t)
      set st := nonRobustSwap M f SwapState.empty (S.activeSet t)
      have hsub_act : st.sol ⊆ S.activeSet t := by
        intro x hx
        have hadd := hnr.1.sol_subset_added hx
        have hsdiff : x ∈ st.added \ SwapState.empty.added := by
          simp [hadd]
        exact hnr.2.2.1 hsdiff
      obtain ⟨O, hOsub, hOind, hOeq⟩ := exists_matroidOpt_eq M f (S.activeSet t)
      have hfgw := claim_f_ge_weight hnr.1 (Finset.Subset.refl st.sol)
      have h4w := claim_four_mul_weight_ge_f hf hnr.1 hOind
        (Finset.Subset.trans hOsub hnr.2.2.2.2.1)
      rw [hOeq] at h4w
      exact ⟨hnr.1.sol_indep, hsub_act, by linarith⟩
    constructor
    · intro alg halg
      rw [PMF.mem_support_pure_iff] at halg
      subst halg
      refine ⟨fun t _ => ⟨(hspec_t t).1, (hspec_t t).2.1⟩, ?_⟩
      rw [isConsistent_iff]
      intro t _
      have h1 : (nonRobustSwap M f SwapState.empty (S.activeSet t)).sol.card ≤ k :=
        hind_card_le _ (hspec_t t).1
      have h2 : (prevAlg (fun s => (nonRobustSwap M f SwapState.empty (S.activeSet s)).sol) t).card
          ≤ k := by
        cases t with
        | zero => simp [prevAlg_zero]
        | succ s' => exact hind_card_le _ (hspec_t s').1
      have hle : (((nonRobustSwap M f SwapState.empty (S.activeSet t)).sol ∆
          prevAlg (fun s => (nonRobustSwap M f SwapState.empty (S.activeSet s)).sol) t).card : ℝ) ≤
          2 * (k : ℝ) := by
        have := card_symmDiff_le_card_add
          (nonRobustSwap M f SwapState.empty (S.activeSet t)).sol
          (prevAlg (fun s => (nonRobustSwap M f SwapState.empty (S.activeSet s)).sol) t)
        have : ((nonRobustSwap M f SwapState.empty (S.activeSet t)).sol ∆
          prevAlg (fun s => (nonRobustSwap M f SwapState.empty (S.activeSet s)).sol) t).card ≤
          2 * k := by omega
        exact_mod_cast this
      have hk_r : (k : ℝ) ≤ (matroidBaseRobust k ε : ℝ) := by exact_mod_cast le_of_lt hk_lt
      have hL_nn : (0 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by positivity
      have hdiv_le : ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ≤
          ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 := by
        rw [div_le_div_iff₀ hε0 (pow_pos hε0 2)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hL_nn
      have hring1 : 2 * (3 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) =
          6 * (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) := by ring
      have hring2 : 144 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 =
          144 * (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2) := by ring
      linarith
    · intro t _
      rw [expectedVal_pure]
      have hopt_nn := matroidOpt_nonneg M (hf.nonneg ∅) (S.activeSet t)
      have hq := (hspec_t t).2.2
      nlinarith

/-- **Theorem 4.8 (verbatim `(1/4 - 7ε)` statement)** (`main.tex:679-681`): Immediate corollary of
`consistentMatroid_approx_and_consistent` matching the headline statement in Section 4. -/
theorem consistentMatroid_approx_seven_eps {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    (hf : IsNormMonoSubmod f) {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrank : M.eRank ≤ (k : ℕ∞)) (S : DynamicStream α n) :
    (∀ alg ∈ (consistentMatroidPMF M f k ε hε0 hε1 S).support,
      (∀ t < n, M.Indep (alg t : Set α) ∧ alg t ⊆ S.activeSet t) ∧
      IsConsistent alg n (144 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ^ 2 + 5)) ∧
    (∀ t < n,
      (1 / 4 - 7 * ε) * matroidOpt M f (S.activeSet t) ≤
        expectedVal (consistentMatroidPMF M f k ε hε0 hε1 S) (fun alg => f (alg t))) := by
  obtain ⟨h1, h2⟩ := consistentMatroid_approx_and_consistent M f hf hε0 hε1 hrank S
  refine ⟨h1, fun t ht => ?_⟩
  have hopt_nn := matroidOpt_nonneg M (hf.nonneg ∅) (S.activeSet t)
  have h3 := h2 t ht
  nlinarith

end MatroidConsistencyAndMain

end

end Papers.arxiv_2606_04946
