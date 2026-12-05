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

public import Papers.arxiv_2606_04946.Defs
public import Papers.arxiv_2606_04946.FeasibleTransition
public import Papers.arxiv_2606_04946.Scheduling
public import Papers.arxiv_2606_04946.MatroidSwapping

/-!
# Dynamic Execution Trace and Invariants for `ConsistentMatroid`

This module formalizes the full dynamic execution of the general framework instantiated with
`Random-Scheduling`, `Robust-Swap`, and `Swap` (`main.tex:500-571`), together with its exact
realization-wise invariants and prefix-expectation freezing lemma.

## Main definitions
* `Papers.arxiv_2606_04946.activeWindowCover`
* `Papers.arxiv_2606_04946.MatroidStepState`
* `Papers.arxiv_2606_04946.stepMatroid`
* `Papers.arxiv_2606_04946.runMatroidPrefix`
* `Papers.arxiv_2606_04946.consistentMatroidPMF`
* `Papers.arxiv_2606_04946.MatroidRunInvariant`

## Main results
* `Papers.arxiv_2606_04946.pred_of_nonTrans_of_inTransWindow`
* `Papers.arxiv_2606_04946.runMatroidPrefix_invariant`
* `Papers.arxiv_2606_04946.expectedVal_runMatroidPrefix_congr_tail`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Sections 3–4).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability
open scoped symmDiff

public section

section ScheduleWindowHelpers

/-- Unique transition start `(i, s₀)` whose window `[s₀, s₀ + winLen i)` covers `s`, if one exists
within `[0, s]`. Returns `none` at non-transition times and at wrapped-before-0 window steps. -/
noncomputable def activeWindowCover (P : ScheduleParams) (τ : Fin P.period) (s : ℕ) :
    Option (ℕ × ℕ) :=
  @dite _ (∃ p : ℕ × ℕ, isTransStart P τ p.1 p.2 ∧ p.2 ≤ s ∧ s < p.2 + P.winLen p.1)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

/-- Characterization of `activeWindowCover P τ s = some (i, s₀)`. -/
theorem activeWindowCover_eq_some_iff (P : ScheduleParams) (τ : Fin P.period) (s i s₀ : ℕ) :
    activeWindowCover P τ s = some (i, s₀) ↔
      isTransStart P τ i s₀ ∧ s₀ ≤ s ∧ s < s₀ + P.winLen i := by
  classical
  unfold activeWindowCover
  constructor
  · intro h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    have hsp := hex.choose_spec
    rw [h] at hsp
    exact hsp
  · rintro ⟨hs₀, hle, hlt⟩
    have hex : ∃ p : ℕ × ℕ, isTransStart P τ p.1 p.2 ∧ p.2 ≤ s ∧ s < p.2 + P.winLen p.1 :=
      ⟨(i, s₀), hs₀, hle, hlt⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    have hsp := hex.choose_spec
    have huniq := schedule_window_intervals_disjoint P τ hsp.1 hs₀ ⟨hsp.2.1, hsp.2.2⟩ ⟨hle, hlt⟩
    exact Prod.ext huniq.1 huniq.2

/-- Characterization of `activeWindowCover P τ s = none`. -/
theorem activeWindowCover_eq_none_iff (P : ScheduleParams) (τ : Fin P.period) (s : ℕ) :
    activeWindowCover P τ s = none ↔
      ∀ i s₀, isTransStart P τ i s₀ → s₀ ≤ s → s₀ + P.winLen i ≤ s := by
  classical
  unfold activeWindowCover
  constructor
  · intro h i s₀ hs₀ hle
    by_contra hlt
    have hex : ∃ p : ℕ × ℕ, isTransStart P τ p.1 p.2 ∧ p.2 ≤ s ∧ s < p.2 + P.winLen p.1 :=
      ⟨(i, s₀), hs₀, hle, Nat.lt_of_not_ge hlt⟩
    simp only [hex, ↓reduceDIte] at h
    cases h
  · intro hall
    have hnot : ¬ ∃ p : ℕ × ℕ, isTransStart P τ p.1 p.2 ∧ p.2 ≤ s ∧ s < p.2 + P.winLen p.1 := by
      rintro ⟨⟨i, s₀⟩, hs₀, hle, hlt⟩
      have := hall i s₀ hs₀ hle
      dsimp only at hlt
      omega
    simp only [hnot, ↓reduceDIte]

/-- A covered time step `s` belongs to the corresponding level's transition window. -/
theorem inLevelWindow_of_activeWindowCover (P : ScheduleParams) (τ : Fin P.period) {s i s₀ : ℕ}
    (hcov : activeWindowCover P τ s = some (i, s₀)) :
    inLevelWindow P τ i s := by
  obtain ⟨⟨hi, j, hj, hu⟩, hle, hlt⟩ := (activeWindowCover_eq_some_iff P τ s i s₀).mp hcov
  have hlt_per : P.baseStart i j + (s - s₀) < P.period := by
    have := P.winLen_lt_delta hi
    have := P.baseStart_add_delta_le_period i hi j hj
    omega
  have hu_s : unshiftedPos P τ s = P.baseStart i j + (s - s₀) := by
    have h := unshiftedPos_add P τ (t := s₀) (δ := s - s₀) (by rw [hu]; exact hlt_per)
    rwa [Nat.add_sub_cancel' hle, hu] at h
  exact ⟨hi, j, hj, by omega, by omega⟩

/-- Every non-transition time has `activeWindowCover = none`. -/
theorem activeWindowCover_of_isNonTrans (P : ScheduleParams) (τ : Fin P.period) {s : ℕ}
    (hnt : isNonTrans P τ s) :
    activeWindowCover P τ s = none := by
  rw [activeWindowCover_eq_none_iff]
  intro i s₀ hs₀ hle
  by_contra hlt
  have hcov : activeWindowCover P τ s = some (i, s₀) :=
    (activeWindowCover_eq_some_iff P τ s i s₀).mpr ⟨hs₀, hle, Nat.lt_of_not_ge hlt⟩
  have hwin := inLevelWindow_of_activeWindowCover P τ hcov
  exact hnt ⟨i, hwin.1, hwin⟩

/-- A transition start `s ∈ T_i` is covered by `(i, s)` itself. -/
theorem activeWindowCover_of_isTransStart (P : ScheduleParams) (τ : Fin P.period) {i s : ℕ}
    (hs : isTransStart P τ i s) :
    activeWindowCover P τ s = some (i, s) :=
  (activeWindowCover_eq_some_iff P τ s i s).mpr ⟨hs, le_rfl, by have := P.winLen_pos i; omega⟩

/-- At a non-transition time `s > 0`, `lastTransBefore` agrees between `s` and `s - 1` (since
`s - 1` cannot be a transition start if it is non-transition). -/
theorem lastTransBefore_pred_of_nonTrans (P : ScheduleParams) (τ : Fin P.period) {i s : ℕ}
    (hs : 0 < s) (hnt : isNonTrans P τ (s - 1)) :
    lastTransBefore P τ i s = lastTransBefore P τ i (s - 1) := by
  have hnot_start : ¬ isTransStart P τ i (s - 1) := by
    intro hts
    have hcov := activeWindowCover_of_isTransStart P τ hts
    exact hnt ⟨i, hts.1, inLevelWindow_of_activeWindowCover P τ hcov⟩
  cases h : lastTransBefore P τ i (s - 1) with
  | none =>
    rw [lastTransBefore_eq_none_iff] at h ⊢
    intro u hu
    by_cases heq : u = s - 1
    · subst heq; exact hnot_start
    · exact h u (by omega)
  | some u =>
    rw [lastTransBefore_eq_some_iff] at h ⊢
    refine ⟨by omega, h.2.1, fun u' hu' hts' => ?_⟩
    by_cases heq : u' = s - 1
    · subst heq; exact False.elim (hnot_start hts')
    · exact h.2.2 u' (by omega) hts'

/-- If `s > 0` is a non-transition time whose predecessor `s - 1` lies in a transition window,
then `s - 1` is the final step of a level-`maxLevel` window: either starting at
`s - P.winLen P.maxLevel` (which equals `lastTransBefore P τ P.maxLevel s`), or wrapped across `0`
(in which case `s < P.winLen P.maxLevel`, `lastTransBefore P τ P.maxLevel s = none`, and
`activeWindowCover P τ (s - 1) = none`). -/
theorem pred_of_nonTrans_of_inTransWindow (P : ScheduleParams) (τ : Fin P.period) {s : ℕ}
    (hs : 0 < s) (hnt : isNonTrans P τ s) (hprev : isInTransWindow P τ (s - 1)) :
    (P.winLen P.maxLevel ≤ s ∧
      isTransStart P τ P.maxLevel (s - P.winLen P.maxLevel) ∧
      lastTransBefore P τ P.maxLevel s = some (s - P.winLen P.maxLevel) ∧
      activeWindowCover P τ (s - 1) = some (P.maxLevel, s - P.winLen P.maxLevel)) ∨
    (s < P.winLen P.maxLevel ∧
      lastTransBefore P τ P.maxLevel s = none ∧
      activeWindowCover P τ (s - 1) = none) := by
  obtain ⟨i, hi, _, j, hj, hlo, hhi⟩ := hprev
  have hwlt := P.winLen_lt_delta hi
  have hper := P.baseStart_add_delta_le_period i hi j hj
  have hu_add : unshiftedPos P τ s = unshiftedPos P τ (s - 1) + 1 := by
    have h := unshiftedPos_add P τ (t := s - 1) (δ := 1) (by omega)
    rwa [Nat.sub_add_cancel hs] at h
  have hend : unshiftedPos P τ s = P.baseStart i j + P.winLen i := by
    by_contra hne
    have hlt : unshiftedPos P τ s < P.baseStart i j + P.winLen i := by omega
    exact hnt ⟨i, hi, hi, j, hj, by omega, hlt⟩
  have hi_eq : i = P.maxLevel := by
    by_contra hne
    have hilt : i < P.maxLevel := lt_of_le_of_ne hi hne
    have hj2 : 2 * j < 2 ^ (i + 1) := by rw [pow_succ]; omega
    have hchild : P.baseStart (i + 1) (2 * j) = P.baseStart i j + P.winLen i :=
      P.baseStart_succ_even i j
    have hwin_next : inLevelWindow P τ (i + 1) s :=
      ⟨by omega, 2 * j, hj2, by omega, by have := P.winLen_pos (i + 1); omega⟩
    exact hnt ⟨i + 1, by omega, hwin_next⟩
  subst hi_eq
  have hblk := lastTransBefore_of_mem_block P τ le_rfl hj
    (by rw [hend]; have := P.winLen_pos P.maxLevel; omega)
    (by rw [hend]; omega)
  have hδ : unshiftedPos P τ s - P.baseStart P.maxLevel j = P.winLen P.maxLevel := by omega
  by_cases hwle : P.winLen P.maxLevel ≤ s
  · left
    have hstart : isTransStart P τ P.maxLevel (s - P.winLen P.maxLevel) := by
      refine ⟨le_rfl, j, hj, ?_⟩
      rw [unshiftedPos_sub P τ hwle (by omega), hend]
      omega
    refine ⟨hwle, hstart, by simpa [hδ] using hblk.1 (by omega), ?_⟩
    exact (activeWindowCover_eq_some_iff P τ (s - 1) P.maxLevel (s - P.winLen P.maxLevel)).mpr
      ⟨hstart, by have := P.winLen_pos P.maxLevel; omega, by omega⟩
  · right
    have hlt : s < P.winLen P.maxLevel := Nat.lt_of_not_ge hwle
    refine ⟨hlt, by simpa [hδ] using hblk.2 (by omega), ?_⟩
    rw [activeWindowCover_eq_none_iff]
    intro i' s₀ hs₀ hs₀_le
    by_contra hcov_lt
    have hcov : activeWindowCover P τ (s - 1) = some (i', s₀) :=
      (activeWindowCover_eq_some_iff P τ (s - 1) i' s₀).mpr
        ⟨hs₀, hs₀_le, Nat.lt_of_not_ge hcov_lt⟩
    have hwin' := inLevelWindow_of_activeWindowCover P τ hcov
    have hi'_eq : i' = P.maxLevel :=
      schedule_windows_disjoint P τ hwin' ⟨le_rfl, j, hj, hlo, hhi⟩
    subst hi'_eq
    have hnone : lastTransBefore P τ P.maxLevel s = none := by simpa [hδ] using hblk.2 (by omega)
    exact (lastTransBefore_eq_none_iff P τ P.maxLevel s).mp hnone s₀ (by omega) hs₀

/-- In a wrapped-before-0 window (where `s < P.winLen i` and `lastTransBefore P τ i s = none`
along with `∀ u < s, isInTransWindow P τ u`), `activeWindowCover P τ (s - 1) = none`. -/
theorem activeWindowCover_none_of_wrapped_pred (P : ScheduleParams) (τ : Fin P.period)
    {i s : ℕ} (hs : 0 < s) (hi : i < P.maxLevel)
    (ht : isTransStart P τ (i + 1) s) (hlast : lastTransBefore P τ i s = none) :
    activeWindowCover P τ (s - 1) = none := by
  obtain ⟨_, j, hj, hu⟩ := ht
  by_cases hodd : j % 2 = 1
  · have hge1 : 1 ≤ P.baseStart (i + 1) j := P.baseStart_succ_pos_of_mod_one i j hodd
    have hpred : unshiftedPos P τ (s - 1) = P.baseStart (i + 1) j - 1 := by
      rw [unshiftedPos_sub P τ (by omega) (by omega), hu]
    have hnt_pred : isNonTrans P τ (s - 1) := by
      apply isNonTrans_of_not_isBaseTrans
      rw [hpred]
      exact P.pred_baseStart_odd_not_baseTrans (by omega) hj hodd
    exact activeWindowCover_of_isNonTrans P τ hnt_pred
  · have heven : j % 2 = 0 := by omega
    have hu_eq : P.baseStart (i + 1) j = P.baseStart i (j / 2) + P.winLen i :=
      P.baseStart_succ_of_mod_zero i j heven
    have hj2 : j / 2 < 2 ^ i := by rw [pow_succ] at hj; omega
    have hpred : unshiftedPos P τ (s - 1) = P.baseStart i (j / 2) + P.winLen i - 1 := by
      rw [unshiftedPos_sub P τ (by omega) (by rw [hu, hu_eq]; have := P.winLen_pos i; omega),
        hu, hu_eq]
    have hwin_pred : inLevelWindow P τ i (s - 1) :=
      ⟨le_of_lt hi, j / 2, hj2, by have := P.winLen_pos i; omega, by have := P.winLen_pos i; omega⟩
    rw [activeWindowCover_eq_none_iff]
    intro i' s₀ hs₀ hs₀_le
    by_contra hcov_lt
    have hcov : activeWindowCover P τ (s - 1) = some (i', s₀) :=
      (activeWindowCover_eq_some_iff P τ (s - 1) i' s₀).mpr
        ⟨hs₀, hs₀_le, Nat.lt_of_not_ge hcov_lt⟩
    have hwin' := inLevelWindow_of_activeWindowCover P τ hcov
    have hi'_eq : i' = i := schedule_windows_disjoint P τ hwin' hwin_pred
    subst hi'_eq
    exact (lastTransBefore_eq_none_iff P τ i' s).mp hlast s₀ (by omega) hs₀

end ScheduleWindowHelpers

section MatroidExecution

variable {α : Type*} [DecidableEq α]

/-- Total wrapper around `chunkedTransition` avoiding proof fields in `MatroidStepState`.
On independent `A, B`, it equals `chunkedTransition M hA hB L j`. -/
noncomputable def safeChunkedTransition (M : Matroid α) (A B : Finset α) (L j : ℕ) : Finset α :=
  @dite _ (M.Indep (A : Set α) ∧ M.Indep (B : Set α)) (Classical.propDecidable _)
    (fun h => chunkedTransition M h.1 h.2 L j) (fun _ => ∅)

theorem safeChunkedTransition_eq (M : Matroid α) {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α)) (L j : ℕ) :
    safeChunkedTransition M A B L j = chunkedTransition M hA hB L j := by
  simp only [safeChunkedTransition, hA, hB, and_self, ↓reduceDIte]

/-- State maintained across steps `0, 1, ..., n - 1` of a fixed-schedule `ConsistentMatroid`
execution: stored `(SwapState, remainingCandidates)` at every past transition start and the
dynamic output sequence `alg`. -/
structure MatroidStepState (α : Type*) where
  /-- Saved output `(st, C)` of `Robust-Swap` at each past transition start `s`. -/
  robustOut : ℕ → Option (SwapState α × Finset α)
  /-- Maintained feasible solution `ALG_s` at each time step `s`. -/
  alg : ℕ → Finset α

/-- Initial empty trace state before step `0`. -/
def MatroidStepState.empty : MatroidStepState α where
  robustOut := fun _ => none
  alg := fun _ => ∅

/-- Look up the stored `(st, C)` and active set `X` at an optional reference time `t'`, defaulting
to `(SwapState.empty, ∅, ∅)` when `t' = none` (`main.tex:490`). -/
@[expose] noncomputable def lookupRobustRef {n : ℕ} (S : DynamicStream α n)
    (robustOut : ℕ → Option (SwapState α × Finset α)) (t' : Option ℕ) :
    SwapState α × Finset α × Finset α :=
  match t' with
  | none => (SwapState.empty, ∅, ∅)
  | some u =>
    match robustOut u with
    | none => (SwapState.empty, ∅, ∅)
    | some (st, C) => (st, C, S.activeSet u)

@[simp] theorem lookupRobustRef_none {n : ℕ} (S : DynamicStream α n)
    (robustOut : ℕ → Option (SwapState α × Finset α)) :
    lookupRobustRef S robustOut none = (SwapState.empty, ∅, ∅) := rfl

theorem lookupRobustRef_some_eq {n : ℕ} (S : DynamicStream α n)
    (robustOut : ℕ → Option (SwapState α × Finset α)) {u : ℕ} {p : SwapState α × Finset α}
    (h : robustOut u = some p) :
    lookupRobustRef S robustOut (some u) = (p.1, p.2, S.activeSet u) := by
  simp [lookupRobustRef, h]

theorem lookupRobustRef_congr {n : ℕ} (S : DynamicStream α n)
    {rob₁ rob₂ : ℕ → Option (SwapState α × Finset α)} {t' : Option ℕ}
    (h : ∀ u, t' = some u → rob₁ u = rob₂ u) :
    lookupRobustRef S rob₁ t' = lookupRobustRef S rob₂ t' := by
  cases t' with
  | none => rfl
  | some u => simp [lookupRobustRef, h u rfl]

/-- Temporary non-robust swap state `ALG_s^T` computed at a non-transition step `s`. -/
@[expose] noncomputable def matroidTempState {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ)
    (robustOut : ℕ → Option (SwapState α × Finset α)) (s : ℕ) : SwapState α :=
  let t' := lastTransBefore P τ P.maxLevel s
  let ref := lookupRobustRef S robustOut t'
  nonRobustSwap M f ref.1 (S.activeSet s \ (ref.2.2 \ ref.2.1))

/-- Single dynamic step `s` of `ConsistentMatroid` under fixed schedule `(P, τ)`
(`main.tex:508-523`). -/
@[expose] noncomputable def stepMatroid {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (s : ℕ)
    (state : MatroidStepState α) : PMF (MatroidStepState α) :=
  match activeWindowCover P τ s with
  | none =>
    if isNonTrans P τ s then
      let stTemp := matroidTempState P τ S M f state.robustOut s
      PMF.pure
        { robustOut := state.robustOut
          alg := Function.update state.alg s (stTemp.sol ∩ S.activeSet s) }
    else
      PMF.pure
        { robustOut := state.robustOut
          alg := Function.update state.alg s ∅ }
  | some (i, s₀) =>
    if s = s₀ then
      let t' := if i = 0 then none else lastTransBefore P τ (i - 1) s
      let ref := lookupRobustRef S state.robustOut t'
      let cand := S.activeSet s \ (ref.2.2 \ ref.2.1)
      let A := prevAlg state.alg s
      (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand).map fun p =>
        let B := p.1.sol ∩ S.activeSet s
        let algS := safeChunkedTransition M A B (P.winLen i) 0 ∩ S.activeSet s
        { robustOut := Function.update state.robustOut s (some p)
          alg := Function.update state.alg s algS }
    else
      let A := prevAlg state.alg s₀
      let B := match state.robustOut s₀ with
        | some p => p.1.sol ∩ S.activeSet s₀
        | none => ∅
      let algS := safeChunkedTransition M A B (P.winLen i) (s - s₀) ∩ S.activeSet s
      PMF.pure
        { robustOut := state.robustOut
          alg := Function.update state.alg s algS }

theorem stepMatroid_of_transStart {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ)
    {i u : ℕ} (hstart : isTransStart P τ i u) (prev : MatroidStepState α) :
    stepMatroid P τ S M f ε u prev =
      let t' := if i = 0 then none else lastTransBefore P τ (i - 1) u
      let ref := lookupRobustRef S prev.robustOut t'
      let cand := S.activeSet u \ (ref.2.2 \ ref.2.1)
      (robustSwapPMF M f ((P.d i : ℝ) / ε) ref.1 cand).map fun p =>
        let B := p.1.sol ∩ S.activeSet u
        let algS := safeChunkedTransition M (prevAlg prev.alg u) B (P.winLen i) 0 ∩ S.activeSet u
        { robustOut := Function.update prev.robustOut u (some p)
          alg := Function.update prev.alg u algS } := by
  simp [stepMatroid, activeWindowCover_of_isTransStart P τ hstart]

/-- Distribution over `MatroidStepState` after processing the first `m` stream steps
(`0, ..., m - 1`) under fixed schedule `(P, τ)`. -/
@[expose] noncomputable def runMatroidPrefix {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) :
    ℕ → PMF (MatroidStepState α)
  | 0 => PMF.pure MatroidStepState.empty
  | m + 1 => (runMatroidPrefix P τ S M f ε m).bind (stepMatroid P τ S M f ε m)

theorem runMatroidPrefix_succ {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (m : ℕ) :
    runMatroidPrefix P τ S M f ε (m + 1) =
      (runMatroidPrefix P τ S M f ε m).bind (stepMatroid P τ S M f ε m) := rfl

/-- Full dynamic `ConsistentMatroid` algorithm distribution over output sequences `ℕ → Finset α`
(Section 4, `main.tex:530-690`). When `matroidBaseRobust k ε ≤ k`, samples a random cyclic shift
from `randomSchedulingPMF (matroidScheduleParams k ε ...)` and runs `runMatroidPrefix`; in the
small-rank regime `k < matroidBaseRobust k ε`, runs deterministic `Swap` from `∅` at each step. -/
@[expose] noncomputable def consistentMatroidPMF {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (S : DynamicStream α n) :
    PMF (ℕ → Finset α) :=
  if hk : matroidBaseRobust k ε ≤ k then
    let P := matroidScheduleParams k ε hε0 hε1 hk
    (randomSchedulingPMF P).bind fun τ =>
      (runMatroidPrefix P τ S M f ε n).map (fun st => st.alg)
  else
    PMF.pure (fun t => (nonRobustSwap M f SwapState.empty (S.activeSet t)).sol)

theorem consistentMatroidPMF_of_ge {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (S : DynamicStream α n)
    (hk : matroidBaseRobust k ε ≤ k) :
    consistentMatroidPMF M f k ε hε0 hε1 S =
      let P := matroidScheduleParams k ε hε0 hε1 hk
      (randomSchedulingPMF P).bind fun τ =>
        (runMatroidPrefix P τ S M f ε n).map (fun st => st.alg) := by
  simp only [consistentMatroidPMF, hk, ↓reduceDIte]

theorem consistentMatroidPMF_of_lt {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (S : DynamicStream α n)
    (hk : ¬ matroidBaseRobust k ε ≤ k) :
    consistentMatroidPMF M f k ε hε0 hε1 S =
      PMF.pure (fun t => (nonRobustSwap M f SwapState.empty (S.activeSet t)).sol) := by
  simp only [consistentMatroidPMF, hk, ↓reduceDIte]

theorem support_stepMatroid_finite {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (s : ℕ)
    (state : MatroidStepState α) :
    (stepMatroid P τ S M f ε s state).support.Finite := by
  unfold stepMatroid
  cases activeWindowCover P τ s with
  | none =>
    dsimp only
    by_cases hnt : isNonTrans P τ s
    · simp only [hnt, ↓reduceIte]; exact support_pure_finite _
    · simp only [hnt, ↓reduceIte]; exact support_pure_finite _
  | some p =>
    rcases p with ⟨i, s₀⟩
    dsimp only
    by_cases heq : s = s₀
    · simp only [heq, ↓reduceIte]
      exact support_map_finite (support_robustSwapPMF_finite _ _ _ _ _) _
    · simp only [heq, ↓reduceIte]
      exact support_pure_finite _

theorem support_runMatroidPrefix_finite {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (m : ℕ) :
    (runMatroidPrefix P τ S M f ε m).support.Finite := by
  induction m with
  | zero => exact support_pure_finite _
  | succ m ih =>
    exact support_bind_finite ih (fun st _ => support_stepMatroid_finite P τ S M f ε m st)

theorem support_consistentMatroidPMF_finite {n : ℕ} (M : Matroid α) (f : Finset α → ℝ)
    (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (S : DynamicStream α n) :
    (consistentMatroidPMF M f k ε hε0 hε1 S).support.Finite := by
  unfold consistentMatroidPMF
  split_ifs with hk
  · exact support_bind_finite (support_randomSchedulingPMF_finite _) fun τ _ =>
      support_map_finite (support_runMatroidPrefix_finite _ τ S M f ε n) _
  · exact support_pure_finite _

/-- `stepMatroid` at step `s` preserves `robustOut u` and `alg u` for all `u < s`. -/
theorem stepMatroid_preserves_lt {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (s : ℕ)
    {state state' : MatroidStepState α}
    (hsupp : state' ∈ (stepMatroid P τ S M f ε s state).support) :
    (∀ u < s, state'.robustOut u = state.robustOut u) ∧
    (∀ u < s, state'.alg u = state.alg u) := by
  unfold stepMatroid at hsupp
  cases hcov : activeWindowCover P τ s with
  | none =>
    rw [hcov] at hsupp
    dsimp only at hsupp
    split_ifs at hsupp
    · rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
    · rw [PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
  | some p =>
    rcases p with ⟨i, s₀⟩
    rw [hcov] at hsupp
    dsimp only at hsupp
    by_cases heq : s = s₀
    · have hs₀_eq : s₀ = s := heq.symm
      subst hs₀_eq
      simp only [↓reduceIte, PMF.mem_support_map_iff] at hsupp
      obtain ⟨q, _, rfl⟩ := hsupp
      exact ⟨fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _,
        fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
    · simp only [heq, ↓reduceIte, PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩

/-- Prefix-expectation freezing lemma: if `g : MatroidStepState α → ℝ` depends only on `robustOut`
and `alg` at times strictly before `m`, then its expectation under `runMatroidPrefix ... m'` is
identical to its expectation under `runMatroidPrefix ... m` for all `m' ≥ m`. -/
theorem expectedVal_runMatroidPrefix_congr_tail {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ)
    {m m' : ℕ} (hmm' : m ≤ m') (g : MatroidStepState α → ℝ)
    (hg : ∀ st₁ st₂ : MatroidStepState α,
      (∀ u < m, st₁.robustOut u = st₂.robustOut u) →
      (∀ u < m, st₁.alg u = st₂.alg u) → g st₁ = g st₂) :
    expectedVal (runMatroidPrefix P τ S M f ε m') g =
      expectedVal (runMatroidPrefix P τ S M f ε m) g := by
  induction m', hmm' using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [runMatroidPrefix, expectedVal_bind (support_runMatroidPrefix_finite _ _ _ _ _ _ k)
      (fun st _ => support_stepMatroid_finite _ _ _ _ _ _ k st)]
    have hstep : ∀ st ∈ (runMatroidPrefix P τ S M f ε k).support,
        expectedVal (stepMatroid P τ S M f ε k st) g = g st := by
      intro st _
      have hfin := support_stepMatroid_finite P τ S M f ε k st
      rw [← expectedVal_const hfin (g st)]
      apply expectedVal_congr hfin
      intro st' hst'
      obtain ⟨hr, ha⟩ := stepMatroid_preserves_lt P τ S M f ε k hst'
      exact hg st' st (fun u hu => hr u (lt_of_lt_of_le hu hk))
        (fun u hu => ha u (lt_of_lt_of_le hu hk))
    rw [expectedVal_congr (support_runMatroidPrefix_finite _ _ _ _ _ _ k) hstep, ih]

/-- Comprehensive realization-wise invariant maintained by `runMatroidPrefix P τ S M f ε m` on
every state in its support. -/
structure MatroidRunInvariant {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (ε : ℝ) (m : ℕ)
    (state : MatroidStepState α) : Prop where
  /-- Every maintained solution `ALG_u` (`u < m`) is matroid-independent. -/
  alg_indep : ∀ u < m, M.Indep (state.alg u : Set α)
  /-- Every maintained solution `ALG_u` (`u < m`) consists only of active elements `X_u`. -/
  alg_subset_active : ∀ u < m, state.alg u ⊆ S.activeSet u
  /-- Exact specification of every past transition start `u < m` at level `i`. -/
  robust_spec : ∀ u < m, ∀ i, isTransStart P τ i u →
    ∃ p : SwapState α × Finset α,
      state.robustOut u = some p ∧
      SwapInvariant M f p.1 ∧
      (p.2.card : ℝ) < (P.d i : ℝ) / ε ∧
      Disjoint p.2 p.1.added ∧
      (∀ x ∈ p.1.added, ∀ s, u ≤ s → x ∈ S.activeSet s → x ∈ S.activeSet u) ∧
      S.activeSet u \ p.2 ⊆ p.1.added ∪ p.1.rejected ∧
      (let t' := if i = 0 then none else lastTransBefore P τ (i - 1) u
       let ref := lookupRobustRef S state.robustOut t'
       let cand := S.activeSet u \ (ref.2.2 \ ref.2.1)
       ref.1.added ⊆ p.1.added ∧
       p.1.added \ ref.1.added ⊆ cand ∧
       ref.1.rejected ⊆ p.1.rejected ∧
       (∀ x ∈ ref.1.added, p.1.weight x = ref.1.weight x) ∧
       (p.1.sol ∆ ref.1.sol).card ≤ 2 * cand.card)
  /-- Exact output formula at every past non-transition step `u < m`. -/
  alg_nonTrans : ∀ u < m, isNonTrans P τ u →
    state.alg u = (matroidTempState P τ S M f state.robustOut u).sol ∩ S.activeSet u
  /-- Exact output formula at every past covered transition-window step `u < m`. -/
  alg_covered : ∀ u < m, ∀ i s₀, activeWindowCover P τ u = some (i, s₀) →
    ∃ p : SwapState α × Finset α,
      state.robustOut s₀ = some p ∧
      state.alg u = safeChunkedTransition M (prevAlg state.alg s₀)
        (p.1.sol ∩ S.activeSet s₀) (P.winLen i) (u - s₀) ∩ S.activeSet u
  /-- Exact output formula at every past wrapped-before-0 transition-window step `u < m`. -/
  alg_wrapped : ∀ u < m, ¬ isNonTrans P τ u → activeWindowCover P τ u = none →
    state.alg u = ∅

/-- Helper extracting `lookupRobustRef` invariants from `MatroidRunInvariant` for any reference
`t'` equal to `none` or `lastTransBefore P τ j s` with `s ≤ m`. -/
theorem lookupRobustRef_inv {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {ε : ℝ} {m : ℕ}
    {state : MatroidStepState α} (hinv : MatroidRunInvariant P τ S M f ε m state)
    {s : ℕ} (hs : s ≤ m) (t' : Option ℕ)
    (ht' : match t' with
      | none => True
      | some u => u < s ∧ ∃ j, isTransStart P τ j u) :
    let ref := lookupRobustRef S state.robustOut t'
    SwapInvariant M f ref.1 ∧
    Disjoint ref.2.1 ref.1.added ∧
    (∀ x ∈ ref.1.added, ∀ s', s ≤ s' → x ∈ S.activeSet s' → x ∈ ref.2.2) ∧
    ref.2.2 \ ref.2.1 ⊆ ref.1.added ∪ ref.1.rejected ∧
    Disjoint (S.activeSet s \ (ref.2.2 \ ref.2.1)) ref.1.added := by
  cases t' with
  | none =>
    simp only [lookupRobustRef, Finset.sdiff_empty]
    refine ⟨swapInvariant_empty hf, Finset.disjoint_empty_left _, by simp,
      by simp, Finset.disjoint_empty_right _⟩
  | some u =>
    obtain ⟨hus, j, hju⟩ := ht'
    obtain ⟨p, hp_eq, hp_inv, _, hp_disj, hp_act, hp_cov, _⟩ :=
      hinv.robust_spec u (lt_of_lt_of_le hus hs) j hju
    simp only [lookupRobustRef, hp_eq]
    refine ⟨hp_inv, hp_disj,
      fun x hx s' hs' hx' => hp_act x hx s' (le_trans (le_of_lt hus) hs') hx',
      hp_cov, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx_cand hx_add
    rw [Finset.mem_sdiff] at hx_cand
    have hx_u : x ∈ S.activeSet u := hp_act x hx_add s (le_of_lt hus) hx_cand.1
    have hx_not_C : x ∉ p.2 := Finset.disjoint_right.mp hp_disj hx_add
    exact hx_cand.2 (Finset.mem_sdiff.mpr ⟨hx_u, hx_not_C⟩)

/-- `prevAlg state.alg u` is matroid-independent whenever `u ≤ m` under `MatroidRunInvariant`. -/
theorem prevAlg_indep_of_inv {n : ℕ} {P : ScheduleParams} {τ : Fin P.period}
    {S : DynamicStream α n} {M : Matroid α} {f : Finset α → ℝ} {ε : ℝ} {m : ℕ}
    {state : MatroidStepState α} (hinv : MatroidRunInvariant P τ S M f ε m state)
    {u : ℕ} (hu : u ≤ m) :
    M.Indep (prevAlg state.alg u : Set α) := by
  cases u with
  | zero => simp [prevAlg_zero]
  | succ t => exact hinv.alg_indep t (by omega)

/-- Preservation of `MatroidRunInvariant` across every realization of `runMatroidPrefix`. -/
theorem runMatroidPrefix_invariant {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (M : Matroid α) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    {state : MatroidStepState α} (hsupp : state ∈ (runMatroidPrefix P τ S M f ε m).support) :
    MatroidRunInvariant P τ S M f ε m state := by
  induction m generalizing state with
  | zero =>
    rw [runMatroidPrefix, PMF.mem_support_pure_iff] at hsupp
    subst hsupp
    exact
      { alg_indep := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_subset_active := fun _ h => absurd h (Nat.not_lt_zero _)
        robust_spec := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_nonTrans := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_covered := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_wrapped := fun _ h => absurd h (Nat.not_lt_zero _) }
  | succ m ih =>
    rw [runMatroidPrefix, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨prev, hprev_supp, hstep_supp⟩ := hsupp
    have hinv := ih hprev_supp
    obtain ⟨hpres_rob, hpres_alg⟩ := stepMatroid_preserves_lt P τ S M f ε m hstep_supp
    have hprev_lookup_eq : ∀ u < m, ∀ t' : Option ℕ,
        (match t' with | none => True | some w => w < u) →
        lookupRobustRef S state.robustOut t' = lookupRobustRef S prev.robustOut t' := by
      intro u hu t' ht'
      cases t' with
      | none => rfl
      | some w =>
        simp only [lookupRobustRef]
        rw [hpres_rob w (lt_trans ht' hu)]
    have hprev_alg_eq : ∀ u ≤ m, prevAlg state.alg u = prevAlg prev.alg u := by
      intro u hu
      cases u with
      | zero => rfl
      | succ t => exact hpres_alg t (by omega)
    have hprev_temp_eq : ∀ u < m,
        matroidTempState P τ S M f state.robustOut u =
          matroidTempState P τ S M f prev.robustOut u := by
      intro u hu
      dsimp only [matroidTempState]
      have hlu := hprev_lookup_eq u hu (lastTransBefore P τ P.maxLevel u) (by
        cases hlt : lastTransBefore P τ P.maxLevel u with
        | none => trivial
        | some w => exact ((lastTransBefore_eq_some_iff P τ P.maxLevel u w).mp hlt).1)
      rw [hlu]
    have hold_robust : ∀ u < m, ∀ i, isTransStart P τ i u →
        ∃ p : SwapState α × Finset α,
          state.robustOut u = some p ∧
          SwapInvariant M f p.1 ∧
          (p.2.card : ℝ) < (P.d i : ℝ) / ε ∧
          Disjoint p.2 p.1.added ∧
          (∀ x ∈ p.1.added, ∀ s, u ≤ s → x ∈ S.activeSet s → x ∈ S.activeSet u) ∧
          S.activeSet u \ p.2 ⊆ p.1.added ∪ p.1.rejected ∧
          (let t' := if i = 0 then none else lastTransBefore P τ (i - 1) u
           let ref := lookupRobustRef S state.robustOut t'
           let cand := S.activeSet u \ (ref.2.2 \ ref.2.1)
           ref.1.added ⊆ p.1.added ∧
           p.1.added \ ref.1.added ⊆ cand ∧
           ref.1.rejected ⊆ p.1.rejected ∧
           (∀ x ∈ ref.1.added, p.1.weight x = ref.1.weight x) ∧
           (p.1.sol ∆ ref.1.sol).card ≤ 2 * cand.card) := by
      intro u hu i hiu
      obtain ⟨p, hp_eq, h1, h2, h3, h4, h5, h6⟩ := hinv.robust_spec u hu i hiu
      have hlu := hprev_lookup_eq u hu (if i = 0 then none else lastTransBefore P τ (i - 1) u) (by
        split_ifs
        · trivial
        · cases hlt : lastTransBefore P τ (i - 1) u with
          | none => trivial
          | some w => exact ((lastTransBefore_eq_some_iff P τ (i - 1) u w).mp hlt).1)
      refine ⟨p, by rw [hpres_rob u hu, hp_eq], h1, h2, h3, h4, h5, ?_⟩
      simpa only [hlu] using h6
    have hold_alg_nonTrans : ∀ u < m, isNonTrans P τ u →
        state.alg u = (matroidTempState P τ S M f state.robustOut u).sol ∩ S.activeSet u := by
      intro u hu hnt
      rw [hpres_alg u hu, hprev_temp_eq u hu]
      exact hinv.alg_nonTrans u hu hnt
    have hold_alg_covered : ∀ u < m, ∀ i s₀, activeWindowCover P τ u = some (i, s₀) →
        ∃ p : SwapState α × Finset α,
          state.robustOut s₀ = some p ∧
          state.alg u = safeChunkedTransition M (prevAlg state.alg s₀)
            (p.1.sol ∩ S.activeSet s₀) (P.winLen i) (u - s₀) ∩ S.activeSet u := by
      intro u hu i s₀ hcov
      have hs₀_le : s₀ ≤ u := ((activeWindowCover_eq_some_iff P τ u i s₀).mp hcov).2.1
      obtain ⟨p, hp_eq, halg⟩ := hinv.alg_covered u hu i s₀ hcov
      exact ⟨p, by rw [hpres_rob s₀ (lt_of_le_of_lt hs₀_le hu), hp_eq], by
        rw [hpres_alg u hu, hprev_alg_eq s₀ (le_of_lt (lt_of_le_of_lt hs₀_le hu)), halg]⟩
    have hold_alg_wrapped : ∀ u < m, ¬ isNonTrans P τ u → activeWindowCover P τ u = none →
        state.alg u = ∅ := by
      intro u hu hnt hcov
      rw [hpres_alg u hu]
      exact hinv.alg_wrapped u hu hnt hcov
    -- Now case split on `stepMatroid` at step `m`
    unfold stepMatroid at hstep_supp
    cases hcov_m : activeWindowCover P τ m with
    | none =>
      rw [hcov_m] at hstep_supp
      dsimp only at hstep_supp
      have hnot_start_m : ∀ i, ¬ isTransStart P τ i m := by
        intro i hts
        have := activeWindowCover_of_isTransStart P τ hts
        rw [hcov_m] at this
        cases this
      by_cases hnt_m : isNonTrans P τ m
      · simp only [hnt_m, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        have hlt_ref : match lastTransBefore P τ P.maxLevel m with
            | none => True
            | some w => w < m ∧ ∃ j, isTransStart P τ j w := by
          cases h : lastTransBefore P τ P.maxLevel m with
          | none => trivial
          | some w =>
            have hs := (lastTransBefore_eq_some_iff P τ P.maxLevel m w).mp h
            exact ⟨hs.1, P.maxLevel, hs.2.1⟩
        obtain ⟨hinv_ref, _, _, _, hdisj_ref⟩ := lookupRobustRef_inv hf hinv le_rfl _ hlt_ref
        have hspec_nr := nonRobustSwap_spec hf hinv_ref hdisj_ref
        have hind_m : M.Indep
            (((matroidTempState P τ S M f prev.robustOut m).sol ∩ S.activeSet m : Finset α) :
              Set α) :=
          hspec_nr.1.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
        refine
          { alg_indep := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_indep u hlt
              · simp only [Function.update_self]; exact hind_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.inter_subset_right
            robust_spec := fun u hu i hiu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_robust u hlt i hiu
              · exact False.elim (hnot_start_m i hiu)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_nonTrans u hlt hnt
              · simp only [Function.update_self]
            alg_covered := fun u hu i s₀ hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_covered u hlt i s₀ hcov
              · rw [hcov_m] at hcov; cases hcov
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_wrapped u hlt hnt hcov
              · exact False.elim (hnt hnt_m) }
      · simp only [hnt_m, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        refine
          { alg_indep := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_indep u hlt
              · simp only [Function.update_self, Finset.coe_empty, M.empty_indep]
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self, Finset.empty_subset]
            robust_spec := fun u hu i hiu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_robust u hlt i hiu
              · exact False.elim (hnot_start_m i hiu)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_nonTrans u hlt hnt
              · exact False.elim (hnt_m hnt)
            alg_covered := fun u hu i s₀ hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_covered u hlt i s₀ hcov
              · rw [hcov_m] at hcov; cases hcov
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_wrapped u hlt hnt hcov
              · simp only [Function.update_self] }
    | some q =>
      rcases q with ⟨i, s₀⟩
      rw [hcov_m] at hstep_supp
      dsimp only at hstep_supp
      obtain ⟨hs₀_start, hs₀_le, hs₀_lt⟩ := (activeWindowCover_eq_some_iff P τ m i s₀).mp hcov_m
      have hnot_nt_m : ¬ isNonTrans P τ m := by
        intro hnt
        have hnone := activeWindowCover_of_isNonTrans P τ hnt
        rw [hcov_m] at hnone
        cases hnone
      by_cases hms₀ : m = s₀
      · subst s₀
        simp only [↓reduceIte, PMF.mem_support_map_iff] at hstep_supp
        obtain ⟨p, hp_supp, rfl⟩ := hstep_supp
        let t' : Option ℕ := if i = 0 then none else lastTransBefore P τ (i - 1) m
        have ht'_spec : match t' with
            | none => True
            | some w => w < m ∧ ∃ j, isTransStart P τ j w := by
          change match (if i = 0 then none else lastTransBefore P τ (i - 1) m) with
            | none => True | some w => w < m ∧ ∃ j, isTransStart P τ j w
          by_cases hi0 : i = 0
          · simp only [hi0, ↓reduceIte]
          · simp only [hi0, ↓reduceIte]
            cases h : lastTransBefore P τ (i - 1) m with
            | none => trivial
            | some w =>
              have hs := (lastTransBefore_eq_some_iff P τ (i - 1) m w).mp h
              exact ⟨hs.1, i - 1, hs.2.1⟩
        obtain ⟨hinv_ref, hdisj_Cref, hact_ref, hcov_ref, hdisj_cand⟩ :=
          lookupRobustRef_inv hf hinv le_rfl t' ht'_spec
        have hthresh : 0 < (P.d i : ℝ) / ε :=
          div_pos (by exact_mod_cast P.d_pos i) hε
        obtain ⟨hp_inv, hp_Csub, hp_Clt, hp_add_sub, hp_add_sdiff, hp_rej_sub, hp_proc,
            hp_wt, hp_stab⟩ :=
          robustSwapPMF_spec hf hthresh hinv_ref hdisj_cand hp_supp
        have hp_disj_C : Disjoint p.2 p.1.added := by
          rw [Finset.disjoint_left]
          intro x hxC hxadd
          by_cases hxold : x ∈ (lookupRobustRef S prev.robustOut t').1.added
          · exact Finset.disjoint_left.mp hdisj_cand (hp_Csub hxC) hxold
          · have hmem := hp_add_sdiff (Finset.mem_sdiff.mpr ⟨hxadd, hxold⟩)
            exact (Finset.mem_sdiff.mp hmem).2 hxC
        have hp_act : ∀ x ∈ p.1.added, ∀ s, m ≤ s → x ∈ S.activeSet s → x ∈ S.activeSet m := by
          intro x hx s hms hxs
          by_cases hxold : x ∈ (lookupRobustRef S prev.robustOut t').1.added
          · cases ht'_eq : t' with
            | none =>
              rw [ht'_eq] at hxold
              simp [lookupRobustRef] at hxold
            | some w =>
              have hws : w < m := by
                have htmp : match some w with
                    | none => True | some w => w < m ∧ ∃ j, isTransStart P τ j w :=
                  ht'_eq ▸ ht'_spec
                exact htmp.1
              have hxw : x ∈ S.activeSet w := by
                have h := hact_ref x hxold s hms hxs
                rw [ht'_eq] at h
                cases hrw : prev.robustOut w with
                | none =>
                  rw [ht'_eq, lookupRobustRef, hrw] at hxold
                  simp at hxold
                | some q =>
                  simpa [lookupRobustRef, hrw] using h
              exact S.mem_activeSet_of_le_of_le (le_of_lt hws) hms hxw hxs
          · have hmem := hp_add_sdiff (Finset.mem_sdiff.mpr ⟨hx, hxold⟩)
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hmem).1).1
        have hp_cov : S.activeSet m \ p.2 ⊆ p.1.added ∪ p.1.rejected := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          set ref := lookupRobustRef S prev.robustOut t'
          by_cases hxref : x ∈ ref.2.2 \ ref.2.1
          · have hxprev := hcov_ref hxref
            rw [Finset.mem_union] at hxprev ⊢
            exact hxprev.elim (fun h => Or.inl (hp_add_sub h)) (fun h => Or.inr (hp_rej_sub h))
          · exact hp_proc (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxref⟩, hx.2⟩)
        have hA_ind : M.Indep (prevAlg prev.alg m : Set α) := prevAlg_indep_of_inv hinv le_rfl
        have hB_ind : M.Indep ((p.1.sol ∩ S.activeSet m : Finset α) : Set α) :=
          hp_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
        have hind_m : M.Indep
            ((safeChunkedTransition M (prevAlg prev.alg m) (p.1.sol ∩ S.activeSet m)
                (P.winLen i) 0 ∩ S.activeSet m : Finset α) : Set α) := by
          rw [safeChunkedTransition_eq M hA_ind hB_ind]
          exact (chunkedTransition_indep M hA_ind hB_ind (P.winLen_pos i) (P.winLen_pos i)).subset
            (by norm_cast; exact Finset.inter_subset_left)
        have hlu_m : lookupRobustRef S (Function.update prev.robustOut m (some p)) t' =
            lookupRobustRef S prev.robustOut t' := by
          cases ht'_eq : t' with
          | none => rfl
          | some w =>
            have hwm : w < m := by
              have htmp : match some w with
                  | none => True | some w => w < m ∧ ∃ j, isTransStart P τ j w :=
                ht'_eq ▸ ht'_spec
              exact htmp.1
            simp only [lookupRobustRef, Function.update_of_ne (Nat.ne_of_lt hwm)]
        refine
          { alg_indep := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_indep u hlt
              · simp only [Function.update_self]; exact hind_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.inter_subset_right
            robust_spec := fun u hu i' hiu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_robust u hlt i' hiu
              · have hi_eq : i' = i :=
                  (schedule_window_intervals_disjoint P τ hiu hs₀_start
                    ⟨le_rfl, by have := P.winLen_pos i'; omega⟩
                    ⟨le_rfl, by have := P.winLen_pos i; omega⟩).1
                subst hi_eq
                refine ⟨p, by simp, hp_inv, hp_Clt, hp_disj_C, hp_act, hp_cov, ?_⟩
                dsimp only
                rw [hlu_m]
                exact ⟨hp_add_sub,
                  Finset.Subset.trans hp_add_sdiff Finset.sdiff_subset,
                  hp_rej_sub, hp_wt,
                  le_trans hp_stab
                    (Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.sdiff_subset))⟩
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_nonTrans u hlt hnt
              · exact False.elim (hnot_nt_m hnt)
            alg_covered := fun u hu i' s₀' hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_covered u hlt i' s₀' hcov
              · rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at hcov
                rcases hcov with ⟨rfl, rfl⟩
                refine ⟨p, by simp, ?_⟩
                have hpa := hprev_alg_eq u le_rfl
                dsimp only at hpa
                simp only [Function.update_self, Nat.sub_self, hpa]
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_wrapped u hlt hnt hcov
              · rw [hcov_m] at hcov; cases hcov }
      · simp only [hms₀, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        have hs₀_lt_m : s₀ < m := lt_of_le_of_ne hs₀_le (Ne.symm hms₀)
        obtain ⟨p, hp_eq, hp_inv, _, _, _, _, _⟩ := hinv.robust_spec s₀ hs₀_lt_m i hs₀_start
        have hA_ind : M.Indep (prevAlg prev.alg s₀ : Set α) :=
          prevAlg_indep_of_inv hinv (le_of_lt hs₀_lt_m)
        have hB_ind : M.Indep ((p.1.sol ∩ S.activeSet s₀ : Finset α) : Set α) :=
          hp_inv.sol_indep.subset (by norm_cast; exact Finset.inter_subset_left)
        have hind_m : M.Indep
            ((safeChunkedTransition M (prevAlg prev.alg s₀) (p.1.sol ∩ S.activeSet s₀)
                (P.winLen i) (m - s₀) ∩ S.activeSet m : Finset α) : Set α) := by
          rw [safeChunkedTransition_eq M hA_ind hB_ind]
          exact (chunkedTransition_indep M hA_ind hB_ind (L := P.winLen i) (j := m - s₀)
            (P.winLen_pos i) (by omega)).subset
            (by norm_cast; exact Finset.inter_subset_left)
        have hnot_start_m : ∀ i', ¬ isTransStart P τ i' m := by
          intro i' hts
          have := activeWindowCover_of_isTransStart P τ hts
          rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at this
          exact hms₀ this.2.symm
        refine
          { alg_indep := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_indep u hlt
              · simp only [Function.update_self, hp_eq]; exact hind_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.inter_subset_right
            robust_spec := fun u hu i' hiu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_robust u hlt i' hiu
              · exact False.elim (hnot_start_m i' hiu)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_nonTrans u hlt hnt
              · exact False.elim (hnot_nt_m hnt)
            alg_covered := fun u hu i' s₀' hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_covered u hlt i' s₀' hcov
              · rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at hcov
                rcases hcov with ⟨rfl, rfl⟩
                refine ⟨p, hp_eq, ?_⟩
                have hpa := hprev_alg_eq s₀ (le_of_lt hs₀_lt_m)
                dsimp only at hpa
                simp only [hp_eq] at hpa
                simp only [Function.update_self, hp_eq, hpa]
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_alg_wrapped u hlt hnt hcov
              · rw [hcov_m] at hcov; cases hcov }

end MatroidExecution

end

end Papers.arxiv_2606_04946
