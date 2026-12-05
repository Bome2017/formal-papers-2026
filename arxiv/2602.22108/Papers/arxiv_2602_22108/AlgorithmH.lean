module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jeang, Vladimir Podolskii, "Tight
   Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting", arXiv:2602.22108,
   https://arxiv.org/abs/2602.22108. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22108.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm `H`: Explicit Discrete-Event Construction and Behavioral Properties

This module constructs the eventually-committing online scheduler `H` of Section 3.1 of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`), proves that it is a valid causal
`EventuallyCommittingScheduler`, and establishes its continuous-time behavioral invariants.

## Main definitions

- `isEligible`, `isEligibleBefore`: eligibility predicates `t ≥ f_i / φ` and `t > f_i / φ`.
- `algHSchedule`: the eventually-committing schedule produced by Algorithm `H` on a TAP `T`.
- `algH`: Algorithm `H` packaged as a causal online `EventuallyCommittingScheduler`.

## Main results

- `algH_slow_safe`, `algH_slow_finish_le`: slow-machine assignments finish within `φ * C^∞`.
- `algH_fast_slowCheck_failed`: fast-machine tasks fail the slow-check throughout `[t_i, start i]`.
- `algH_fast_eligible`, `algH_fast_maximal`: fast-machine starts are eligible and max-largeness.
- `algH_idle_ineligible`: whenever `H`'s fast machine is strictly idle and tasks are on standby,
  every maximum-largeness standby task is strictly ineligible.
-/

public section

namespace Papers.arxiv_2602_22108

/-- Eligibility predicate (Section 3.1, eq. (2)): task `τ` is eligible at time `t` iff
`t ≥ f / φ`. -/
def isEligible (τ : Task) (t : ℝ) : Prop :=
  τ.fast / Real.goldenRatio ≤ t

/-- Strict eligibility at `t⁻` (for all sufficiently small `δ > 0`, `t - δ ≥ f / φ`). -/
def isEligibleBefore (τ : Task) (t : ℝ) : Prop :=
  τ.fast / Real.goldenRatio < t

theorem isEligible_iff {τ : Task} {t : ℝ} :
    isEligible τ t ↔ τ.fast / Real.goldenRatio ≤ t := by rfl

theorem isEligibleBefore_iff {τ : Task} {t : ℝ} :
    isEligibleBefore τ t ↔ τ.fast / Real.goldenRatio < t := by rfl

theorem isEligibleBefore_iff_eventually {τ : Task} {t : ℝ} :
    isEligibleBefore τ t ↔ ∃ u < t, ∀ r, u < r → r < t → isEligible τ r := by
  rw [isEligibleBefore_iff]
  constructor
  · intro h
    exact ⟨τ.fast / Real.goldenRatio, h, fun r hr _ ↦ isEligible_iff.mpr hr.le⟩
  · rintro ⟨u, hut, hu⟩
    have hmid := isEligible_iff.mp (hu ((u + t) / 2) (by linarith) (by linarith))
    linarith

/-! ### Discrete-event simulation of Algorithm `H` -/

private structure SimState (T : TAP) where
  time : ℝ
  assign : Fin T.n → Option (Machine × ℝ)
  busyUntil : ℝ

private noncomputable def SimState.unassigned {T : TAP} (st : SimState T) : Finset (Fin T.n) := by
  classical exact Finset.univ.filter fun i ↦ st.assign i = none

private noncomputable def SimState.standby {T : TAP} (st : SimState T) : Finset (Fin T.n) := by
  classical exact st.unassigned.filter fun i ↦ (T.tasks i).arrival ≤ st.time

private noncomputable def SimState.measure {T : TAP} (st : SimState T) : ℕ := by
  classical
  exact 3 * st.unassigned.card +
    2 * (st.unassigned.filter fun i ↦ st.time < (T.tasks i).arrival).card +
    if st.time < st.busyUntil then 1 else 0

private lemma SimState.mem_unassigned {T : TAP} {st : SimState T} {i : Fin T.n} :
    i ∈ st.unassigned ↔ st.assign i = none := by
  classical
  unfold SimState.unassigned
  simp

private lemma SimState.mem_standby {T : TAP} {st : SimState T} {i : Fin T.n} :
    i ∈ st.standby ↔ st.assign i = none ∧ (T.tasks i).arrival ≤ st.time := by
  classical
  unfold SimState.standby
  simp [SimState.mem_unassigned]

private noncomputable def slowStep (T : TAP) (t : ℝ) (assign : Fin T.n → Option (Machine × ℝ)) :
    Fin T.n → Option (Machine × ℝ) := by
  classical
  exact fun i ↦
    match assign i with
    | some a => some a
    | none =>
      if (T.tasks i).arrival ≤ t ∧
          (T.tasks i).slow + t ≤ Real.goldenRatio * optMakespanAt T t then
        some (.slow, t)
      else none

private noncomputable def fastPick (T : TAP) (t : ℝ)
    (assign₁ : Fin T.n → Option (Machine × ℝ)) (busyUntil : ℝ) : Option (Fin T.n) := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter fun i ↦
    assign₁ i = none ∧ (T.tasks i).arrival ≤ t
  exact if hcond : busyUntil ≤ t ∧ S.Nonempty then
    let M : ℝ := S.sup' hcond.2 fun i ↦ (T.tasks i).largeness
    let E : Finset (Fin T.n) := S.filter fun i ↦
      (T.tasks i).largeness = M ∧ isEligible (T.tasks i) t
    if hE : E.Nonempty then some (E.min' hE) else none
  else none

private noncomputable def stepAt (T : TAP) (t : ℝ) (assign : Fin T.n → Option (Machine × ℝ))
    (busyUntil : ℝ) : SimState T :=
  let assign₁ := slowStep T t assign
  match fastPick T t assign₁ busyUntil with
  | some iStar =>
    ⟨t, Function.update assign₁ iStar (some (.fast, t)), t + (T.tasks iStar).fast⟩
  | none =>
    ⟨t, assign₁, busyUntil⟩

private noncomputable def nextEventCands (T : TAP) (st : SimState T) : Finset ℝ := by
  classical
  let arrCands : Finset ℝ :=
    (st.unassigned.filter fun i ↦ st.time < (T.tasks i).arrival).image fun i ↦ (T.tasks i).arrival
  let busyCands : Finset ℝ := if st.time < st.busyUntil then {st.busyUntil} else ∅
  let eligCands : Finset ℝ :=
    if hcond : st.busyUntil ≤ st.time ∧ st.standby.Nonempty then
      let M : ℝ := st.standby.sup' hcond.2 fun i ↦ (T.tasks i).largeness
      (st.standby.filter fun i ↦
        (T.tasks i).largeness = M ∧ st.time < (T.tasks i).fast / Real.goldenRatio).image
        fun i ↦ (T.tasks i).fast / Real.goldenRatio
    else ∅
  exact arrCands ∪ busyCands ∪ eligCands

private noncomputable def nextTime (T : TAP) (st : SimState T) : ℝ := by
  classical
  let cands := nextEventCands T st
  exact if h : cands.Nonempty then cands.min' h else st.time + 1

private noncomputable def runLoop (T : TAP) : ℕ → SimState T → SimState T
  | 0, st => st
  | fuel + 1, st => by
    classical
    exact if st.unassigned.Nonempty then
      runLoop T fuel (stepAt T (nextTime T st) st.assign st.busyUntil)
    else st

private noncomputable def initState (T : TAP) : SimState T :=
  stepAt T 0 (fun _ ↦ none) 0

private noncomputable def finalState (T : TAP) : SimState T :=
  runLoop T (5 * T.n + 1) (initState T)

/-! ### Helper specifications for `slowStep`, `fastPick`, and `stepAt` -/

private lemma slowStep_of_some {T : TAP} {t : ℝ} {assign : Fin T.n → Option (Machine × ℝ)}
    {i : Fin T.n} {a : Machine × ℝ} (h : assign i = some a) :
    slowStep T t assign i = some a := by
  classical unfold slowStep; simp [h]

private lemma slowStep_of_none {T : TAP} {t : ℝ} {assign : Fin T.n → Option (Machine × ℝ)}
    {i : Fin T.n} (h : assign i = none) :
    slowStep T t assign i =
      if (T.tasks i).arrival ≤ t ∧
          (T.tasks i).slow + t ≤ Real.goldenRatio * optMakespanAt T t then
        some (.slow, t)
      else none := by
  classical unfold slowStep; simp [h]

private lemma fastPick_some_spec {T : TAP} {t b : ℝ}
    {assign₁ : Fin T.n → Option (Machine × ℝ)} {iStar : Fin T.n}
    (h : fastPick T t assign₁ b = some iStar) :
    b ≤ t ∧ assign₁ iStar = none ∧ (T.tasks iStar).arrival ≤ t ∧
      isEligible (T.tasks iStar) t ∧
      ∀ k, assign₁ k = none → (T.tasks k).arrival ≤ t →
        (T.tasks k).largeness ≤ (T.tasks iStar).largeness := by
  classical
  unfold fastPick at h; dsimp only at h
  split_ifs at h with hcond hE
  have hmem := (Option.some.inj h).symm ▸ Finset.min'_mem _ hE
  have hmemS := (Finset.mem_filter.mp hmem).1
  have hprop := (Finset.mem_filter.mp hmem).2
  have hSprop := (Finset.mem_filter.mp hmemS).2
  refine ⟨hcond.1, hSprop.1, hSprop.2, hprop.2, fun k hk1 hk2 ↦ hprop.1 ▸
    Finset.le_sup' (fun j ↦ (T.tasks j).largeness)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩)⟩

private lemma fastPick_some_min {T : TAP} {t b : ℝ}
    {assign₁ : Fin T.n → Option (Machine × ℝ)} {iStar : Fin T.n}
    (h : fastPick T t assign₁ b = some iStar) {k : Fin T.n}
    (hk1 : assign₁ k = none) (hk2 : (T.tasks k).arrival ≤ t)
    (hkL : (T.tasks k).largeness = (T.tasks iStar).largeness)
    (hkE : isEligible (T.tasks k) t) : iStar ≤ k := by
  classical
  unfold fastPick at h; dsimp only at h
  split_ifs at h with hcond hE
  have hmem := (Option.some.inj h).symm ▸ Finset.min'_mem _ hE
  have hM := (Finset.mem_filter.mp hmem).2.1
  rw [(Option.some.inj h).symm]
  exact Finset.min'_le _ k (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩, hkL.trans hM, hkE⟩)

private lemma fastPick_none_spec {T : TAP} {t b : ℝ}
    {assign₁ : Fin T.n → Option (Machine × ℝ)}
    (h : fastPick T t assign₁ b = none) (hb : b ≤ t) {j : Fin T.n}
    (hj1 : assign₁ j = none) (hj2 : (T.tasks j).arrival ≤ t)
    (hjmax : ∀ k, assign₁ k = none → (T.tasks k).arrival ≤ t →
      (T.tasks k).largeness ≤ (T.tasks j).largeness) :
    t < (T.tasks j).fast / Real.goldenRatio := by
  classical
  by_contra hge; push Not at hge
  let S : Finset (Fin T.n) := Finset.univ.filter fun i ↦ assign₁ i = none ∧ (T.tasks i).arrival ≤ t
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
  have hcond : b ≤ t ∧ S.Nonempty := ⟨hb, ⟨j, hjS⟩⟩
  have hM : (T.tasks j).largeness = S.sup' hcond.2 fun i ↦ (T.tasks i).largeness :=
    le_antisymm (Finset.le_sup' (fun i ↦ (T.tasks i).largeness) hjS)
      (Finset.sup'_le hcond.2 _ fun k hk ↦ hjmax k (Finset.mem_filter.mp hk).2.1
        (Finset.mem_filter.mp hk).2.2)
  unfold fastPick at h; dsimp only at h
  split_ifs at h with hc hE
  · exact hE ⟨j, Finset.mem_filter.mpr ⟨hjS, hM, isEligible_iff.mpr hge⟩⟩
  · exact hc hcond

private lemma stepAt_of_fastPick_none {T : TAP} {t b : ℝ}
    {assign : Fin T.n → Option (Machine × ℝ)}
    (hp : fastPick T t (slowStep T t assign) b = none) :
    stepAt T t assign b = ⟨t, slowStep T t assign, b⟩ := by
  unfold stepAt; dsimp only; rw [hp]

private lemma stepAt_of_fastPick_some {T : TAP} {t b : ℝ}
    {assign : Fin T.n → Option (Machine × ℝ)} {iStar : Fin T.n}
    (hp : fastPick T t (slowStep T t assign) b = some iStar) :
    stepAt T t assign b =
      ⟨t, Function.update (slowStep T t assign) iStar (some (.fast, t)),
        t + (T.tasks iStar).fast⟩ := by
  unfold stepAt; dsimp only; rw [hp]

private lemma stepAt_time {T : TAP} {t : ℝ} {assign : Fin T.n → Option (Machine × ℝ)}
    {busyUntil : ℝ} : (stepAt T t assign busyUntil).time = t := by
  unfold stepAt; dsimp only; cases fastPick T t (slowStep T t assign) busyUntil <;> rfl

private lemma stepAt_of_some {T : TAP} {t : ℝ} {assign : Fin T.n → Option (Machine × ℝ)}
    {busyUntil : ℝ} {i : Fin T.n} {a : Machine × ℝ} (h : assign i = some a) :
    (stepAt T t assign busyUntil).assign i = some a := by
  have h1 : slowStep T t assign i = some a := slowStep_of_some h
  cases hp : fastPick T t (slowStep T t assign) busyUntil with
  | none => rw [stepAt_of_fastPick_none hp]; exact h1
  | some iStar =>
    rw [stepAt_of_fastPick_some hp]
    have hne : i ≠ iStar := fun heq ↦ by
      have := (fastPick_some_spec hp).2.1; rw [← heq, h1] at this; cases this
    dsimp only; rw [Function.update_of_ne hne, h1]

private lemma stepAt_unassigned_subset {T : TAP} {t : ℝ}
    {assign : Fin T.n → Option (Machine × ℝ)} {busyUntil : ℝ} :
    ∀ i, (stepAt T t assign busyUntil).assign i = none → assign i = none := by
  intro i hi
  cases h : assign i with
  | none => rfl
  | some a => rw [stepAt_of_some h] at hi; cases hi

private lemma stepAt_new_assign_time {T : TAP} {t : ℝ}
    {assign : Fin T.n → Option (Machine × ℝ)} {busyUntil : ℝ}
    {i : Fin T.n} {m : Machine} {a : ℝ}
    (hnone : assign i = none) (hnew : (stepAt T t assign busyUntil).assign i = some (m, a)) :
    a = t := by
  cases hp : fastPick T t (slowStep T t assign) busyUntil with
  | none =>
    rw [stepAt_of_fastPick_none hp] at hnew; dsimp only at hnew
    rw [slowStep_of_none hnone] at hnew; split_ifs at hnew
    exact (Prod.mk.inj (Option.some.inj hnew)).2.symm
  | some iStar =>
    rw [stepAt_of_fastPick_some hp] at hnew; dsimp only at hnew
    by_cases heq : i = iStar
    · subst heq; rw [Function.update_self] at hnew
      exact (Prod.mk.inj (Option.some.inj hnew)).2.symm
    · rw [Function.update_of_ne heq, slowStep_of_none hnone] at hnew; split_ifs at hnew
      exact (Prod.mk.inj (Option.some.inj hnew)).2.symm

/-! ### Core invariant of the discrete-event simulation -/

private structure ValidState (T : TAP) (st : SimState T) : Prop where
  time_nonneg : 0 ≤ st.time
  arrival_le_start : ∀ i m a, st.assign i = some (m, a) → (T.tasks i).arrival ≤ a
  start_le_time : ∀ i m a, st.assign i = some (m, a) → a ≤ st.time
  fast_disjoint : ∀ i j a b, i ≠ j →
    st.assign i = some (.fast, a) → st.assign j = some (.fast, b) →
    a + (T.tasks i).fast ≤ b ∨ b + (T.tasks j).fast ≤ a
  busyUntil_ge : ∀ i a, st.assign i = some (.fast, a) → a + (T.tasks i).fast ≤ st.busyUntil
  busyUntil_spec : st.busyUntil = 0 ∨
    ∃ i a, st.assign i = some (.fast, a) ∧ st.busyUntil = a + (T.tasks i).fast
  slow_safe : ∀ i a, st.assign i = some (.slow, a) →
    (T.tasks i).slow + a ≤ Real.goldenRatio * optMakespanAt T a
  slowCheck_failed_fast : ∀ i a r, st.assign i = some (.fast, a) →
    (T.tasks i).arrival ≤ r → r ≤ a →
    Real.goldenRatio * optMakespanAt T r < (T.tasks i).slow + r
  slowCheck_failed_unassigned : ∀ i r, st.assign i = none →
    (T.tasks i).arrival ≤ r → r ≤ st.time →
    Real.goldenRatio * optMakespanAt T r < (T.tasks i).slow + r
  fast_eligible : ∀ i a, st.assign i = some (.fast, a) → isEligible (T.tasks i) a
  fast_maximal : ∀ i a j, st.assign i = some (.fast, a) →
    (T.tasks j).arrival ≤ a →
    (∀ m b, st.assign j = some (m, b) → a ≤ b) →
    st.assign j ≠ some (.slow, a) →
    (T.tasks j).largeness ≤ (T.tasks i).largeness
  post_step_ineligible : st.busyUntil ≤ st.time → ∀ j ∈ st.standby,
    (∀ k ∈ st.standby, (T.tasks k).largeness ≤ (T.tasks j).largeness) →
    st.time < (T.tasks j).fast / Real.goldenRatio
  idle_ineligible : ∀ r, 0 ≤ r → r ≤ st.time →
    (∀ i a, st.assign i = some (.fast, a) → ¬ (a ≤ r ∧ r < a + (T.tasks i).fast)) →
    ∀ j, (T.tasks j).arrival ≤ r →
      (∀ m b, st.assign j = some (m, b) → r < b) →
      (∀ k, (T.tasks k).arrival ≤ r → (∀ m b, st.assign k = some (m, b) → r < b) →
        (T.tasks k).largeness ≤ (T.tasks j).largeness) →
      r < (T.tasks j).fast / Real.goldenRatio

private lemma nextEventCands_gt {T : TAP} {st : SimState T} {x : ℝ}
    (hx : x ∈ nextEventCands T st) : st.time < x := by
  classical
  unfold nextEventCands at hx
  dsimp only at hx
  rcases Finset.mem_union.mp hx with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · split_ifs at h2 with hb
      · rw [Finset.mem_singleton.mp h2]
        exact hb
      · exact (Finset.notMem_empty _ h2).elim
  · split_ifs at h3 with hc
    · rcases Finset.mem_image.mp h3 with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2.2
    · exact (Finset.notMem_empty _ h3).elim

private lemma nextEventCands_nonempty {T : TAP} {st : SimState T}
    (hv : ValidState T st) (hu : st.unassigned.Nonempty) :
    (nextEventCands T st).Nonempty := by
  classical
  by_cases harr : (st.unassigned.filter fun i ↦ st.time < (T.tasks i).arrival).Nonempty
  · obtain ⟨i, hi⟩ := harr
    refine ⟨(T.tasks i).arrival, ?_⟩
    unfold nextEventCands
    dsimp only
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  · by_cases hbusy : st.time < st.busyUntil
    · refine ⟨st.busyUntil, ?_⟩
      unfold nextEventCands
      dsimp only
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp [hbusy]
    · have hS : st.standby.Nonempty := by
        obtain ⟨i, hi⟩ := hu
        have hle : (T.tasks i).arrival ≤ st.time := by
          by_contra hlt
          exact harr ⟨i, Finset.mem_filter.mpr ⟨hi, lt_of_not_ge hlt⟩⟩
        exact ⟨i, SimState.mem_standby.mpr ⟨SimState.mem_unassigned.mp hi, hle⟩⟩
      obtain ⟨j, hjS, hjmax⟩ :=
        Finset.exists_max_image st.standby (fun i ↦ (T.tasks i).largeness) hS
      have hM : (T.tasks j).largeness = st.standby.sup' hS fun i ↦ (T.tasks i).largeness := by
        apply le_antisymm
        · exact Finset.le_sup' (fun i ↦ (T.tasks i).largeness) hjS
        · exact Finset.sup'_le hS _ fun k hk ↦ hjmax k hk
      have hinelig : st.time < (T.tasks j).fast / Real.goldenRatio :=
        hv.post_step_ineligible (not_lt.mp hbusy) j hjS hjmax
      refine ⟨(T.tasks j).fast / Real.goldenRatio, ?_⟩
      unfold nextEventCands
      dsimp only
      refine Finset.mem_union_right _ ?_
      have hcond : st.busyUntil ≤ st.time ∧ st.standby.Nonempty := ⟨not_lt.mp hbusy, hS⟩
      split_ifs
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hjS, hM, hinelig⟩)

private lemma time_lt_nextTime {T : TAP} {st : SimState T}
    (hv : ValidState T st) (hu : st.unassigned.Nonempty) :
    st.time < nextTime T st := by
  classical
  have hc := nextEventCands_nonempty hv hu
  unfold nextTime
  dsimp only
  simp only [hc, ↓reduceDIte]
  exact nextEventCands_gt (Finset.min'_mem _ hc)

private lemma nextTime_le_of_mem_cands {T : TAP} {st : SimState T} {x : ℝ}
    (hx : x ∈ nextEventCands T st) : nextTime T st ≤ x := by
  classical
  have hc : (nextEventCands T st).Nonempty := ⟨x, hx⟩
  unfold nextTime
  dsimp only
  simp only [hc, ↓reduceDIte]
  exact Finset.min'_le _ x hx

private lemma no_arrival_in_open_gap {T : TAP} {st : SimState T}
    (hv : ValidState T st) {i : Fin T.n} {r : ℝ}
    (h1 : st.time < r) (h2 : r < nextTime T st) :
    (T.tasks i).arrival ≤ r ↔ (T.tasks i).arrival ≤ st.time := by
  classical
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hnone : st.assign i = none := by
      cases ha : st.assign i with
      | none => rfl
      | some p =>
        linarith [hv.arrival_le_start i p.1 p.2 ha, hv.start_le_time i p.1 p.2 ha]
    have hmem : (T.tasks i).arrival ∈ nextEventCands T st := by
      unfold nextEventCands
      dsimp only
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨SimState.mem_unassigned.mpr hnone, hgt⟩)))
    linarith [nextTime_le_of_mem_cands hmem]
  · intro hle
    exact le_trans hle h1.le

private lemma arrivedBy_eq_in_gap {T : TAP} {st : SimState T}
    (hv : ValidState T st) {r : ℝ} (h1 : st.time ≤ r) (h2 : r < nextTime T st) :
    T.arrivedBy r = T.arrivedBy st.time := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rfl
  · ext i
    simp only [TAP.mem_arrivedBy]
    exact no_arrival_in_open_gap hv hlt h2

private lemma validState_initState (T : TAP) : ValidState T (initState T) := by
  classical
  have hpick0 : fastPick T 0 (slowStep T 0 fun _ ↦ none) 0 = none := by
    cases hp : fastPick T 0 (slowStep T 0 fun _ ↦ none) 0 with
    | none => rfl
    | some iStar =>
      linarith [isEligible_iff.mp (fastPick_some_spec hp).2.2.2.1,
        div_pos (T.tasks iStar).fast_pos Real.goldenRatio_pos]
  have hinit : initState T = ⟨0, slowStep T 0 fun _ ↦ none, 0⟩ := by
    unfold initState stepAt; dsimp only; rw [hpick0]
  have hinit_no_fast : ∀ i a, slowStep T 0 (fun _ ↦ none) i ≠ some (.fast, a) := by
    intro i a hi; rw [slowStep_of_none rfl] at hi; split_ifs at hi
    exact Machine.noConfusion (Prod.mk.inj (Option.some.inj hi)).1
  rw [hinit]
  refine
    { time_nonneg := le_rfl
      arrival_le_start := fun i _ a h ↦ by
        dsimp only at h; rw [slowStep_of_none rfl] at h; split_ifs at h with hc
        simpa [(Prod.mk.inj (Option.some.inj h)).2.symm] using hc.1
      start_le_time := fun i _ a h ↦ by
        dsimp only at h; rw [slowStep_of_none rfl] at h; split_ifs at h
        exact ((Prod.mk.inj (Option.some.inj h)).2.symm).le
      fast_disjoint := fun i _ a _ _ hi _ ↦ (hinit_no_fast i a hi).elim
      busyUntil_ge := fun i a hi ↦ (hinit_no_fast i a hi).elim
      busyUntil_spec := Or.inl rfl
      slow_safe := fun i a hi ↦ by
        dsimp only at hi; rw [slowStep_of_none rfl] at hi; split_ifs at hi with hc
        simpa [(Prod.mk.inj (Option.some.inj hi)).2.symm] using hc.2
      slowCheck_failed_fast := fun i a _ hi _ _ ↦ (hinit_no_fast i a hi).elim
      slowCheck_failed_unassigned := fun i r hnone harr hr0 ↦ by
        dsimp only at hnone hr0
        have hr_eq : r = 0 := le_antisymm hr0 (le_trans (T.tasks i).arrival_nonneg harr)
        subst hr_eq; rw [slowStep_of_none rfl] at hnone; split_ifs at hnone with hc
        push Not at hc; exact hc harr
      fast_eligible := fun i a hi ↦ (hinit_no_fast i a hi).elim
      fast_maximal := fun i a _ hi _ _ _ ↦ (hinit_no_fast i a hi).elim
      post_step_ineligible := fun _ j _ _ ↦ div_pos (T.tasks j).fast_pos Real.goldenRatio_pos
      idle_ineligible := fun r hr0 hrle _ j _ _ _ ↦ by
        have hr_eq : r = 0 := le_antisymm hrle hr0
        subst hr_eq; exact div_pos (T.tasks j).fast_pos Real.goldenRatio_pos }

private lemma validState_step {T : TAP} {st : SimState T}
    (hv : ValidState T st) (hu : st.unassigned.Nonempty) :
    ValidState T (stepAt T (nextTime T st) st.assign st.busyUntil) := by
  classical
  set t' := nextTime T st
  have htt' : st.time < t' := time_lt_nextTime hv hu
  have ht'_nonneg : 0 ≤ t' := le_trans hv.time_nonneg htt'.le
  set assign₁ := slowStep T t' st.assign
  set st' := stepAt T t' st.assign st.busyUntil
  have htime' : st'.time = t' := stepAt_time
  have hbusy_le_t' : st.time < st.busyUntil → t' ≤ st.busyUntil := by
    intro hb
    apply nextTime_le_of_mem_cands
    unfold nextEventCands
    dsimp only
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    simp [hb]
  have hpost_inelig : st'.busyUntil ≤ st'.time → ∀ j ∈ st'.standby,
      (∀ k ∈ st'.standby, (T.tasks k).largeness ≤ (T.tasks j).largeness) →
      st'.time < (T.tasks j).fast / Real.goldenRatio := by
    intro hbfree j hjS hjmax
    rw [htime'] at hbfree ⊢
    have hj_none : st'.assign j = none := (SimState.mem_standby.mp hjS).1
    have hj_arr : (T.tasks j).arrival ≤ t' := htime' ▸ (SimState.mem_standby.mp hjS).2
    cases hp : fastPick T t' assign₁ st.busyUntil with
    | some iStar =>
      have hst'_eq := stepAt_of_fastPick_some hp
      rw [show st' = stepAt T t' st.assign st.busyUntil from rfl, hst'_eq] at hbfree
      linarith [(T.tasks iStar).fast_pos]
    | none =>
      have hst'_eq := stepAt_of_fastPick_none hp
      rw [show st' = stepAt T t' st.assign st.busyUntil from rfl, hst'_eq] at hbfree hj_none
      refine fastPick_none_spec hp hbfree hj_none hj_arr fun k hk1 hk2 ↦ hjmax k ?_
      rw [SimState.mem_standby, show st' = stepAt T t' st.assign st.busyUntil from rfl, hst'_eq]
      exact ⟨hk1, hk2⟩
  have hbusy_spec' : st'.busyUntil = 0 ∨
      ∃ i a, st'.assign i = some (.fast, a) ∧ st'.busyUntil = a + (T.tasks i).fast := by
    cases hp : fastPick T t' assign₁ st.busyUntil with
    | some iStar =>
      rw [show st' = stepAt T t' st.assign st.busyUntil from rfl, stepAt_of_fastPick_some hp]
      exact Or.inr ⟨iStar, t', Function.update_self _ _ _, rfl⟩
    | none =>
      rw [show st' = stepAt T t' st.assign st.busyUntil from rfl, stepAt_of_fastPick_none hp]
      rcases hv.busyUntil_spec with h0 | ⟨i, a, hi, hb⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, a, slowStep_of_some hi, hb⟩
  have hst'_def : st' = stepAt T t' st.assign st.busyUntil := rfl
  have hfast_case : ∀ i a, st'.assign i = some (.fast, a) →
      st.assign i = some (.fast, a) ∨
      (a = t' ∧ st.assign i = none ∧ fastPick T t' assign₁ st.busyUntil = some i) := by
    intro i a hi
    cases hold : st.assign i with
    | some p =>
      left; rw [stepAt_of_some hold] at hi; exact congrArg some (Option.some.inj hi)
    | none =>
      right
      cases hp : fastPick T t' assign₁ st.busyUntil with
      | none =>
        rw [hst'_def, stepAt_of_fastPick_none hp] at hi; dsimp only at hi
        rw [slowStep_of_none hold] at hi; split_ifs at hi
        exact Machine.noConfusion (Prod.mk.inj (Option.some.inj hi)).1
      | some iStar =>
        rw [hst'_def, stepAt_of_fastPick_some hp] at hi; dsimp only at hi
        by_cases heq : i = iStar
        · subst heq; rw [Function.update_self] at hi
          exact ⟨(Prod.mk.inj (Option.some.inj hi)).2.symm, rfl, rfl⟩
        · rw [Function.update_of_ne heq, slowStep_of_none hold] at hi; split_ifs at hi
          exact Machine.noConfusion (Prod.mk.inj (Option.some.inj hi)).1
  have hslow_case : ∀ i a, st'.assign i = some (.slow, a) →
      st.assign i = some (.slow, a) ∨
      (a = t' ∧ st.assign i = none ∧ (T.tasks i).arrival ≤ t' ∧
        (T.tasks i).slow + t' ≤ Real.goldenRatio * optMakespanAt T t') := by
    intro i a hi
    cases hold : st.assign i with
    | some p =>
      left; rw [stepAt_of_some hold] at hi; exact congrArg some (Option.some.inj hi)
    | none =>
      right
      have h1 : slowStep T t' st.assign i = some (.slow, a) := by
        cases hp : fastPick T t' assign₁ st.busyUntil with
        | none => rw [hst'_def, stepAt_of_fastPick_none hp] at hi; exact hi
        | some iStar =>
          rw [hst'_def, stepAt_of_fastPick_some hp] at hi; dsimp only at hi
          by_cases heq : i = iStar
          · subst heq; rw [Function.update_self] at hi
            exact Machine.noConfusion (Prod.mk.inj (Option.some.inj hi)).1
          · rwa [Function.update_of_ne heq] at hi
      rw [slowStep_of_none hold] at h1; split_ifs at h1 with hc
      exact ⟨(Prod.mk.inj (Option.some.inj h1)).2.symm, rfl, hc.1, hc.2⟩
  have hslowCheck_gap : ∀ i r, st.assign i = none →
      (T.tasks i).arrival ≤ r → r < t' →
      Real.goldenRatio * optMakespanAt T r < (T.tasks i).slow + r := by
    intro i r hnone harr hrt'
    by_cases hrt : r ≤ st.time
    · exact hv.slowCheck_failed_unassigned i r hnone harr hrt
    · push Not at hrt
      have harr_t : (T.tasks i).arrival ≤ st.time :=
        (no_arrival_in_open_gap hv hrt hrt').mp harr
      have heq_opt : optMakespanAt T r = optMakespanAt T st.time :=
        optMakespanAt_eq_of_arrivedBy_eq (arrivedBy_eq_in_gap hv hrt.le hrt')
      rw [heq_opt]
      linarith [hv.slowCheck_failed_unassigned i st.time hnone harr_t le_rfl]
  have hstart_le' : ∀ i m a, st'.assign i = some (m, a) → a ≤ t' := by
    intro i m a hi
    cases hold : st.assign i with
    | some p =>
      rw [stepAt_of_some hold] at hi
      have hp : p = (m, a) := Option.some.inj hi
      have := hv.start_le_time i p.1 p.2 hold
      rw [hp] at this
      exact le_trans this htt'.le
    | none =>
      exact (stepAt_new_assign_time hold hi).le
  refine
    { time_nonneg := htime' ▸ ht'_nonneg
      arrival_le_start := fun i m a hi ↦ by
        cases m with
        | fast =>
          rcases hfast_case i a hi with hold | ⟨rfl, _, hp⟩
          · exact hv.arrival_le_start i .fast a hold
          · exact (fastPick_some_spec hp).2.2.1
        | slow =>
          rcases hslow_case i a hi with hold | ⟨rfl, _, harr, _⟩
          · exact hv.arrival_le_start i .slow a hold
          · exact harr
      start_le_time := fun i m a hi ↦ htime' ▸ hstart_le' i m a hi
      fast_disjoint := fun i j a b hne hi hj ↦ by
        rcases hfast_case i a hi with hiold | ⟨rfl, _, hpi⟩
        · rcases hfast_case j b hj with hjold | ⟨rfl, _, hpj⟩
          · exact hv.fast_disjoint i j a b hne hiold hjold
          · exact Or.inl (le_trans (hv.busyUntil_ge i a hiold) (fastPick_some_spec hpj).1)
        · rcases hfast_case j b hj with hjold | ⟨rfl, _, hpj⟩
          · exact Or.inr (le_trans (hv.busyUntil_ge j b hjold) (fastPick_some_spec hpi).1)
          · exact (hne (Option.some.inj (hpi.symm.trans hpj))).elim
      busyUntil_ge := fun i a hi ↦ by
        rcases hfast_case i a hi with hiold | ⟨rfl, _, hp⟩
        · refine le_trans (hv.busyUntil_ge i a hiold) ?_
          cases hp' : fastPick T t' assign₁ st.busyUntil with
          | none => rw [hst'_def, stepAt_of_fastPick_none hp']
          | some iStar =>
            rw [hst'_def, stepAt_of_fastPick_some hp']
            linarith [(fastPick_some_spec hp').1, (T.tasks iStar).fast_pos]
        · rw [hst'_def, stepAt_of_fastPick_some hp]
      busyUntil_spec := hbusy_spec'
      slow_safe := fun i a hi ↦ by
        rcases hslow_case i a hi with hold | ⟨rfl, _, _, hsafe⟩
        · exact hv.slow_safe i a hold
        · exact hsafe
      slowCheck_failed_fast := fun i a r hi harr hra ↦ by
        rcases hfast_case i a hi with hold | ⟨rfl, hnone, hp⟩
        · exact hv.slowCheck_failed_fast i a r hold harr hra
        · rcases eq_or_lt_of_le hra with rfl | hlt
          · have h1 := (fastPick_some_spec hp).2.1
            rw [show assign₁ = slowStep T t' st.assign from rfl, slowStep_of_none hnone] at h1
            split_ifs at h1 with hc
            push Not at hc
            exact hc harr
          · exact hslowCheck_gap i r hnone harr hlt
      slowCheck_failed_unassigned := fun i r hnone' harr hrle ↦ by
        rw [htime'] at hrle
        have hnone : st.assign i = none := stepAt_unassigned_subset i hnone'
        rcases eq_or_lt_of_le hrle with rfl | hlt
        · have h1 : slowStep T t' st.assign i = none := by
            cases hp : fastPick T t' assign₁ st.busyUntil with
            | none =>
              rw [show st' = stepAt T t' st.assign st.busyUntil from rfl,
                stepAt_of_fastPick_none hp] at hnone'
              exact hnone'
            | some iStar =>
              rw [show st' = stepAt T t' st.assign st.busyUntil from rfl,
                stepAt_of_fastPick_some hp] at hnone'
              dsimp only at hnone'
              by_cases heq : i = iStar
              · subst heq; rw [Function.update_self] at hnone'; cases hnone'
              · rwa [Function.update_of_ne heq] at hnone'
          rw [slowStep_of_none hnone] at h1
          split_ifs at h1 with hc
          push Not at hc
          exact hc harr
        · exact hslowCheck_gap i r hnone harr hlt
      fast_eligible := fun i a hi ↦ by
        rcases hfast_case i a hi with hold | ⟨rfl, _, hp⟩
        · exact hv.fast_eligible i a hold
        · exact (fastPick_some_spec hp).2.2.2.1
      fast_maximal := fun i a j hi hjarr hjge hjnslow ↦ by
        rcases hfast_case i a hi with hiold | ⟨rfl, _, hp⟩
        · apply hv.fast_maximal i a j hiold hjarr
          · intro m b hjb
            exact hjge m b (stepAt_of_some hjb)
          · intro hjs
            exact hjnslow (stepAt_of_some hjs)
        · have hj1 : assign₁ j = none := by
            cases hjold : st.assign j with
            | some p =>
              have hle := hv.start_le_time j p.1 p.2 hjold
              have hge := hjge p.1 p.2 (stepAt_of_some hjold)
              linarith
            | none =>
              rw [show assign₁ = slowStep T t' st.assign from rfl, slowStep_of_none hjold]
              split_ifs with hc
              · exfalso
                apply hjnslow
                rw [show st' = stepAt T t' st.assign st.busyUntil from rfl,
                  stepAt_of_fastPick_some hp]
                dsimp only
                have hne : j ≠ i := by
                  rintro rfl
                  have h1 := (fastPick_some_spec hp).2.1
                  rw [show assign₁ = slowStep T t' st.assign from rfl, slowStep_of_none hjold] at h1
                  simp only [hc, and_self, ↓reduceIte] at h1
                  cases h1
                rw [Function.update_of_ne hne, slowStep_of_none hjold]
                simp only [hc, and_self, ↓reduceIte]
              · rfl
          exact (fastPick_some_spec hp).2.2.2.2 j hj1 hjarr
      post_step_ineligible := hpost_inelig
      idle_ineligible := fun r hr0 hrle hnobusy j hjarr hjgt hjmax ↦ by
        rw [htime'] at hrle
        by_cases hrt : r ≤ st.time
        · apply hv.idle_ineligible r hr0 hrt
          · intro i a hia
            exact hnobusy i a (stepAt_of_some hia)
          · exact hjarr
          · intro m b hjb
            exact hjgt m b (stepAt_of_some hjb)
          · intro k hkarr hkgt
            apply hjmax k hkarr
            intro m b hkb
            cases hkold : st.assign k with
            | some p =>
              rw [stepAt_of_some hkold] at hkb
              have hp := Option.some.inj hkb
              have := hkgt p.1 p.2 hkold
              rwa [hp] at this
            | none =>
              have hb : b = t' := stepAt_new_assign_time hkold hkb
              linarith
        · push Not at hrt
          rcases eq_or_lt_of_le hrle with rfl | hlt
          · have hbfree : st'.busyUntil ≤ t' := by
              by_contra hbg
              push Not at hbg
              rcases hbusy_spec' with h0 | ⟨i, a, hi, hb⟩
              · linarith
              · exact hnobusy i a hi ⟨hstart_le' i .fast a hi, hb ▸ hbg⟩
            have hjnone : st'.assign j = none := by
              cases h : st'.assign j with
              | none => rfl
              | some p => linarith [hjgt p.1 p.2 h, hstart_le' j p.1 p.2 h]
            have hjS : j ∈ st'.standby := SimState.mem_standby.mpr ⟨hjnone, htime' ▸ hjarr⟩
            have hres := hpost_inelig (htime' ▸ hbfree) j hjS fun k hkS ↦ by
              rw [SimState.mem_standby, htime'] at hkS
              exact hjmax k hkS.2 fun m b hkb ↦ by rw [hkS.1] at hkb; cases hkb
            rwa [htime'] at hres
          · have hbfree : st.busyUntil ≤ st.time := by
              by_contra hbg
              push Not at hbg
              have hle : t' ≤ st.busyUntil := hbusy_le_t' hbg
              rcases hv.busyUntil_spec with h0 | ⟨i, a, hi, hb⟩
              · linarith [hv.time_nonneg]
              · have ha : a ≤ st.time := hv.start_le_time i .fast a hi
                exact hnobusy i a (stepAt_of_some hi) ⟨by linarith, by linarith⟩
            have hjnone : st.assign j = none := by
              cases h : st.assign j with
              | none => rfl
              | some p =>
                linarith [hv.start_le_time j p.1 p.2 h, hjgt p.1 p.2 (stepAt_of_some h)]
            have hjarr_t : (T.tasks j).arrival ≤ st.time :=
              (no_arrival_in_open_gap hv hrt hlt).mp hjarr
            have hjS : j ∈ st.standby := SimState.mem_standby.mpr ⟨hjnone, hjarr_t⟩
            have hjmaxS : ∀ k ∈ st.standby, (T.tasks k).largeness ≤ (T.tasks j).largeness := by
              intro k hkS
              rw [SimState.mem_standby] at hkS
              apply hjmax k (le_trans hkS.2 hrt.le)
              intro m b hkb
              have hb : b = t' := stepAt_new_assign_time hkS.1 hkb
              linarith
            have hM : (T.tasks j).largeness =
                st.standby.sup' ⟨j, hjS⟩ fun k ↦ (T.tasks k).largeness := by
              apply le_antisymm (Finset.le_sup' (fun k ↦ (T.tasks k).largeness) hjS)
              exact Finset.sup'_le ⟨j, hjS⟩ _ hjmaxS
            have hinel := hv.post_step_ineligible hbfree j hjS hjmaxS
            have hmem : (T.tasks j).fast / Real.goldenRatio ∈ nextEventCands T st := by
              unfold nextEventCands
              dsimp only
              refine Finset.mem_union_right _ ?_
              have hcond : st.busyUntil ≤ st.time ∧ st.standby.Nonempty := ⟨hbfree, ⟨j, hjS⟩⟩
              split_ifs
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hjS, hM, hinel⟩)
            exact lt_of_lt_of_le hlt (nextTime_le_of_mem_cands hmem) }

private lemma measure_step_lt {T : TAP} {st : SimState T}
    (hv : ValidState T st) (hu : st.unassigned.Nonempty) :
    (stepAt T (nextTime T st) st.assign st.busyUntil).measure < st.measure := by
  classical
  set t' := nextTime T st
  set st' := stepAt T t' st.assign st.busyUntil
  have htt' : st.time < t' := time_lt_nextTime hv hu
  have htime' : st'.time = t' := stepAt_time
  have hsub : st'.unassigned ⊆ st.unassigned := fun i hi ↦
    SimState.mem_unassigned.mpr (stepAt_unassigned_subset i (SimState.mem_unassigned.mp hi))
  have hfut_sub : (st'.unassigned.filter fun i ↦ st'.time < (T.tasks i).arrival) ⊆
      (st.unassigned.filter fun i ↦ st.time < (T.tasks i).arrival) := by
    intro i hi
    rw [Finset.mem_filter, htime'] at hi
    exact Finset.mem_filter.mpr ⟨hsub hi.1, lt_trans htt' hi.2⟩
  have hfut_le : (st'.unassigned.filter fun i ↦ st'.time < (T.tasks i).arrival).card ≤
      (st.unassigned.filter fun i ↦ st.time < (T.tasks i).arrival).card :=
    Finset.card_le_card hfut_sub
  by_cases hdrop : st'.unassigned.card < st.unassigned.card
  · unfold SimState.measure
    split_ifs <;> omega
  · have heq_card : st'.unassigned.card = st.unassigned.card :=
      le_antisymm (Finset.card_le_card hsub) (not_lt.mp hdrop)
    have heq_un : st'.unassigned = st.unassigned := Finset.eq_of_subset_of_card_le hsub heq_card.ge
    have hassign_eq : st'.assign = st.assign := by
      funext i
      cases h : st.assign i with
      | some a => exact stepAt_of_some h
      | none =>
        have hi : i ∈ st'.unassigned := heq_un ▸ SimState.mem_unassigned.mpr h
        exact SimState.mem_unassigned.mp hi
    have hpick_none : fastPick T t' (slowStep T t' st.assign) st.busyUntil = none := by
      cases hp : fastPick T t' (slowStep T t' st.assign) st.busyUntil with
      | none => rfl
      | some iStar =>
        exfalso
        have h1 := (fastPick_some_spec hp).2.1
        have hnone_old : st.assign iStar = none := by
          cases h : st.assign iStar with
          | none => rfl
          | some a => rw [slowStep_of_some h] at h1; cases h1
        have hself : st'.assign iStar = some (.fast, t') := by
          rw [show st' = stepAt T t' st.assign st.busyUntil from rfl, stepAt_of_fastPick_some hp]
          exact Function.update_self _ _ _
        rw [hassign_eq, hnone_old] at hself
        cases hself
    have hbusy_eq : st'.busyUntil = st.busyUntil := by
      rw [show st' = stepAt T t' st.assign st.busyUntil from rfl,
        stepAt_of_fastPick_none hpick_none]
    have hflag_le : (if st'.time < st'.busyUntil then 1 else 0) ≤
        (if st.time < st.busyUntil then 1 else 0) := by
      rw [htime', hbusy_eq]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; linarith
      · exact Nat.zero_le 1
      · exact le_rfl
    have harr_drop : ∀ i ∈ st.unassigned, (T.tasks i).arrival = t' → st'.measure < st.measure := by
      intro i hi hit'
      have hss : (st'.unassigned.filter fun k ↦ st'.time < (T.tasks k).arrival) ⊂
          (st.unassigned.filter fun k ↦ st.time < (T.tasks k).arrival) := by
        rw [Finset.ssubset_iff_of_subset hfut_sub]
        refine ⟨i, Finset.mem_filter.mpr ⟨hi, hit' ▸ htt'⟩, ?_⟩
        rw [Finset.mem_filter, htime', hit']
        exact fun h ↦ lt_irrefl _ h.2
      have hfut_lt := Finset.card_lt_card hss
      unfold SimState.measure; omega
    have hc := nextEventCands_nonempty hv hu
    have hmin_mem : t' ∈ nextEventCands T st := by
      have : t' = (nextEventCands T st).min' hc := by
        unfold t' nextTime; dsimp only; simp only [hc, ↓reduceDIte]
      rw [this]; exact Finset.min'_mem _ hc
    unfold nextEventCands at hmin_mem
    dsimp only at hmin_mem
    rcases Finset.mem_union.mp hmin_mem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hi, hit'⟩
        exact harr_drop i (Finset.mem_filter.mp hi).1 hit'
      · split_ifs at h2 with hbt
        · have ht'_eq : t' = st.busyUntil := Finset.mem_singleton.mp h2
          have hf1 : (if st.time < st.busyUntil then 1 else 0) = 1 := by simp [hbt]
          have hf2 : (if st'.time < st'.busyUntil then 1 else 0) = 0 := by
            rw [htime', hbusy_eq, ht'_eq]; simp
          unfold SimState.measure; omega
        · exact (Finset.notMem_empty _ h2).elim
    · by_cases harr_at : ∃ i ∈ st.unassigned, (T.tasks i).arrival = t'
      · obtain ⟨i, hi, hit'⟩ := harr_at
        exact harr_drop i hi hit'
      · exfalso
        split_ifs at h3 with hcond
        · rcases Finset.mem_image.mp h3 with ⟨j, hj, hjt'⟩
          have hjS := (Finset.mem_filter.mp hj).1
          have hjM := (Finset.mem_filter.mp hj).2.1
          have hstandby_eq : st'.standby = st.standby := by
            ext k
            rw [SimState.mem_standby, SimState.mem_standby, hassign_eq, htime']
            constructor
            · rintro ⟨hk_none, hk_arr⟩
              refine ⟨hk_none, ?_⟩
              rcases eq_or_lt_of_le hk_arr with hkeq | hklt
              · exact (harr_at ⟨k, SimState.mem_unassigned.mpr hk_none, hkeq⟩).elim
              · by_cases hkt : (T.tasks k).arrival ≤ st.time
                · exact hkt
                · push Not at hkt
                  have hmem : (T.tasks k).arrival ∈ nextEventCands T st := by
                    unfold nextEventCands; dsimp only
                    exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_image_of_mem _
                        (Finset.mem_filter.mpr ⟨SimState.mem_unassigned.mpr hk_none, hkt⟩)))
                  linarith [nextTime_le_of_mem_cands hmem]
            · rintro ⟨hk_none, hk_arr⟩
              exact ⟨hk_none, le_trans hk_arr htt'.le⟩
          have hv' := validState_step hv hu
          have hbfree' : st'.busyUntil ≤ st'.time := by
            rw [hbusy_eq, htime']; exact le_trans hcond.1 htt'.le
          have hjS' : j ∈ st'.standby := hstandby_eq.symm ▸ hjS
          have hjmax' : ∀ k ∈ st'.standby, (T.tasks k).largeness ≤ (T.tasks j).largeness := by
            intro k hk; rw [hstandby_eq] at hk; rw [hjM]
            exact Finset.le_sup' (fun i ↦ (T.tasks i).largeness) hk
          have hlt := hv'.post_step_ineligible hbfree' j hjS' hjmax'
          rw [htime', hjt'] at hlt
          exact lt_irrefl _ hlt
        · exact (Finset.notMem_empty _ h3).elim

private lemma runLoop_valid_and_complete {T : TAP} :
    ∀ (fuel : ℕ) (st : SimState T), ValidState T st → st.measure ≤ fuel →
      ValidState T (runLoop T fuel st) ∧ (runLoop T fuel st).unassigned = ∅
  | 0, st, hv, hm => by
    have hcard : st.unassigned.card = 0 := by unfold SimState.measure at hm; omega
    exact ⟨hv, Finset.card_eq_zero.mp hcard⟩
  | fuel + 1, st, hv, hm => by
    classical
    unfold runLoop
    split_ifs with hu
    · have hv' := validState_step hv hu
      have hm' : (stepAt T (nextTime T st) st.assign st.busyUntil).measure ≤ fuel := by
        have := measure_step_lt hv hu; omega
      exact runLoop_valid_and_complete fuel _ hv' hm'
    · exact ⟨hv, Finset.not_nonempty_iff_eq_empty.mp hu⟩

private lemma initState_measure_le (T : TAP) : (initState T).measure ≤ 5 * T.n + 1 := by
  classical
  unfold SimState.measure
  have h1 : (initState T).unassigned.card ≤ T.n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (initState T).unassigned
  have h2 : ((initState T).unassigned.filter fun i ↦
      (initState T).time < (T.tasks i).arrival).card ≤ T.n :=
    le_trans (Finset.card_filter_le _ _) h1
  split_ifs <;> omega

private lemma finalState_valid (T : TAP) : ValidState T (finalState T) :=
  (runLoop_valid_and_complete (5 * T.n + 1) (initState T)
    (validState_initState T) (initState_measure_le T)).1

private lemma finalState_assigned (T : TAP) (i : Fin T.n) :
    ((finalState T).assign i).isSome := by
  have hemp : (finalState T).unassigned = ∅ :=
    (runLoop_valid_and_complete (5 * T.n + 1) (initState T)
      (validState_initState T) (initState_measure_le T)).2
  cases h : (finalState T).assign i with
  | some _ => rfl
  | none =>
    have hi : i ∈ (finalState T).unassigned := SimState.mem_unassigned.mpr h
    rw [hemp] at hi
    exact (Finset.notMem_empty _ hi).elim

private lemma runLoop_of_some {T : TAP} :
    ∀ (fuel : ℕ) (st : SimState T) (i : Fin T.n) (a : Machine × ℝ),
      st.assign i = some a → (runLoop T fuel st).assign i = some a
  | 0, _, _, _, h => h
  | fuel + 1, st, i, a, h => by
    classical
    unfold runLoop
    split_ifs
    · exact runLoop_of_some fuel _ i a (stepAt_of_some h)
    · exact h

private lemma runLoop_new_start_gt {T : TAP} :
    ∀ (fuel : ℕ) (st : SimState T), ValidState T st →
      ∀ (i : Fin T.n) (m : Machine) (a : ℝ),
        st.assign i = none → (runLoop T fuel st).assign i = some (m, a) → st.time < a
  | 0, st, _, i, m, a, hnone, hsome => by
    change st.assign i = some (m, a) at hsome
    rw [hnone] at hsome; cases hsome
  | fuel + 1, st, hv, i, m, a, hnone, hsome => by
    classical
    unfold runLoop at hsome
    split_ifs at hsome with hu
    · have htt' : st.time < nextTime T st := time_lt_nextTime hv hu
      set st' := stepAt T (nextTime T st) st.assign st.busyUntil
      cases h1 : st'.assign i with
      | some p =>
        have hp : p = (m, a) := Option.some.inj ((runLoop_of_some fuel st' i p h1).symm.trans hsome)
        have ha : p.2 = nextTime T st := stepAt_new_assign_time hnone h1
        rw [hp] at ha
        linarith
      | none =>
        have hlt := runLoop_new_start_gt fuel st' (validState_step hv hu) i m a h1 hsome
        rw [stepAt_time] at hlt
        exact lt_trans htt' hlt
    · rw [hnone] at hsome; cases hsome

/-! ### Causality (online prefix equivalence) of Algorithm `H` -/

private structure PrefixRel (T₁ T₂ : TAP) (t : ℝ) (k : ℕ)
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n) (st₁ : SimState T₁) (st₂ : SimState T₂) : Prop where
  time_eq : st₁.time = st₂.time
  time_le : st₁.time ≤ t
  busy_eq : st₁.busyUntil = st₂.busyUntil
  assign_eq : ∀ i : Fin k,
    st₁.assign ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ = st₂.assign ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩

private def finEmb {k n : ℕ} (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma finEmb_val {k n : ℕ} (hk : k ≤ n) (i : Fin k) : (finEmb hk i).1 = i.1 := rfl

private lemma finEmb_le_iff {k n : ℕ} (hk : k ≤ n) (i j : Fin k) :
    finEmb hk i ≤ finEmb hk j ↔ i ≤ j := Iff.rfl

private lemma optMakespanAt_prefix_le {T₁ T₂ : TAP} {r : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → r < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → r < (T₂.tasks i).arrival) :
    optMakespanAt T₁ r ≤ optMakespanAt T₂ r := by
  classical
  let e₁ := finEmb hk₁
  let e₂ := finEmb hk₂
  let Fk : Finset (Fin k) := Finset.univ.filter fun i ↦ e₂ i ∈ optFastSetAt T₂ r
  let F₁ : Finset (Fin T₁.n) := Fk.map e₁
  have hF₂ : optFastSetAt T₂ r = Fk.map e₂ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fk]
    constructor
    · intro hj
      have hjarr : (T₂.tasks j).arrival ≤ r := (mem_optFastSetAt.mp hj).1
      have hjk : j.1 < k := by by_contra hge; linarith [h₂ j (not_lt.mp hge)]
      exact ⟨⟨j.1, hjk⟩, hj, Fin.ext rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  refine le_trans (optMakespanAt_le_assignmentMakespan T₁ r F₁) ?_
  rw [assignmentMakespan_eq]
  refine max_le ?_ ?_
  · rw [slowMakespan_le_iff (optMakespanAt_nonneg T₂ r)]
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hjarr : (T₁.tasks j).arrival ≤ r := TAP.mem_arrivedBy.mp hj.1
    have hjk : j.1 < k := by by_contra hge; linarith [h₁ j (not_lt.mp hge)]
    let i : Fin k := ⟨j.1, hjk⟩
    have hj_eq : j = e₁ i := Fin.ext rfl
    have hnotF₂ : e₂ i ∉ optFastSetAt T₂ r := fun hmem ↦
      hj.2 (hj_eq ▸ Finset.mem_map_of_mem e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    rw [mem_optFastSetAt, optMachineAt_fast_iff] at hnotF₂
    have hjarr₂ : (T₂.tasks (e₂ i)).arrival ≤ r := by rw [← heq i]; exact hj_eq ▸ hjarr
    have hle : (T₂.tasks (e₂ i)).largeness ≤ optMakespanAt T₂ r := by
      by_contra hlt; exact hnotF₂ ⟨hjarr₂, lt_of_not_ge hlt⟩
    rw [hj_eq, heq i]; exact hle
  · rw [fastMakespan_le_iff (optMakespanAt_nonneg T₂ r)]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, hiFk, rfl⟩
    have hiF₂ : e₂ i ∈ optFastSetAt T₂ r := (Finset.mem_filter.mp hiFk).2
    let Sk := Fk.filter fun a ↦ (T₁.tasks (e₁ i)).arrival ≤ (T₁.tasks (e₁ a)).arrival
    have hS₁ : F₁.filter (fun j ↦ (T₁.tasks (e₁ i)).arrival ≤ (T₁.tasks j).arrival) =
        Sk.map e₁ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map, F₁, Sk]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hle⟩; exact ⟨a, ⟨ha, hle⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hle⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hle⟩
    have hS₂ : (optFastSetAt T₂ r).filter
        (fun j ↦ (T₂.tasks (e₂ i)).arrival ≤ (T₂.tasks j).arrival) = Sk.map e₂ := by
      rw [hF₂]; ext y; simp only [Finset.mem_filter, Finset.mem_map, Sk]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hle⟩; refine ⟨a, ⟨ha, ?_⟩, rfl⟩; rwa [heq i, heq a]
      · rintro ⟨a, ⟨ha, hle⟩, rfl⟩; refine ⟨⟨a, ha, rfl⟩, ?_⟩; rwa [← heq i, ← heq a]
    have hload : T₁.fastLoad (Sk.map e₁) = T₂.fastLoad (Sk.map e₂) := by
      rw [TAP.fastLoad_eq_sum, TAP.fastLoad_eq_sum, Finset.sum_map, Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg Task.fast (heq a)
    rw [hS₁, hload, ← hS₂, congrArg Task.arrival (heq i)]
    have hopt_le : fastMakespan T₂ (optFastSetAt T₂ r) ≤ optMakespanAt T₂ r := by
      have hth := optMakespanAt_eq_threshold T₂ r
      rw [assignmentMakespan_eq] at hth
      linarith [le_max_right (slowMakespan T₂ (T₂.arrivedBy r \ optFastSetAt T₂ r))
        (fastMakespan T₂ (optFastSetAt T₂ r))]
    exact le_trans (arrival_add_fastLoad_le_fastMakespan hiF₂) hopt_le

private lemma optMakespanAt_prefix_eq {T₁ T₂ : TAP} {r : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → r < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → r < (T₂.tasks i).arrival) :
    optMakespanAt T₁ r = optMakespanAt T₂ r :=
  le_antisymm (optMakespanAt_prefix_le hk₁ hk₂ heq h₁ h₂)
    (optMakespanAt_prefix_le hk₂ hk₁ (fun i ↦ (heq i).symm) h₂ h₁)

private lemma fastPick_prefix_eq {T₁ T₂ : TAP} {t r b : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival)
    {a₁ : Fin T₁.n → Option (Machine × ℝ)} {a₂ : Fin T₂.n → Option (Machine × ℝ)}
    (hrt : r ≤ t)
    (ha_eq : ∀ i : Fin k, a₁ (finEmb hk₁ i) = a₂ (finEmb hk₂ i)) :
    ∃ p : Option (Fin k),
      fastPick T₁ r a₁ b = p.map (finEmb hk₁) ∧
      fastPick T₂ r a₂ b = p.map (finEmb hk₂) := by
  have hlt₁ : ∀ j : Fin T₁.n, (T₁.tasks j).arrival ≤ r → j.1 < k := fun j hj ↦ by
    by_contra hge; linarith [h₁ j (not_lt.mp hge)]
  have hlt₂ : ∀ j : Fin T₂.n, (T₂.tasks j).arrival ≤ r → j.1 < k := fun j hj ↦ by
    by_contra hge; linarith [h₂ j (not_lt.mp hge)]
  cases hp₁ : fastPick T₁ r a₁ b with
  | none =>
    cases hp₂ : fastPick T₂ r a₂ b with
    | none => exact ⟨none, rfl, rfl⟩
    | some j₂ =>
      exfalso
      obtain ⟨hb, hn₂, ha₂, helig₂, hmax₂⟩ := fastPick_some_spec hp₂
      let i : Fin k := ⟨j₂.1, hlt₂ j₂ ha₂⟩
      have hj₂ : j₂ = finEmb hk₂ i := Fin.ext rfl
      rw [hj₂] at hn₂ ha₂ helig₂ hmax₂
      have hbad := fastPick_none_spec hp₁ hb ((ha_eq i).trans hn₂) (heq i ▸ ha₂) fun x hx1 hx2 ↦ by
        let ix : Fin k := ⟨x.1, hlt₁ x hx2⟩
        have hx : x = finEmb hk₁ ix := Fin.ext rfl
        rw [hx, heq ix, heq i]
        exact hmax₂ (finEmb hk₂ ix) ((ha_eq ix).symm.trans (hx ▸ hx1)) (heq ix ▸ hx ▸ hx2)
      rw [heq i] at hbad; linarith [isEligible_iff.mp helig₂]
  | some j₁ =>
    cases hp₂ : fastPick T₂ r a₂ b with
    | none =>
      exfalso
      obtain ⟨hb, hn₁, ha₁, helig₁, hmax₁⟩ := fastPick_some_spec hp₁
      let i : Fin k := ⟨j₁.1, hlt₁ j₁ ha₁⟩
      have hj₁ : j₁ = finEmb hk₁ i := Fin.ext rfl
      rw [hj₁] at hn₁ ha₁ helig₁ hmax₁
      have hbad := fastPick_none_spec hp₂ hb ((ha_eq i).symm.trans hn₁) (heq i ▸ ha₁)
        fun x hx1 hx2 ↦ by
          let ix : Fin k := ⟨x.1, hlt₂ x hx2⟩
          have hx : x = finEmb hk₂ ix := Fin.ext rfl
          rw [hx, ← heq ix, ← heq i]
          exact hmax₁ (finEmb hk₁ ix) ((ha_eq ix).trans (hx ▸ hx1)) (heq ix ▸ hx ▸ hx2)
      rw [← heq i] at hbad; linarith [isEligible_iff.mp helig₁]
    | some j₂ =>
      obtain ⟨_, hn₁, ha₁, helig₁, hmax₁⟩ := fastPick_some_spec hp₁
      obtain ⟨_, hn₂, ha₂, helig₂, hmax₂⟩ := fastPick_some_spec hp₂
      let i₁ : Fin k := ⟨j₁.1, hlt₁ j₁ ha₁⟩
      let i₂ : Fin k := ⟨j₂.1, hlt₂ j₂ ha₂⟩
      have hj₁ : j₁ = finEmb hk₁ i₁ := Fin.ext rfl
      have hj₂ : j₂ = finEmb hk₂ i₂ := Fin.ext rfl
      have hL₁₂ : (T₁.tasks (finEmb hk₁ i₂)).largeness ≤ (T₁.tasks j₁).largeness :=
        hmax₁ (finEmb hk₁ i₂) ((ha_eq i₂).trans (hj₂ ▸ hn₂)) (heq i₂ ▸ hj₂ ▸ ha₂)
      have hL₂₁ : (T₂.tasks (finEmb hk₂ i₁)).largeness ≤ (T₂.tasks j₂).largeness :=
        hmax₂ (finEmb hk₂ i₁) ((ha_eq i₁).symm.trans (hj₁ ▸ hn₁)) (heq i₁ ▸ hj₁ ▸ ha₁)
      have hLeq : (T₁.tasks (finEmb hk₁ i₂)).largeness = (T₁.tasks j₁).largeness := by
        apply le_antisymm hL₁₂; rw [hj₁, heq i₁, heq i₂, ← hj₂]; exact hL₂₁
      have hLeq' : (T₂.tasks (finEmb hk₂ i₁)).largeness = (T₂.tasks j₂).largeness := by
        rw [← heq i₁, ← hj₁, ← hLeq, heq i₂, ← hj₂]
      have h12 : i₁ ≤ i₂ := (finEmb_le_iff hk₁ i₁ i₂).mp
        (hj₁ ▸ fastPick_some_min hp₁ ((ha_eq i₂).trans (hj₂ ▸ hn₂))
          (heq i₂ ▸ hj₂ ▸ ha₂) hLeq (heq i₂ ▸ hj₂ ▸ helig₂))
      have h21 : i₂ ≤ i₁ := (finEmb_le_iff hk₂ i₂ i₁).mp
        (hj₂ ▸ fastPick_some_min hp₂ ((ha_eq i₁).symm.trans (hj₁ ▸ hn₁))
          (heq i₁ ▸ hj₁ ▸ ha₁) hLeq' (heq i₁ ▸ hj₁ ▸ helig₁))
      have hi : i₁ = i₂ := le_antisymm h12 h21
      exact ⟨some i₁, by simp [hj₁], by simp [hi, hj₂]⟩

private lemma stepAt_prefixRel {T₁ T₂ : TAP} {t r : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival)
    {a₁ : Fin T₁.n → Option (Machine × ℝ)} {a₂ : Fin T₂.n → Option (Machine × ℝ)}
    {b : ℝ} (hrt : r ≤ t)
    (ha_eq : ∀ i : Fin k, a₁ (finEmb hk₁ i) = a₂ (finEmb hk₂ i)) :
    PrefixRel T₁ T₂ t k hk₁ hk₂ (stepAt T₁ r a₁ b) (stepAt T₂ r a₂ b) := by
  have hopt : optMakespanAt T₁ r = optMakespanAt T₂ r :=
    optMakespanAt_prefix_eq hk₁ hk₂ heq
      (fun i hi ↦ lt_of_le_of_lt hrt (h₁ i hi))
      (fun i hi ↦ lt_of_le_of_lt hrt (h₂ i hi))
  have hslow_eq : ∀ i : Fin k,
      slowStep T₁ r a₁ (finEmb hk₁ i) = slowStep T₂ r a₂ (finEmb hk₂ i) := by
    intro i; unfold slowStep; rw [ha_eq i, heq i, hopt]
  obtain ⟨p, hp₁, hp₂⟩ := fastPick_prefix_eq hk₁ hk₂ heq h₁ h₂ hrt hslow_eq (b := b)
  cases p with
  | none =>
    rw [stepAt_of_fastPick_none hp₁, stepAt_of_fastPick_none hp₂]
    exact ⟨rfl, hrt, rfl, hslow_eq⟩
  | some iStar =>
    rw [stepAt_of_fastPick_some hp₁, stepAt_of_fastPick_some hp₂]
    refine ⟨rfl, hrt, by dsimp only; rw [heq iStar], fun j ↦ ?_⟩
    dsimp only
    change Function.update (slowStep T₁ r a₁) (finEmb hk₁ iStar) (some (.fast, r)) (finEmb hk₁ j) =
      Function.update (slowStep T₂ r a₂) (finEmb hk₂ iStar) (some (.fast, r)) (finEmb hk₂ j)
    by_cases hj : j = iStar
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hj ((finEmb hk₁).injective h)),
        Function.update_of_ne (fun h ↦ hj ((finEmb hk₂).injective h))]
      exact hslow_eq j

private lemma nextEventCands_le_t_sub {T₁ T₂ : TAP} {t : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival)
    {st₁ : SimState T₁} {st₂ : SimState T₂}
    (hrel : PrefixRel T₁ T₂ t k hk₁ hk₂ st₁ st₂) {x : ℝ} (hxt : x ≤ t)
    (hx : x ∈ nextEventCands T₁ st₁) : x ∈ nextEventCands T₂ st₂ := by
  classical
  have hass_eq : ∀ i : Fin k, st₁.assign (finEmb hk₁ i) = st₂.assign (finEmb hk₂ i) :=
    hrel.assign_eq
  unfold nextEventCands at hx ⊢; dsimp only at hx ⊢
  rcases Finset.mem_union.mp hx with h12 | h3
  · refine Finset.mem_union_left _ ?_
    rcases Finset.mem_union.mp h12 with h1 | h2
    · refine Finset.mem_union_left _ ?_
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, SimState.mem_unassigned] at hj
      have hjk : j.1 < k := by by_contra hge; linarith [h₁ j (not_lt.mp hge)]
      refine Finset.mem_image.mpr ⟨finEmb hk₂ ⟨j.1, hjk⟩,
        Finset.mem_filter.mpr ⟨SimState.mem_unassigned.mpr ?_, ?_⟩,
        congrArg Task.arrival (heq ⟨j.1, hjk⟩).symm⟩
      · rw [← hass_eq ⟨j.1, hjk⟩]; exact hj.1
      · rw [← hrel.time_eq, ← heq ⟨j.1, hjk⟩]; exact hj.2
    · refine Finset.mem_union_right _ ?_; rwa [← hrel.time_eq, ← hrel.busy_eq]
  · refine Finset.mem_union_right _ ?_
    let Sk : Finset (Fin k) := Finset.univ.filter fun i ↦
      st₁.assign (finEmb hk₁ i) = none ∧ (T₁.tasks (finEmb hk₁ i)).arrival ≤ st₁.time
    have hS₁ : st₁.standby = Sk.map (finEmb hk₁) := by
      ext j; simp only [SimState.mem_standby, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Sk]
      exact ⟨fun ⟨hn, ha⟩ ↦
          ⟨⟨j.1, by by_contra hge; linarith [h₁ j (not_lt.mp hge), hrel.time_le]⟩,
            ⟨hn, ha⟩, Fin.ext rfl⟩,
        fun ⟨i, hi, hje⟩ ↦ hje ▸ hi⟩
    have hS₂ : st₂.standby = Sk.map (finEmb hk₂) := by
      ext j; simp only [SimState.mem_standby, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Sk]
      exact ⟨fun ⟨hn, ha⟩ ↦ by
          have hjk : j.1 < k := by
            by_contra hge; linarith [h₂ j (not_lt.mp hge), hrel.time_le, hrel.time_eq]
          refine ⟨⟨j.1, hjk⟩, ?_, Fin.ext rfl⟩
          rw [hass_eq ⟨j.1, hjk⟩, heq ⟨j.1, hjk⟩, hrel.time_eq]; exact ⟨hn, ha⟩,
        fun ⟨i, hi, hje⟩ ↦ hje ▸ by rw [← hass_eq i, ← heq i, ← hrel.time_eq]; exact hi⟩
    split_ifs at h3 with hc1
    · have hc2 : st₂.busyUntil ≤ st₂.time ∧ st₂.standby.Nonempty :=
        ⟨hrel.busy_eq ▸ hrel.time_eq ▸ hc1.1,
          hS₂.symm ▸ Finset.map_nonempty.mpr (Finset.map_nonempty.mp (hS₁ ▸ hc1.2))⟩
      split_ifs
      have hM : st₁.standby.sup' hc1.2 (fun j ↦ (T₁.tasks j).largeness) =
          st₂.standby.sup' hc2.2 (fun j ↦ (T₂.tasks j).largeness) :=
        le_antisymm
          (Finset.sup'_le hc1.2 _ fun j hj ↦ by
            rcases Finset.mem_map.mp (hS₁ ▸ hj) with ⟨i, hi, rfl⟩
            rw [heq i]
            exact Finset.le_sup' (fun y ↦ (T₂.tasks y).largeness)
              (hS₂.symm ▸ Finset.mem_map_of_mem (finEmb hk₂) hi))
          (Finset.sup'_le hc2.2 _ fun j hj ↦ by
            rcases Finset.mem_map.mp (hS₂ ▸ hj) with ⟨i, hi, rfl⟩
            rw [← heq i]
            exact Finset.le_sup' (fun y ↦ (T₁.tasks y).largeness)
              (hS₁.symm ▸ Finset.mem_map_of_mem (finEmb hk₁) hi))
      rcases Finset.mem_image.mp h3 with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hL, hgt⟩
      rcases Finset.mem_map.mp (hS₁ ▸ hjS) with ⟨i, hi, rfl⟩
      refine Finset.mem_image.mpr ⟨finEmb hk₂ i, Finset.mem_filter.mpr
        ⟨hS₂.symm ▸ Finset.mem_map_of_mem (finEmb hk₂) hi, ?_, ?_⟩, by rw [← heq i]⟩
      · rw [← heq i, ← hM]; exact hL
      · rw [← hrel.time_eq, ← heq i]; exact hgt
    · exact (Finset.notMem_empty _ h3).elim

private lemma nextEventCands_le_t_iff {T₁ T₂ : TAP} {t : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival)
    {st₁ : SimState T₁} {st₂ : SimState T₂}
    (hrel : PrefixRel T₁ T₂ t k hk₁ hk₂ st₁ st₂) {x : ℝ} (hxt : x ≤ t) :
    x ∈ nextEventCands T₁ st₁ ↔ x ∈ nextEventCands T₂ st₂ :=
  ⟨nextEventCands_le_t_sub hk₁ hk₂ heq h₁ h₂ hrel hxt,
    nextEventCands_le_t_sub hk₂ hk₁ (fun i ↦ (heq i).symm) h₂ h₁
      ⟨hrel.time_eq.symm, hrel.time_eq ▸ hrel.time_le, hrel.busy_eq.symm,
        fun i ↦ (hrel.assign_eq i).symm⟩ hxt⟩

private lemma runLoop_nextTime_le_of_none {T : TAP} {fuel : ℕ} {st : SimState T}
    (hv : ValidState T st) (hu : st.unassigned.Nonempty)
    {i : Fin T.n} {m : Machine} {a : ℝ}
    (hnone : st.assign i = none) (hr : (runLoop T (fuel + 1) st).assign i = some (m, a)) :
    nextTime T st ≤ a := by
  classical
  unfold runLoop at hr; simp only [hu, ↓reduceIte] at hr
  set st' := stepAt T (nextTime T st) st.assign st.busyUntil
  cases h1 : st'.assign i with
  | some p =>
    have hp := Option.some.inj ((runLoop_of_some fuel st' i p h1).symm.trans hr)
    have hpa : p.2 = nextTime T st := stepAt_new_assign_time hnone h1
    rw [hp] at hpa; exact hpa.ge
  | none =>
    have hgt := runLoop_new_start_gt fuel st' (validState_step hv hu) i m a h1 hr
    rw [stepAt_time] at hgt; exact hgt.le

private lemma runLoop_prefix_causal {T₁ T₂ : TAP} {t : ℝ} {k : ℕ}
    (hk₁ : k ≤ T₁.n) (hk₂ : k ≤ T₂.n)
    (heq : ∀ i : Fin k, T₁.tasks (finEmb hk₁ i) = T₂.tasks (finEmb hk₂ i))
    (h₁ : ∀ i : Fin T₁.n, k ≤ i.1 → t < (T₁.tasks i).arrival)
    (h₂ : ∀ i : Fin T₂.n, k ≤ i.1 → t < (T₂.tasks i).arrival) :
    ∀ (f₁ f₂ : ℕ) (st₁ : SimState T₁) (st₂ : SimState T₂),
      ValidState T₁ st₁ → ValidState T₂ st₂ →
      st₁.measure ≤ f₁ → st₂.measure ≤ f₂ →
      PrefixRel T₁ T₂ t k hk₁ hk₂ st₁ st₂ →
      ∀ (i : Fin k) (m₁ m₂ : Machine) (a₁ a₂ : ℝ),
        (runLoop T₁ f₁ st₁).assign ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ = some (m₁, a₁) →
        (runLoop T₂ f₂ st₂).assign ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ = some (m₂, a₂) →
        (a₁ ≤ t ∨ a₂ ≤ t) → m₁ = m₂ ∧ a₁ = a₂ := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ st₁ st₂ _ _ _ _ hrel i m₁ m₂ a₁ a₂ hr₁ hr₂ _
    have hrun₂ := runLoop_of_some f₂ st₂ _ (m₁, a₁) ((hrel.assign_eq i).symm.trans hr₁)
    exact Prod.mk.inj (Option.some.inj (hrun₂.symm.trans hr₂))
  | succ f₁ ih =>
    intro f₂ st₁ st₂ hv₁ hv₂ hm₁ hm₂ hrel i m₁ m₂ a₁ a₂ hr₁ hr₂ hle
    classical
    have hdone : ∀ p, st₁.assign ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ = some p → m₁ = m₂ ∧ a₁ = a₂ := by
      intro p hs₁
      have h1' := runLoop_of_some (f₁ + 1) st₁ _ p hs₁
      have h2' := runLoop_of_some f₂ st₂ _ p ((hrel.assign_eq i).symm.trans hs₁)
      exact Prod.mk.inj ((Option.some.inj (h1'.symm.trans hr₁)).symm.trans
        (Option.some.inj (h2'.symm.trans hr₂)))
    by_cases hu₁ : st₁.unassigned.Nonempty
    · by_cases hu₂ : st₂.unassigned.Nonempty
      · have hf₂_pos : 0 < f₂ := by
          have := Finset.card_pos.mpr hu₂; unfold SimState.measure at hm₂; omega
        obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf₂_pos.ne'
        set t₁' := nextTime T₁ st₁; set t₂' := nextTime T₂ st₂
        by_cases hstep : t₁' ≤ t ∨ t₂' ≤ t
        · have ht'_eq : t₁' = t₂' := by
            have hc₁ := nextEventCands_nonempty hv₁ hu₁
            have hc₂ := nextEventCands_nonempty hv₂ hu₂
            have hm₁_mem : t₁' ∈ nextEventCands T₁ st₁ := by
              have : t₁' = (nextEventCands T₁ st₁).min' hc₁ := by
                unfold t₁' nextTime; dsimp only; simp only [hc₁, ↓reduceDIte]
              rw [this]; exact Finset.min'_mem _ hc₁
            have hm₂_mem : t₂' ∈ nextEventCands T₂ st₂ := by
              have : t₂' = (nextEventCands T₂ st₂).min' hc₂ := by
                unfold t₂' nextTime; dsimp only; simp only [hc₂, ↓reduceDIte]
              rw [this]; exact Finset.min'_mem _ hc₂
            have hiff := fun {x} hxt ↦ nextEventCands_le_t_iff hk₁ hk₂ heq h₁ h₂ hrel (x := x) hxt
            rcases hstep with ht₁t | ht₂t
            · have h21 := nextTime_le_of_mem_cands ((hiff ht₁t).mp hm₁_mem)
              exact le_antisymm
                (nextTime_le_of_mem_cands ((hiff (le_trans h21 ht₁t)).mpr hm₂_mem)) h21
            · have h12 := nextTime_le_of_mem_cands ((hiff ht₂t).mpr hm₂_mem)
              exact le_antisymm h12
                (nextTime_le_of_mem_cands ((hiff (le_trans h12 ht₂t)).mp hm₁_mem))
          have ht₁_le : t₁' ≤ t := hstep.elim id (ht'_eq ▸ ·)
          unfold runLoop at hr₁ hr₂; simp only [hu₁, hu₂, ↓reduceIte] at hr₁ hr₂
          have hm₁' : (stepAt T₁ t₁' st₁.assign st₁.busyUntil).measure ≤ f₁ := by
            have := measure_step_lt hv₁ hu₁; dsimp only [t₁']; omega
          have hm₂' : (stepAt T₂ t₂' st₂.assign st₂.busyUntil).measure ≤ f₂' := by
            have := measure_step_lt hv₂ hu₂; dsimp only [t₂']; omega
          have hrel' : PrefixRel T₁ T₂ t k hk₁ hk₂
              (stepAt T₁ t₁' st₁.assign st₁.busyUntil)
              (stepAt T₂ t₂' st₂.assign st₂.busyUntil) := by
            rw [← ht'_eq, ← hrel.busy_eq]
            exact stepAt_prefixRel hk₁ hk₂ heq h₁ h₂ ht₁_le hrel.assign_eq
          exact ih f₂' _ _ (validState_step hv₁ hu₁) (validState_step hv₂ hu₂)
            hm₁' hm₂' hrel' i m₁ m₂ a₁ a₂ hr₁ hr₂ hle
        · push Not at hstep
          cases hs₁ : st₁.assign ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ with
          | some p => exact hdone p hs₁
          | none =>
            exfalso
            rcases hle with ha₁ | ha₂
            · linarith [runLoop_nextTime_le_of_none hv₁ hu₁ hs₁ hr₁]
            · linarith [runLoop_nextTime_le_of_none hv₂ hu₂ ((hrel.assign_eq i).symm.trans hs₁) hr₂]
      · cases hs₂ : st₂.assign ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩ with
        | none =>
          exact (hu₂ ⟨_, SimState.mem_unassigned.mpr hs₂⟩).elim
        | some p => exact hdone p ((hrel.assign_eq i).trans hs₂)
    · cases hs₁ : st₁.assign ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩ with
      | none => exact (hu₁ ⟨_, SimState.mem_unassigned.mpr hs₁⟩).elim
      | some p => exact hdone p hs₁

/-! ### Public definition of Algorithm `H` and its behavioral theorems -/

/-- The eventually-committing schedule produced by Algorithm `H` on a TAP `T` (Section 3.1). -/
noncomputable def algHSchedule (T : TAP) : EventuallyCommittingSchedule T where
  machine i := ((finalState T).assign i).get (finalState_assigned T i) |>.1
  start i := ((finalState T).assign i).get (finalState_assigned T i) |>.2
  arrival_le_start i := by
    have hv := finalState_valid T
    have hget := Option.some_get (finalState_assigned T i)
    exact hv.arrival_le_start i _ _ hget.symm
  fast_disjoint i j hne hi hj := by
    have hv := finalState_valid T
    have hgi : (finalState T).assign i =
        some (.fast, ((finalState T).assign i).get (finalState_assigned T i) |>.2) := by
      rw [← hi]; exact (Option.some_get (finalState_assigned T i)).symm
    have hgj : (finalState T).assign j =
        some (.fast, ((finalState T).assign j).get (finalState_assigned T j) |>.2) := by
      rw [← hj]; exact (Option.some_get (finalState_assigned T j)).symm
    exact hv.fast_disjoint i j _ _ hne hgi hgj

/-- Algorithm `H` (Section 3.1) packaged as a causal online `EventuallyCommittingScheduler`. -/
noncomputable def algH : EventuallyCommittingScheduler where
  schedule := algHSchedule
  causal T₁ T₂ t k hk₁ hk₂ heq h₁ h₂ i hle := by
    by_cases ht0 : 0 ≤ t
    · have hrel0 : PrefixRel T₁ T₂ t k hk₁ hk₂ (initState T₁) (initState T₂) :=
        stepAt_prefixRel hk₁ hk₂ heq h₁ h₂ ht0 (fun _ ↦ rfl)
      have hgi := (Option.some_get (finalState_assigned T₁ ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩)).symm
      have hgj := (Option.some_get (finalState_assigned T₂ ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩)).symm
      exact runLoop_prefix_causal hk₁ hk₂ heq h₁ h₂ (5 * T₁.n + 1) (5 * T₂.n + 1)
        (initState T₁) (initState T₂)
        (validState_initState T₁) (validState_initState T₂)
        (initState_measure_le T₁) (initState_measure_le T₂) hrel0
        i _ _ _ _ hgi hgj hle
    · exfalso
      rcases hle with h | h
      · linarith [(algHSchedule T₁).start_nonneg ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩]
      · linarith [(algHSchedule T₂).start_nonneg ⟨i.1, lt_of_lt_of_le i.2 hk₂⟩]

theorem algH_schedule_eq (T : TAP) : algH.schedule T = algHSchedule T := by rfl

private lemma finalState_assign_eq (T : TAP) (i : Fin T.n) :
    (finalState T).assign i = some ((algHSchedule T).machine i, (algHSchedule T).start i) :=
  (Option.some_get (finalState_assigned T i)).symm

/-- Every task assigned to a slow machine by `H` finishes safely within `φ * C^{start i}`. -/
theorem algH_slow_safe (T : TAP) {i : Fin T.n} (hs : (algHSchedule T).machine i = .slow) :
    (T.tasks i).slow + (algHSchedule T).start i ≤
      Real.goldenRatio * optMakespanAt T ((algHSchedule T).start i) := by
  have h := finalState_assign_eq T i
  rw [hs] at h
  exact (finalState_valid T).slow_safe i _ h

/-- Corollary: every task assigned to a slow machine by `H` finishes within `φ * C^∞`. -/
theorem algH_slow_finish_le (T : TAP) {i : Fin T.n} (hs : (algHSchedule T).machine i = .slow) :
    (algHSchedule T).finishTime i ≤ Real.goldenRatio * optMakespan T := by
  have hsafe := algH_slow_safe T hs
  have hmono : optMakespanAt T ((algHSchedule T).start i) ≤ optMakespan T :=
    optMakespanAt_le_optMakespan T _
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [(algHSchedule T).finishTime_slow hs]
  nlinarith

/-- Every task assigned to `H`'s fast machine fails the slow-check at every time `r` between its
arrival and its start time (`t_i ≤ r ≤ start i`). -/
theorem algH_fast_slowCheck_failed (T : TAP) {i : Fin T.n} {r : ℝ}
    (hf : (algHSchedule T).machine i = .fast)
    (harr : (T.tasks i).arrival ≤ r) (hrle : r ≤ (algHSchedule T).start i) :
    Real.goldenRatio * optMakespanAt T r < (T.tasks i).slow + r := by
  have h := finalState_assign_eq T i
  rw [hf] at h
  exact (finalState_valid T).slowCheck_failed_fast i _ r h harr hrle

/-- Every task started on `H`'s fast machine is eligible at its start time (`f_i / φ ≤ start i`). -/
theorem algH_fast_eligible (T : TAP) {i : Fin T.n} (hf : (algHSchedule T).machine i = .fast) :
    isEligible (T.tasks i) ((algHSchedule T).start i) := by
  have h := finalState_assign_eq T i
  rw [hf] at h
  exact (finalState_valid T).fast_eligible i _ h

/-- Every task `i` started on `H`'s fast machine at time `a = start i` has maximum largeness among
all tasks `j` that arrived by `a`, have not started strictly before `a`, and are not assigned to
a slow machine at time `a`. -/
theorem algH_fast_maximal (T : TAP) {i j : Fin T.n}
    (hf : (algHSchedule T).machine i = .fast)
    (hjarr : (T.tasks j).arrival ≤ (algHSchedule T).start i)
    (hjge : (algHSchedule T).start i ≤ (algHSchedule T).start j)
    (hjnslow : ¬ ((algHSchedule T).machine j = .slow ∧
      (algHSchedule T).start j = (algHSchedule T).start i)) :
    (T.tasks j).largeness ≤ (T.tasks i).largeness := by
  have hi := finalState_assign_eq T i
  rw [hf] at hi
  apply (finalState_valid T).fast_maximal i _ j hi hjarr
  · intro m b hjb
    rw [finalState_assign_eq T j] at hjb
    exact (Prod.mk.inj (Option.some.inj hjb)).2 ▸ hjge
  · intro hjs
    rw [finalState_assign_eq T j] at hjs
    exact hjnslow (Prod.mk.inj (Option.some.inj hjs))

/-- Whenever `H`'s fast machine is not running any task at time `r ≥ 0` and task `j` has maximum
largeness among all tasks with `arrival ≤ r` and `start > r`, task `j` is strictly ineligible at
time `r` (`r < f_j / φ`). -/
theorem algH_idle_ineligible (T : TAP) {r : ℝ} (hr0 : 0 ≤ r)
    (hnobusy : ∀ i, (algHSchedule T).machine i = .fast →
      ¬ ((algHSchedule T).start i ≤ r ∧ r < (algHSchedule T).start i + (T.tasks i).fast))
    {j : Fin T.n} (hjarr : (T.tasks j).arrival ≤ r) (hjgt : r < (algHSchedule T).start j)
    (hjmax : ∀ k, (T.tasks k).arrival ≤ r → r < (algHSchedule T).start k →
      (T.tasks k).largeness ≤ (T.tasks j).largeness) :
    r < (T.tasks j).fast / Real.goldenRatio := by
  have hv := finalState_valid T
  have hrle : r ≤ (finalState T).time := by
    have hle := hv.start_le_time j _ _ (finalState_assign_eq T j)
    linarith
  apply hv.idle_ineligible r hr0 hrle
  · intro i a hia
    rw [finalState_assign_eq T i] at hia
    rcases Prod.mk.inj (Option.some.inj hia) with ⟨hm, hs⟩
    rw [← hs]
    exact hnobusy i hm
  · exact hjarr
  · intro m b hjb
    rw [finalState_assign_eq T j] at hjb
    exact (Prod.mk.inj (Option.some.inj hjb)).2 ▸ hjgt
  · intro k hkarr hkgt
    apply hjmax k hkarr
    exact hkgt _ _ (finalState_assign_eq T k)

end Papers.arxiv_2602_22108
