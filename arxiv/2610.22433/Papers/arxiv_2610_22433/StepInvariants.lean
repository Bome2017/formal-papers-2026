module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wei Zhang, Yunyi Zhao, Zuming
   Liu, Wei Zhou, Boon Ping Gan, "BOLT: Multi-Bottleneck Bound-Guided Learning for Flexible
   Job-Shop Scheduling with Time Lags and Resource-Coupled Transport", arXiv:2610.22433 (v1),
   https://arxiv.org/abs/2610.22433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22433.Invariants

import Mathlib.Tactic.Linarith

/-!
# Inductive Preservation of State Invariants Across Transitions and Reachability

Inductive preservation of `StateInvariant` across every `Step` constructor and multi-step
`Reachable`/`IsReachable` closure for resource clocks, vehicle logs, and operation statuses.

## Main declarations

- `Papers.arxiv_2610_22433.StateInvariant.step`,
  `Papers.arxiv_2610_22433.stateInvariant_of_reachable`.
- `Papers.arxiv_2610_22433.mchBusy_mono_of_reachable`,
  `Papers.arxiv_2610_22433.vehFree_mono_of_reachable`,
  `Papers.arxiv_2610_22433.jobReady_mono_of_reachable`,
  `Papers.arxiv_2610_22433.vehLog_prefix_of_reachable`.
- `Papers.arxiv_2610_22433.opStatus_realized_of_reachable`,
  `Papers.arxiv_2610_22433.opStatus_inTransitServed_of_reachable`,
  `Papers.arxiv_2610_22433.opStatus_inTransitUnserved_of_reachable`.

## Source correspondence

- `theory.tex`,
  `supplementary.pdf` (Section XI).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Factored operation-invariant preservation helpers -/

private lemma op_inv_realized_preserved {inst : JobShopInstance} {s s' : ScheduleState inst}
    (hinv : StateInvariant inst s)
    (hm_mono : ∀ m, s.mchBusy m ≤ s'.mchBusy m)
    (hj_mono : ∀ i, s.jobReady i ≤ s'.jobReady i)
    (o₀ o' : OpId inst)
    (hother : ∀ q, q ≠ o₀ → s'.opStatus q = s.opStatus q)
    (hnot_real : ∀ p, predOp? inst o' = some p → p ≠ o₀)
    {m' : Fin inst.numMachines} {st' comp' : ℝ}
    (hs : s.opStatus o' = .realized m' st' comp') :
    m' ∈ inst.elig o'.job o'.idx ∧ 0 ≤ st' ∧ comp' = st' + inst.proc o'.job o'.idx m' ∧
    comp' ≤ s'.mchBusy m' ∧ comp' + inst.lag o'.job o'.idx ≤ s'.jobReady o'.job ∧
    (match predOp? inst o' with
    | none => True
    | some p => ∃ mPrev stPrev compPrev,
      s'.opStatus p = .realized mPrev stPrev compPrev ∧
      (inst.cell mPrev = inst.cell m' → compPrev + inst.lag p.job p.idx ≤ st') ∧
      (inst.cell mPrev ≠ inst.cell m' →
        compPrev + inst.lag p.job p.idx + inst.tau (inst.cell mPrev) (inst.cell m') ≤ st')) := by
  have ho := hinv.op_inv o'
  rw [hs] at ho
  rcases ho with ⟨hm', hst', hcomp', hbusy, hjr, hpred⟩
  refine ⟨hm', hst', hcomp', hbusy.trans (hm_mono m'), hjr.trans (hj_mono o'.job), ?_⟩
  cases hpp : predOp? inst o' with
  | none => trivial
  | some p =>
    rw [hpp] at hpred
    rcases hpred with ⟨mP, stP, compP, hsp, hsame, hdiff⟩
    exact ⟨mP, stP, compP, (hother p (hnot_real p hpp)).trans hsp, hsame, hdiff⟩

private lemma op_inv_inTransitUnserved_preserved {inst : JobShopInstance}
    {s s' : ScheduleState inst} (hinv : StateInvariant inst s)
    (o₀ o' : OpId inst)
    (hother : ∀ q, q ≠ o₀ → s'.opStatus q = s.opStatus q)
    {m' : Fin inst.numMachines} {a' : Fin inst.numCells} {rel' cHat' : ℝ}
    (hs : s.opStatus o' = .inTransitUnserved m' a' rel' cHat')
    (hpred_ne : ∀ p stP compP mP, s.opStatus p = .realized mP stP compP → p ≠ o₀)
    (hbusy' : s'.mchBusy m' = s.mchBusy m')
    (hjr' : s'.jobReady o'.job = s.jobReady o'.job)
    (hnot_real₀ : ∀ st comp, s'.opStatus o₀ = .realized m' st comp → False)
    (hnot_tr₀ : isInTransitOn inst s' m' o₀ = false) :
    m' ∈ inst.elig o'.job o'.idx ∧
    (∃ p mPrev stPrev compPrev, predOp? inst o' = some p ∧
      s'.opStatus p = .realized mPrev stPrev compPrev ∧
      a' = inst.cell mPrev ∧ a' ≠ inst.cell m' ∧
      compPrev + inst.lag p.job p.idx ≤ rel') ∧
    cHat' = rel' + inst.tau a' (inst.cell m') + inst.proc o'.job o'.idx m' ∧
    s'.mchBusy m' = cHat' ∧
    s'.jobReady o'.job ≤ rel' ∧
    (∀ o₂ st₂ comp₂, s'.opStatus o₂ = .realized m' st₂ comp₂ → comp₂ ≤ rel') ∧
    (∀ o'', o'' ≠ o' → isInTransitOn inst s' m' o'' = false) := by
  have ho := hinv.op_inv o'
  rw [hs] at ho
  rcases ho with ⟨hm', ⟨p, mP, stP, compP, hp, hsp, ha, had, hrel⟩, hcHat', hbusy, hjr,
    hdisj, huniq⟩
  refine ⟨hm', ⟨p, mP, stP, compP, hp, (hother p (hpred_ne p stP compP mP hsp)).trans hsp,
    ha, had, hrel⟩, hcHat', hbusy'.trans hbusy, hjr'.symm ▸ hjr, ?_, ?_⟩
  · intro o₂ st₂ comp₂ ho₂
    by_cases h2 : o₂ = o₀
    · subst h2
      exact absurd ho₂ (hnot_real₀ st₂ comp₂)
    · rw [hother o₂ h2] at ho₂
      exact hdisj o₂ st₂ comp₂ ho₂
  · intro o'' ho''
    by_cases h'' : o'' = o₀
    · subst h''
      exact hnot_tr₀
    · have hu := huniq o'' ho''
      rw [isInTransitOn_def] at hu
      rw [isInTransitOn_def, hother o'' h'']
      exact hu

private lemma op_inv_inTransitServed_preserved {inst : JobShopInstance}
    {s s' : ScheduleState inst} (hinv : StateInvariant inst s)
    (hv_mono : ∀ v, s.vehFree v ≤ s'.vehFree v)
    (o₀ o' : OpId inst)
    (hother : ∀ q, q ≠ o₀ → s'.opStatus q = s.opStatus q)
    {m' : Fin inst.numMachines} {a' : Fin inst.numCells} {rel' cHat' : ℝ}
    {v' : Fin inst.numVehicles} {z' : Fin inst.numCells} {e' d' ar' c' : ℝ}
    (hs : s.opStatus o' = .inTransitServed m' a' rel' cHat' v' z' e' d' ar' c')
    (hpred_ne : ∀ p stP compP mP, s.opStatus p = .realized mP stP compP → p ≠ o₀)
    (hbusy' : s'.mchBusy m' = s.mchBusy m')
    (hjr' : s'.jobReady o'.job = s.jobReady o'.job)
    (hnot_real₀ : ∀ st comp, s'.opStatus o₀ = .realized m' st comp → False)
    (hnot_tr₀ : isInTransitOn inst s' m' o₀ = false) :
    m' ∈ inst.elig o'.job o'.idx ∧
    (∃ p mPrev stPrev compPrev, predOp? inst o' = some p ∧
      s'.opStatus p = .realized mPrev stPrev compPrev ∧
      a' = inst.cell mPrev ∧ a' ≠ inst.cell m' ∧
      compPrev + inst.lag p.job p.idx ≤ rel') ∧
    cHat' = rel' + inst.tau a' (inst.cell m') + inst.proc o'.job o'.idx m' ∧
    rel' ≤ e' ∧ d' = e' + inst.tauEmpty z' a' ∧
    ar' = d' + inst.tau a' (inst.cell m') ∧ c' = ar' + inst.proc o'.job o'.idx m' ∧
    s'.mchBusy m' = cHat' ∧ s'.jobReady o'.job ≤ rel' ∧ ar' ≤ s'.vehFree v' ∧
    (∀ o₂ st₂ comp₂, s'.opStatus o₂ = .realized m' st₂ comp₂ → comp₂ ≤ rel') ∧
    (∀ o'', o'' ≠ o' → isInTransitOn inst s' m' o'' = false) := by
  have ho := hinv.op_inv o'
  rw [hs] at ho
  rcases ho with ⟨hm', ⟨p, mP, stP, compP, hp, hsp, ha, had, hrel⟩, hcHat',
    hrel', hdep', harr', hcomp', hbusy, hjr, hvf, hdisj, huniq⟩
  refine ⟨hm', ⟨p, mP, stP, compP, hp, (hother p (hpred_ne p stP compP mP hsp)).trans hsp,
    ha, had, hrel⟩, hcHat', hrel', hdep', harr', hcomp', hbusy'.trans hbusy,
    hjr'.symm ▸ hjr, hvf.trans (hv_mono v'), ?_, ?_⟩
  · intro o₂ st₂ comp₂ ho₂
    by_cases h2 : o₂ = o₀
    · subst h2
      exact absurd ho₂ (hnot_real₀ st₂ comp₂)
    · rw [hother o₂ h2] at ho₂
      exact hdisj o₂ st₂ comp₂ ho₂
  · intro o'' ho''
    by_cases h'' : o'' = o₀
    · subst h''
      exact hnot_tr₀
    · have hu := huniq o'' ho''
      rw [isInTransitOn_def] at hu
      rw [isInTransitOn_def, hother o'' h'']
      exact hu

/-! ### Factored single-step preservation proofs -/

private lemma stateInvariant_commitSameCell (inst : JobShopInstance) {s : ScheduleState inst}
    (hinv : StateInvariant inst s) (i : Fin inst.numJobs) (j : ℕ) (hj : j < inst.numOps i)
    (m : Fin inst.numMachines) (hm : m ∈ inst.elig i ⟨j, hj⟩)
    (huncomm : s.opStatus ⟨i, ⟨j, hj⟩⟩ = .uncommitted)
    (hunres : ¬ IsMchReserved inst s m)
    (hstep : Step inst s (commitSameCellState inst s ⟨i, ⟨j, hj⟩⟩ m))
    (hpred_in_order : ∀ j₁ (h₁ : j₁ < inst.numOps i), j₁ < j →
      ∃ m₁ st₁ comp₁, s.opStatus ⟨i, ⟨j₁, h₁⟩⟩ = .realized m₁ st₁ comp₁)
    (hpred_op_inv : match predOp? inst ⟨i, ⟨j, hj⟩⟩ with
      | none => True
      | some p => ∃ mP stP compP,
        s.opStatus p = .realized mP stP compP ∧ inst.cell mP = inst.cell m ∧
        compP + inst.lag p.job p.idx ≤ max (s.jobReady i) (s.mchBusy m)) :
    StateInvariant inst (commitSameCellState inst s ⟨i, ⟨j, hj⟩⟩ m) := by
  let o : OpId inst := ⟨i, ⟨j, hj⟩⟩
  let st := max (s.jobReady i) (s.mchBusy m)
  let comp := st + inst.proc i ⟨j, hj⟩ m
  have hm_mono := mchBusy_mono_of_step inst hinv hstep
  have hj_mono := jobReady_mono_of_step inst hinv hstep
  have hst_nn : 0 ≤ st := (hinv.jobReady_nonneg i).trans (le_max_left _ _)
  have hp := inst.proc_pos i ⟨j, hj⟩ m hm
  have hl := inst.lag_nonneg i ⟨j, hj⟩
  have hunres' := (not_isMchReserved_iff inst s m).mp hunres
  have hother : ∀ q, q ≠ o → (commitSameCellState inst s o m).opStatus q = s.opStatus q :=
    fun q hq ↦ by simp [hq]
  have hne_real : ∀ p stP compP mP, s.opStatus p = .realized mP stP compP → p ≠ o :=
    fun p _ _ _ hsp h ↦ by rw [h, huncomm] at hsp; exact absurd hsp (by simp)
  have hjob_ne_it : ∀ q, q ≠ o →
      ((∃ m' a' rel' cHat', s.opStatus q = .inTransitUnserved m' a' rel' cHat') ∨
       (∃ m' a' rel' cHat' v' z' e' d' ar' c',
         s.opStatus q = .inTransitServed m' a' rel' cHat' v' z' e' d' ar' c')) →
      q.job ≠ i := by
    intro q hqo hq hqi
    rcases q with ⟨qi, ⟨qj, hqj⟩⟩
    dsimp at hqi; subst hqi
    rcases Nat.lt_trichotomy qj j with hlt | rfl | hgt
    · obtain ⟨_, _, _, hreal⟩ := hpred_in_order qj hqj hlt
      rw [hreal] at hq
      rcases hq with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;> simp at h
    · exact hqo rfl
    · have hne_u : s.opStatus ⟨qi, ⟨qj, hqj⟩⟩ ≠ .uncommitted := by
        rcases hq with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;>
          rw [h] <;> simp
      obtain ⟨_, _, _, hreal⟩ := hinv.in_order qi j qj hj hqj hgt hne_u
      rw [show (⟨qi, ⟨j, hj⟩⟩ : OpId inst) = o from rfl, huncomm] at hreal
      simp at hreal
  refine ⟨?_, fun v ↦ by simpa using hinv.vehFree_nonneg v, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v ↦ by simpa using hinv.vehLog_chain v, fun v ↦ by simpa using hinv.vehLog_nodup v,
    fun v₁ v₂ hne ↦ by simpa using hinv.vehLog_disjoint v₁ v₂ hne, ?_, ?_, ?_⟩
  · intro m'
    by_cases h : m' = m
    · subst h; simp only [commitSameCellState_mchBusy, ↓reduceIte]; linarith
    · simp [h, hinv.mchBusy_nonneg m']
  · intro i'
    by_cases h : i' = i
    · subst h; simp only [commitSameCellState_jobReady, ↓reduceIte]; linarith
    · simp [h, hinv.jobReady_nonneg i']
  · intro i' j₁ j₂ h₁ h₂ hj12 hne
    by_cases heq : (⟨i', ⟨j₂, h₂⟩⟩ : OpId inst) = o
    · have hi' : i' = i := congrArg OpId.job heq
      subst hi'
      have hj2 : j₂ = j := by simpa [o] using congrArg (fun x ↦ x.idx.val) heq
      have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
        have := congrArg (fun x ↦ x.idx.val) h
        simp [o] at this; omega
      obtain ⟨m₁, st₁, comp₁, hstat⟩ := hpred_in_order j₁ h₁ (by omega)
      exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
    · have hne_s : s.opStatus ⟨i', ⟨j₂, h₂⟩⟩ ≠ .uncommitted := by
        rw [hother _ heq] at hne; exact hne
      obtain ⟨m₁, st₁, comp₁, hstat⟩ := hinv.in_order i' j₁ j₂ h₁ h₂ hj12 hne_s
      have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
        rw [h, huncomm] at hstat; exact absurd hstat (by simp)
      exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
  · intro o'
    by_cases heq : o' = o
    · subst heq
      rw [show (commitSameCellState inst s o m).opStatus o = .realized m st comp by
        simp [o, st, comp]]
      refine ⟨hm, hst_nn, rfl, by simp [st, comp], by simp [o, st, comp], ?_⟩
      cases hpp : predOp? inst o with
      | none => trivial
      | some p =>
        rw [hpp] at hpred_op_inv
        rcases hpred_op_inv with ⟨mP, stP, compP, hsp, hsame, hle⟩
        refine ⟨mP, stP, compP, (hother p (hne_real p stP compP mP hsp)).trans hsp,
          fun _ ↦ hle, fun hdiff ↦ absurd hsame hdiff⟩
    · cases hs : s.opStatus o' with
      | uncommitted => rw [hother o' heq, hs]; trivial
      | inTransitUnserved m' a' rel' cHat' =>
        have hmne : m' ≠ m := fun h ↦ by
          subst h; have h0 := hunres' o'
          rw [isInTransitOn_inTransitUnserved _ _ _ _ _ _ _ _ hs] at h0
          simp at h0
        have hjne : o'.job ≠ i := hjob_ne_it o' heq (Or.inl ⟨m', a', rel', cHat', hs⟩)
        rw [hother o' heq, hs]
        exact op_inv_inTransitUnserved_preserved hinv o o' hother hs hne_real
          (by rw [commitSameCellState_mchBusy, ite_eq_right_iff]; exact fun h ↦ absurd h hmne)
          (by rw [commitSameCellState_jobReady, ite_eq_right_iff]; exact fun h ↦ absurd h hjne)
          (fun _ _ ho₀ ↦ by
            simp only [commitSameCellState_opStatus, ↓reduceIte,
              OpStatus.realized.injEq] at ho₀
            exact hmne ho₀.1.symm)
          (by simp [isInTransitOn_def])
      | inTransitServed m' a' rel' cHat' v' z' e' d' ar' c' =>
        have hmne : m' ≠ m := fun h ↦ by
          subst h; have h0 := hunres' o'
          rw [isInTransitOn_inTransitServed inst s m' m' o' a' rel' cHat' v' z' e' d' ar' c' hs]
            at h0
          simp at h0
        have hjne : o'.job ≠ i :=
          hjob_ne_it o' heq (Or.inr ⟨m', a', rel', cHat', v', z', e', d', ar', c', hs⟩)
        rw [hother o' heq, hs]
        exact op_inv_inTransitServed_preserved hinv (fun _ ↦ by simp) o o' hother hs
          hne_real
          (by rw [commitSameCellState_mchBusy, ite_eq_right_iff]; exact fun h ↦ absurd h hmne)
          (by rw [commitSameCellState_jobReady, ite_eq_right_iff]; exact fun h ↦ absurd h hjne)
          (fun _ _ ho₀ ↦ by
            simp only [commitSameCellState_opStatus, ↓reduceIte,
              OpStatus.realized.injEq] at ho₀
            exact hmne ho₀.1.symm)
          (by simp [isInTransitOn_def])
      | realized m' st' comp' =>
        rw [hother o' heq, hs]
        exact op_inv_realized_preserved hinv hm_mono hj_mono o o' hother
          (fun p hpp ↦ by
            have ho := hinv.op_inv o'; rw [hs, hpp] at ho
            rcases ho.2.2.2.2.2 with ⟨mP, stP, compP, hsp, _⟩
            exact hne_real p stP compP mP hsp) hs
  · intro o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
    by_cases h1o : o₁ = o
    · subst h1o
      simp only [o, commitSameCellState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at h1
      rw [hother o₂ hne.symm] at h2
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have ho₂ := hinv.op_inv o₂; rw [h2] at ho₂
      exact Or.inr (ho₂.2.2.2.1.trans (le_max_right _ _))
    · by_cases h2o : o₂ = o
      · subst h2o
        rw [hother o₁ h1o] at h1
        simp only [o, commitSameCellState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl⟩
        have ho₁ := hinv.op_inv o₁; rw [h1] at ho₁
        exact Or.inl (ho₁.2.2.2.1.trans (le_max_right _ _))
      · rw [hother o₁ h1o] at h1; rw [hother o₂ h2o] at h2
        exact hinv.realized_disjoint o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
  · intro m'
    by_cases h : m' = m
    · subst h; right; left
      exact ⟨o, st, comp, by simp [o, st, comp], by simp [st, comp]⟩
    · simp only [commitSameCellState_mchBusy, h, ↓reduceIte]
      rcases hinv.mchBusy_upper m' with h0' | ⟨o', st', comp', ho', hb'⟩ |
        ⟨o', a', rel', cHat', ho', hb'⟩ |
        ⟨o', a', rel', cHat', v', z', e', d', ar', c', ho', hb'⟩
      · exact Or.inl h0'
      · exact Or.inr (Or.inl ⟨o', st', comp',
          (hother o' (hne_real o' st' comp' m' ho')).trans ho', hb'⟩)
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr (Or.inl ⟨o', a', rel', cHat', (hother o' ho'o).trans ho', hb'⟩))
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr (Or.inr ⟨o', a', rel', cHat', v', z', e', d', ar', c',
          (hother o' ho'o).trans ho', hb'⟩))
  · intro v
    simp only [commitSameCellState_vehFree]
    rcases hinv.vehFree_upper v with h0' |
      ⟨o', m', a', rel', cHat', z', e', d', ar', c', ho', hv'⟩ |
      ⟨o', m', st', comp', ho', hv'⟩
    · exact Or.inl h0'
    · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
      exact Or.inr (Or.inl ⟨o', m', a', rel', cHat', z', e', d', ar', c',
        (hother o' ho'o).trans ho', hv'⟩)
    · exact Or.inr (Or.inr ⟨o', m', st', comp',
        (hother o' (hne_real o' st' comp' m' ho')).trans ho', hv'⟩)
  · intro v t ht
    rw [commitSameCellState_vehLog] at ht
    rcases hinv.vehLog_task_inv v t ht with
      ⟨⟨p, mP, stP, compP, hp, hsp, ha, hne, hdep⟩, hstat⟩
    have hto : t.op ≠ o := by
      rcases hstat with ⟨m', _, _, _, hst, _⟩ | ⟨m', c', hst, _⟩
      · exact fun h ↦ by rw [h, huncomm] at hst; exact absurd hst (by simp)
      · exact hne_real t.op t.arrival c' m' hst
    refine ⟨⟨p, mP, stP, compP, hp, (hother p (hne_real p stP compP mP hsp)).trans hsp,
      ha, hne, hdep⟩, ?_⟩
    rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨m', c', hst, hcm⟩
    · exact Or.inl ⟨m', rel', cHat', c', (hother t.op hto).trans hst, hcm⟩
    · exact Or.inr ⟨m', c', (hother t.op hto).trans hst, hcm⟩
  · intro o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
    have ho' : o' ≠ o := fun h ↦ by
      rw [h] at hst
      simp [o] at hst
    rw [hother o' ho'] at hst
    simpa using hinv.vehLog_mem_of_inTransitServed o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
  · intro o' p m' mP st' comp' stP compP hp ho' hp' hdiff
    by_cases ho'o : o' = o
    · subst ho'o
      rw [hp] at hpred_op_inv
      rcases hpred_op_inv with ⟨mP₀, stP₀, compP₀, hsp₀, hsame₀, _⟩
      have hpo : p ≠ o := hne_real p stP₀ compP₀ mP₀ hsp₀
      rw [hother p hpo, hsp₀, OpStatus.realized.injEq] at hp'
      simp only [o, commitSameCellState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at ho'
      rw [← ho'.1, ← hp'.1] at hdiff
      exact absurd hsame₀ hdiff
    · rw [hother o' ho'o] at ho'
      have hpo : p ≠ o := by
        intro hpo
        subst hpo
        rw [predOp?_eq_some_iff] at hp
        rcases hp with ⟨hlt, ho'_eq⟩
        have hne_u : s.opStatus o' ≠ .uncommitted := by rw [ho']; simp
        have hidx := hinv.in_order i j (j + 1) hj (by simpa [o] using hlt) (Nat.lt_succ_self j)
          (by simpa [ho'_eq, o] using hne_u)
        rcases hidx with ⟨m₁, st₁, comp₁, hstat⟩
        rw [show (⟨i, ⟨j, hj⟩⟩ : OpId inst) = o from rfl, huncomm] at hstat
        exact absurd hstat (by simp)
      rw [hother p hpo] at hp'
      simpa using hinv.vehLog_mem_of_realized_diff o' p m' mP st' comp' stP compP hp ho' hp' hdiff

private lemma stateInvariant_commitSuccInTransit (inst : JobShopInstance) {s : ScheduleState inst}
    (hinv : StateInvariant inst s) (i : Fin inst.numJobs) (j : ℕ)
    (hj : j + 1 < inst.numOps i) (m mPrev : Fin inst.numMachines) (stPrev compPrev : ℝ)
    (hm : m ∈ inst.elig i ⟨j + 1, hj⟩)
    (huncomm : s.opStatus ⟨i, ⟨j + 1, hj⟩⟩ = .uncommitted)
    (hunres : ¬ IsMchReserved inst s m)
    (hprev : s.opStatus ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ = .realized mPrev stPrev compPrev)
    (hdiff : inst.cell mPrev ≠ inst.cell m) :
    StateInvariant inst (commitInTransitState inst s ⟨i, ⟨j + 1, hj⟩⟩ m (inst.cell mPrev)) := by
  let o : OpId inst := ⟨i, ⟨j + 1, hj⟩⟩
  let p₀ : OpId inst := ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩
  let a := inst.cell mPrev
  let rel := max (s.jobReady i) (s.mchBusy m)
  let cHat := rel + inst.tau a (inst.cell m) + inst.proc i ⟨j + 1, hj⟩ m
  let s' := commitInTransitState inst s o m a
  have hstep :=
    Step.commitSuccInTransit s i j hj m mPrev stPrev compPrev hm huncomm hunres hprev hdiff
  have hm_mono := mchBusy_mono_of_step inst hinv hstep
  have hp := inst.proc_pos i ⟨j + 1, hj⟩ m hm
  have ht := inst.tau_nonneg a (inst.cell m)
  have hrel_nn : 0 ≤ rel := (hinv.jobReady_nonneg i).trans (le_max_left _ _)
  have hunres' := (not_isMchReserved_iff inst s m).mp hunres
  have hp_inv := hinv.op_inv p₀
  rw [hprev] at hp_inv
  have hother : ∀ q, q ≠ o → s'.opStatus q = s.opStatus q := fun q hq ↦ by simp [s', hq]
  have hne_real : ∀ p stP compP mP, s.opStatus p = .realized mP stP compP → p ≠ o :=
    fun p _ _ _ hsp h ↦ by rw [h, huncomm] at hsp; exact absurd hsp (by simp)
  refine ⟨?_, fun v ↦ by simpa using hinv.vehFree_nonneg v,
    fun i' ↦ by simpa using hinv.jobReady_nonneg i', ?_, ?_, ?_, ?_, ?_,
    fun v ↦ by simpa using hinv.vehLog_chain v,
    fun v ↦ by simpa using hinv.vehLog_nodup v,
    fun v₁ v₂ hne ↦ by simpa using hinv.vehLog_disjoint v₁ v₂ hne, ?_, ?_, ?_⟩
  · intro m'
    by_cases h : m' = m
    · subst h; simp only [commitInTransitState_mchBusy, ↓reduceIte]; linarith
    · simp [h, hinv.mchBusy_nonneg m']
  · intro i' j₁ j₂ h₁ h₂ hj12 hne
    by_cases heq : (⟨i', ⟨j₂, h₂⟩⟩ : OpId inst) = o
    · have hi' : i' = i := congrArg OpId.job heq
      subst hi'
      have hj2 : j₂ = j + 1 := by simpa [o] using congrArg (fun x ↦ x.idx.val) heq
      have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
        have := congrArg (fun x ↦ x.idx.val) h; simp [o] at this; omega
      by_cases hj1j : j₁ = j
      · subst hj1j
        exact ⟨mPrev, stPrev, compPrev, (hother _ h1o).trans hprev⟩
      · have hne_p : s.opStatus p₀ ≠ .uncommitted := by rw [hprev]; simp
        obtain ⟨m₁, st₁, comp₁, hstat⟩ :=
          hinv.in_order i' j₁ j h₁ (Nat.lt_of_succ_lt hj) (by omega) hne_p
        exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
    · have hne_s : s.opStatus ⟨i', ⟨j₂, h₂⟩⟩ ≠ .uncommitted := by
        rw [hother _ heq] at hne; exact hne
      obtain ⟨m₁, st₁, comp₁, hstat⟩ := hinv.in_order i' j₁ j₂ h₁ h₂ hj12 hne_s
      have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
        rw [h, huncomm] at hstat; exact absurd hstat (by simp)
      exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
  · intro o'
    by_cases heq : o' = o
    · subst heq
      rw [show s'.opStatus o = .inTransitUnserved m a rel cHat by simp [s', o, rel, cHat, a]]
      have hpo : p₀ ≠ o := fun h ↦ by
        have := congrArg (fun x ↦ x.idx.val) h; simp [p₀, o] at this
      refine ⟨hm, ⟨p₀, mPrev, stPrev, compPrev, predOp?_succ inst i j hj,
          (hother p₀ hpo).trans hprev, rfl, hdiff,
          hp_inv.2.2.2.2.1.trans (le_max_left _ _)⟩,
        rfl, by simp [rel, cHat, a],
        by rw [commitInTransitState_jobReady]; exact le_max_left _ _, ?_, ?_⟩
      · intro o₂ st₂ comp₂ ho₂
        have ho2o : o₂ ≠ o := fun h ↦ by
          rw [h] at ho₂; simp [o] at ho₂
        rw [hother o₂ ho2o] at ho₂
        have ho₂_inv := hinv.op_inv o₂; rw [ho₂] at ho₂_inv
        exact ho₂_inv.2.2.2.1.trans (le_max_right _ _)
      · intro o'' ho''
        have hu := hunres' o''
        rw [isInTransitOn_def] at hu
        rw [isInTransitOn_def, hother o'' ho'']
        exact hu
    · cases hs : s.opStatus o' with
      | uncommitted => rw [hother o' heq, hs]; trivial
      | inTransitUnserved m' a' rel' cHat' =>
        have hmne : m' ≠ m := fun h ↦ by
          subst h; have h0 := hunres' o'
          rw [isInTransitOn_inTransitUnserved _ _ _ _ _ _ _ _ hs] at h0
          simp at h0
        rw [hother o' heq, hs]
        exact op_inv_inTransitUnserved_preserved (s' := s') hinv o o' hother hs hne_real
          (by simp [s', hmne]) (by simp [s']) (fun _ _ ho₀ ↦ by simp [s'] at ho₀)
          (by simp [s', isInTransitOn_def, hmne.symm])
      | inTransitServed m' a' rel' cHat' v' z' e' d' ar' c' =>
        have hmne : m' ≠ m := fun h ↦ by
          subst h; have h0 := hunres' o'
          rw [isInTransitOn_inTransitServed inst s m' m' o' a' rel' cHat' v' z' e' d' ar' c' hs]
            at h0
          simp at h0
        rw [hother o' heq, hs]
        exact op_inv_inTransitServed_preserved (s' := s') hinv (fun _ ↦ by simp [s'])
          o o' hother hs hne_real
          (by simp [s', hmne]) (by simp [s']) (fun _ _ ho₀ ↦ by simp [s'] at ho₀)
          (by simp [s', isInTransitOn_def, hmne.symm])
      | realized m' st' comp' =>
        rw [hother o' heq, hs]
        exact op_inv_realized_preserved (s' := s') hinv hm_mono (fun _ ↦ by simp [s']) o o' hother
          (fun p hpp ↦ by
            have ho := hinv.op_inv o'; rw [hs, hpp] at ho
            rcases ho.2.2.2.2.2 with ⟨mP, stP, compP, hsp, _⟩
            exact hne_real p stP compP mP hsp) hs
  · intro o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
    have h1o : o₁ ≠ o := fun h ↦ by rw [h] at h1; simp [o] at h1
    have h2o : o₂ ≠ o := fun h ↦ by rw [h] at h2; simp [o] at h2
    rw [hother o₁ h1o] at h1; rw [hother o₂ h2o] at h2
    exact hinv.realized_disjoint o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
  · intro m'
    by_cases h : m' = m
    · subst h; right; right; left
      refine ⟨o, a, rel, cHat, ?_, ?_⟩
      · simp only [o, commitInTransitState_opStatus, ↓reduceIte]; rfl
      · simp only [commitInTransitState_mchBusy, ↓reduceIte]; rfl
    · simp only [commitInTransitState_mchBusy, h, ↓reduceIte]
      rcases hinv.mchBusy_upper m' with h0' | ⟨o', st', comp', ho', hb'⟩ |
        ⟨o', a', rel', cHat', ho', hb'⟩ |
        ⟨o', a', rel', cHat', v', z', e', d', ar', c', ho', hb'⟩
      · exact Or.inl h0'
      · exact Or.inr (Or.inl ⟨o', st', comp',
          (hother o' (hne_real o' st' comp' m' ho')).trans ho', hb'⟩)
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr (Or.inl ⟨o', a', rel', cHat', (hother o' ho'o).trans ho', hb'⟩))
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr (Or.inr ⟨o', a', rel', cHat', v', z', e', d', ar', c',
          (hother o' ho'o).trans ho', hb'⟩))
  · intro v
    simp only [commitInTransitState_vehFree]
    rcases hinv.vehFree_upper v with h0' |
      ⟨o', m', a', rel', cHat', z', e', d', ar', c', ho', hv'⟩ |
      ⟨o', m', st', comp', ho', hv'⟩
    · exact Or.inl h0'
    · have ho'o : o' ≠ o := fun h' ↦ by rw [h', huncomm] at ho'; exact absurd ho' (by simp)
      exact Or.inr (Or.inl ⟨o', m', a', rel', cHat', z', e', d', ar', c',
        (hother o' ho'o).trans ho', hv'⟩)
    · exact Or.inr (Or.inr ⟨o', m', st', comp',
        (hother o' (hne_real o' st' comp' m' ho')).trans ho', hv'⟩)
  · intro v t ht
    rw [commitInTransitState_vehLog] at ht
    rcases hinv.vehLog_task_inv v t ht with
      ⟨⟨p, mP, stP, compP, hp, hsp, ha, hne, hdep⟩, hstat⟩
    have hto : t.op ≠ o := by
      rcases hstat with ⟨m', _, _, _, hst, _⟩ | ⟨m', c', hst, _⟩
      · exact fun h ↦ by rw [h, huncomm] at hst; exact absurd hst (by simp)
      · exact hne_real t.op t.arrival c' m' hst
    refine ⟨⟨p, mP, stP, compP, hp, (hother p (hne_real p stP compP mP hsp)).trans hsp,
      ha, hne, hdep⟩, ?_⟩
    rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨m', c', hst, hcm⟩
    · exact Or.inl ⟨m', rel', cHat', c', (hother t.op hto).trans hst, hcm⟩
    · exact Or.inr ⟨m', c', (hother t.op hto).trans hst, hcm⟩
  · intro o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
    have ho' : o' ≠ o := fun h ↦ by rw [h] at hst; simp [o] at hst
    rw [hother o' ho'] at hst
    simpa using hinv.vehLog_mem_of_inTransitServed o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
  · intro o' p m' mP st' comp' stP compP hp ho' hp' hdiff
    have ho'o : o' ≠ o := fun h ↦ by
      rw [h] at ho'
      simp [o] at ho'
    have hpo : p ≠ o := fun h ↦ by
      rw [h] at hp'
      simp [o] at hp'
    rw [hother o' ho'o] at ho'; rw [hother p hpo] at hp'
    simpa using hinv.vehLog_mem_of_realized_diff o' p m' mP st' comp' stP compP hp ho' hp' hdiff

private lemma stateInvariant_serveTransport (inst : JobShopInstance) {s : ScheduleState inst}
    (hinv : StateInvariant inst s) (o : OpId inst) (m : Fin inst.numMachines)
    (a : Fin inst.numCells) (rel cHat : ℝ) (v : Fin inst.numVehicles)
    (hit : s.opStatus o = .inTransitUnserved m a rel cHat) :
    StateInvariant inst (serveTransportState inst s o m a rel cHat v) := by
  let z := s.vehCell v
  let dep := max (s.vehFree v) rel
  let emptyEnd := dep + inst.tauEmpty z a
  let arr := emptyEnd + inst.tau a (inst.cell m)
  let comp := arr + inst.proc o.job o.idx m
  let task : ServedTask inst := ⟨o, a, inst.cell m, z, dep, emptyEnd, arr⟩
  let s' := serveTransportState inst s o m a rel cHat v
  have hstep := Step.serveTransport s o m a rel cHat v hit
  have hv_mono := vehFree_mono_of_step inst hstep
  have ho_inv := hinv.op_inv o
  rw [hit] at ho_inv
  rcases ho_inv with ⟨hm, ⟨p₀, mP₀, stP₀, compP₀, hp₀, hsp₀, ha₀, hne₀, hrel₀⟩, hcHat, hbusy, hjr,
    hdisj, huniq⟩
  have hte := inst.tauEmpty_nonneg z a
  have ht := inst.tau_nonneg a (inst.cell m)
  have hp := inst.proc_pos o.job o.idx m hm
  have hother : ∀ q, q ≠ o → s'.opStatus q = s.opStatus q := fun q hq ↦ by simp [s', hq]
  have ho_not_in_logs : ∀ v', o ∉ (s.vehLog v').map (·.op) := by
    intro v' hmem
    rw [List.mem_map] at hmem
    obtain ⟨t, ht_mem, ht_op⟩ := hmem
    rcases (hinv.vehLog_task_inv v' t ht_mem).2 with ⟨m', _, _, _, hst, _⟩ | ⟨m', _, hst, _⟩
    · rw [ht_op, hit] at hst; exact absurd hst (by simp)
    · rw [ht_op, hit] at hst; exact absurd hst (by simp)
  refine ⟨fun m' ↦ by simpa using hinv.mchBusy_nonneg m', ?_,
    fun i' ↦ by simpa using hinv.jobReady_nonneg i', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro v'
    by_cases h : v' = v
    · subst h; simp only [serveTransportState_vehFree, ↓reduceIte]
      linarith [hinv.vehFree_nonneg v', le_max_left (s.vehFree v') rel]
    · simp [h, hinv.vehFree_nonneg v']
  · intro i' j₁ j₂ h₁ h₂ hj12 hne
    have hne_s : s.opStatus ⟨i', ⟨j₂, h₂⟩⟩ ≠ .uncommitted := by
      by_cases heq : (⟨i', ⟨j₂, h₂⟩⟩ : OpId inst) = o
      · rw [heq, hit]; simp
      · rw [hother _ heq] at hne; exact hne
    obtain ⟨m₁, st₁, comp₁, hstat⟩ := hinv.in_order i' j₁ j₂ h₁ h₂ hj12 hne_s
    have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
      rw [h, hit] at hstat; exact absurd hstat (by simp)
    exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
  · intro o'
    by_cases heq : o' = o
    · subst heq
      have hpo : p₀ ≠ o' := fun h ↦ by rw [h, hit] at hsp₀; exact absurd hsp₀ (by simp)
      rw [show s'.opStatus o' = .inTransitServed m a rel cHat v z dep emptyEnd arr comp by
        simp [s', z, dep, emptyEnd, arr, comp]]
      refine ⟨hm, ⟨p₀, mP₀, stP₀, compP₀, hp₀, (hother p₀ hpo).trans hsp₀, ha₀, hne₀, hrel₀⟩,
        hcHat, le_max_right _ _, rfl, rfl, rfl,
        by simpa [s'] using hbusy, by simpa [s'] using hjr, by simp [z, dep, emptyEnd, arr],
        ?_, ?_⟩
      · intro o₂ st₂ comp₂ ho₂
        have ho2o : o₂ ≠ o' := fun h ↦ by rw [h] at ho₂; simp at ho₂
        rw [hother o₂ ho2o] at ho₂
        exact hdisj o₂ st₂ comp₂ ho₂
      · intro o'' ho''
        have hu := huniq o'' ho''
        rw [isInTransitOn_def] at hu
        rw [isInTransitOn_def, hother o'' ho'']
        exact hu
    · cases hs : s.opStatus o' with
      | uncommitted => rw [hother o' heq, hs]; trivial
      | inTransitUnserved m' a' rel' cHat' =>
        rw [(hother o' heq).trans hs]
        exact op_inv_inTransitUnserved_preserved (s' := s') hinv o o' hother hs
          (fun p _ _ _ hsp h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp))
          (by simp [s']) (by simp [s']) (fun _ _ ho₀ ↦ by simp [s'] at ho₀)
          (by
            have htr := (hinv.op_inv o'); rw [hs] at htr
            have htr' := htr.2.2.2.2.2.2 o (fun h ↦ heq h.symm)
            rw [isInTransitOn_inTransitUnserved _ _ _ _ _ _ _ _ hit] at htr'
            simp only [decide_eq_false_iff_not] at htr'
            rw [isInTransitOn_def]
            simpa [s'] using htr')
      | inTransitServed m' a' rel' cHat' v' z' e' d' ar' c' =>
        rw [(hother o' heq).trans hs]
        exact op_inv_inTransitServed_preserved (s' := s') hinv hv_mono o o' hother hs
          (fun p _ _ _ hsp h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp))
          (by simp [s']) (by simp [s']) (fun _ _ ho₀ ↦ by simp [s'] at ho₀)
          (by
            have htr := (hinv.op_inv o'); rw [hs] at htr
            have htr' := htr.2.2.2.2.2.2.2.2.2.2.2 o (fun h ↦ heq h.symm)
            rw [isInTransitOn_inTransitUnserved _ _ _ _ _ _ _ _ hit] at htr'
            simp only [decide_eq_false_iff_not] at htr'
            rw [isInTransitOn_def]
            simpa [s'] using htr')
      | realized m' st' comp' =>
        rw [(hother o' heq).trans hs]
        exact op_inv_realized_preserved (s' := s') hinv
          (fun _ ↦ by simp [s']) (fun _ ↦ by simp [s'])
          o o' hother
          (fun p hpp ↦ by
            have ho := hinv.op_inv o'; rw [hs, hpp] at ho
            rcases ho.2.2.2.2.2 with ⟨mP, stP, compP, hsp, _⟩
            exact fun h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp)) hs
  · intro o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
    have h1o : o₁ ≠ o := fun h ↦ by rw [h] at h1; simp at h1
    have h2o : o₂ ≠ o := fun h ↦ by rw [h] at h2; simp at h2
    rw [hother o₁ h1o] at h1; rw [hother o₂ h2o] at h2
    exact hinv.realized_disjoint o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
  · intro m'
    simp only [serveTransportState_mchBusy]
    rcases hinv.mchBusy_upper m' with h0' | ⟨o', st', comp', ho', hb'⟩ |
      ⟨o', a', rel', cHat', ho', hb'⟩ |
      ⟨o', a', rel', cHat', v', z', e', d', ar', c', ho', hb'⟩
    · exact Or.inl h0'
    · have ho'o : o' ≠ o := fun h ↦ by rw [h, hit] at ho'; exact absurd ho' (by simp)
      exact Or.inr (Or.inl ⟨o', st', comp', (hother o' ho'o).trans ho', hb'⟩)
    · by_cases ho'o : o' = o
      · subst ho'o; rw [hit] at ho'
        rcases ho' with ⟨rfl, rfl, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨o', a, rel, cHat, v, z, dep, emptyEnd, arr, comp,
          by simp [z, dep, emptyEnd, arr, comp], hb'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨o', a', rel', cHat', (hother o' ho'o).trans ho', hb'⟩))
    · have ho'o : o' ≠ o := fun h ↦ by rw [h, hit] at ho'; exact absurd ho' (by simp)
      exact Or.inr (Or.inr (Or.inr ⟨o', a', rel', cHat', v', z', e', d', ar', c',
        (hother o' ho'o).trans ho', hb'⟩))
  · intro v'
    by_cases h : v' = v
    · subst h; right; left
      exact ⟨o, m, a, rel, cHat, z, dep, emptyEnd, arr, comp,
        by simp [z, dep, emptyEnd, arr, comp], by simp [z, dep, emptyEnd, arr]⟩
    · simp only [serveTransportState_vehFree, h, ↓reduceIte]
      rcases hinv.vehFree_upper v' with h0' |
        ⟨o', m', a', rel', cHat', z', e', d', ar', c', ho', hv'⟩ |
        ⟨o', m', st', comp', ho', hv'⟩
      · exact Or.inl h0'
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', hit] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inl ⟨o', m', a', rel', cHat', z', e', d', ar', c',
          (hother o' ho'o).trans ho', hv'⟩)
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', hit] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr ⟨o', m', st', comp', (hother o' ho'o).trans ho', hv'⟩)
  · intro v'
    by_cases h : v' = v
    · subst h
      simp only [serveTransportState_vehCell, serveTransportState_vehFree,
        serveTransportState_vehLog, ↓reduceIte]
      exact isVehLogChain_append_singleton (hinv.vehLog_chain v') task rfl
        ((hinv.vehFree_nonneg v').trans (le_max_left _ _)) (le_max_left _ _) rfl rfl
    · simpa [h] using hinv.vehLog_chain v'
  · intro v'
    by_cases h : v' = v
    · subst h
      simp only [serveTransportState_vehLog, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, List.nodup_append, List.nodup_singleton]
      refine ⟨hinv.vehLog_nodup v', trivial, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact fun heq ↦ (ho_not_in_logs v') (heq ▸ hx)
    · simpa [h] using hinv.vehLog_nodup v'
  · intro v₁ v₂ hne
    have h12 : ∀ a', a' ∈ (s.vehLog v₁).map (·.op) → a' ∉ (s'.vehLog v₂).map (·.op) := by
      intro x hx
      by_cases hv₂ : v₂ = v
      · subst hv₂; simp only [s', serveTransportState_vehLog, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
        exact ⟨List.disjoint_left.mp (hinv.vehLog_disjoint v₁ v₂ hne) hx,
          fun h ↦ (ho_not_in_logs v₁) (h ▸ hx)⟩
      · rw [show s'.vehLog v₂ = s.vehLog v₂ from by simp [s', hv₂]]
        exact List.disjoint_left.mp (hinv.vehLog_disjoint v₁ v₂ hne) hx
    intro x hx
    by_cases hv₁ : v₁ = v
    · subst hv₁; simp only [serveTransportState_vehLog, ↓reduceIte, List.map_append,
        List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h12 x hx
      · have hv₂ : v₂ ≠ v₁ := hne.symm
        simp only [serveTransportState_vehLog, hv₂, ↓reduceIte]
        exact ho_not_in_logs v₂
    · simp only [serveTransportState_vehLog, hv₁, ↓reduceIte] at hx
      exact h12 x hx
  · intro v' t ht
    by_cases hv' : v' = v
    · subst hv'; simp only [serveTransportState_vehLog, ↓reduceIte, List.mem_append,
        List.mem_singleton] at ht
      rcases ht with ht | rfl
      · rcases hinv.vehLog_task_inv v' t ht with
          ⟨⟨p, mP, stP, compP, hp, hsp, ha, hne, hdep⟩, hstat⟩
        have hpo : p ≠ o := fun h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp)
        have hto : t.op ≠ o := by
          rcases hstat with ⟨m', _, _, _, hst, _⟩ | ⟨_, _, hst, _⟩
          · exact fun h ↦ by rw [h, hit] at hst; exact absurd hst (by simp)
          · exact fun h ↦ by rw [h, hit] at hst; exact absurd hst (by simp)
        refine ⟨⟨p, mP, stP, compP, hp, (hother p hpo).trans hsp, ha, hne, hdep⟩, ?_⟩
        rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨m', c', hst, hcm⟩
        · exact Or.inl ⟨m', rel', cHat', c', (hother t.op hto).trans hst, hcm⟩
        · exact Or.inr ⟨m', c', (hother t.op hto).trans hst, hcm⟩
      · have hp₀o : p₀ ≠ o := fun h ↦ by rw [h, hit] at hsp₀; exact absurd hsp₀ (by simp)
        have hdep_le : compP₀ + inst.lag p₀.job p₀.idx ≤
            max (s.vehFree v') rel + inst.tauEmpty (s.vehCell v') a :=
          hrel₀.trans ((le_max_right (s.vehFree v') rel).trans (by linarith))
        refine ⟨⟨p₀, mP₀, stP₀, compP₀, hp₀, (hother p₀ hp₀o).trans hsp₀, ha₀,
          ha₀ ▸ hne₀, hdep_le⟩, ?_⟩
        exact Or.inl ⟨m, rel, cHat, comp, by simp [z, dep, emptyEnd, arr, comp], rfl⟩
    · simp only [serveTransportState_vehLog, hv', ↓reduceIte] at ht
      rcases hinv.vehLog_task_inv v' t ht with
        ⟨⟨p, mP, stP, compP, hp, hsp, ha, hne, hdep⟩, hstat⟩
      have hpo : p ≠ o := fun h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp)
      have hto : t.op ≠ o := by
        rcases hstat with ⟨m', _, _, _, hst, _⟩ | ⟨_, _, hst, _⟩
        · exact fun h ↦ by rw [h, hit] at hst; exact absurd hst (by simp)
        · exact fun h ↦ by rw [h, hit] at hst; exact absurd hst (by simp)
      refine ⟨⟨p, mP, stP, compP, hp, (hother p hpo).trans hsp, ha, hne, hdep⟩, ?_⟩
      rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨m', c', hst, hcm⟩
      · exact Or.inl ⟨m', rel', cHat', c', (hother t.op hto).trans hst, hcm⟩
      · exact Or.inr ⟨m', c', (hother t.op hto).trans hst, hcm⟩
  · intro o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
    by_cases ho' : o' = o
    · subst ho'
      simp only [serveTransportState_opStatus, ↓reduceIte,
        OpStatus.inTransitServed.injEq] at hst
      rcases hst with ⟨hm_eq, ha_eq, _, _, hv_eq, hz_eq, he_eq, hd_eq, har_eq, _⟩
      subst hm_eq ha_eq hv_eq hz_eq he_eq hd_eq har_eq
      simp
    · rw [hother o' ho'] at hst
      have hmem := hinv.vehLog_mem_of_inTransitServed o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
      by_cases hv' : v' = v
      · subst hv'; simp [List.mem_append, hmem]
      · simp [hv', hmem]
  · intro o' p m' mP st' comp' stP compP hp ho' hp' hdiff
    have ho'o : o' ≠ o := fun h ↦ by rw [h] at ho'; simp at ho'
    have hpo : p ≠ o := fun h ↦ by rw [h] at hp'; simp at hp'
    rw [hother o' ho'o] at ho'; rw [hother p hpo] at hp'
    obtain ⟨v', t, ht, htop⟩ :=
      hinv.vehLog_mem_of_realized_diff o' p m' mP st' comp' stP compP hp ho' hp' hdiff
    by_cases hv' : v' = v
    · subst hv'; exact ⟨v', t, by simp [List.mem_append, ht], htop⟩
    · exact ⟨v', t, by simp [hv', ht], htop⟩

private lemma stateInvariant_realizeArrival (inst : JobShopInstance) {s : ScheduleState inst}
    (hinv : StateInvariant inst s) (o : OpId inst) (m : Fin inst.numMachines)
    (a : Fin inst.numCells) (rel cHat : ℝ) (v : Fin inst.numVehicles)
    (z : Fin inst.numCells) (emptySt dep arr comp : ℝ)
    (hit : s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp) :
    StateInvariant inst (realizeArrivalState inst s o m arr comp) := by
  let s' := realizeArrivalState inst s o m arr comp
  have hstep := Step.realizeArrival s o m a rel cHat v z emptySt dep arr comp hit
  have hm_mono := mchBusy_mono_of_step inst hinv hstep
  have hj_mono := jobReady_mono_of_step inst hinv hstep
  have ho_inv := hinv.op_inv o
  rw [hit] at ho_inv
  rcases ho_inv with ⟨hm, ⟨p₀, mP₀, stP₀, compP₀, hp₀, hsp₀, ha₀, hne₀, hrel₀⟩,
    hcHat, hrel, hdep, harr, hcomp, hbusy, hjr, hvf, hdisj, huniq⟩
  have hte := inst.tauEmpty_nonneg z a
  have ht := inst.tau_nonneg a (inst.cell m)
  have hp := inst.proc_pos o.job o.idx m hm
  have hl := inst.lag_nonneg o.job o.idx
  have harr_nn : 0 ≤ arr := (hinv.jobReady_nonneg o.job).trans (by linarith)
  have hother : ∀ q, q ≠ o → s'.opStatus q = s.opStatus q := fun q hq ↦ by simp [s', hq]
  have hjob_ne_it : ∀ q, q ≠ o →
      ((∃ m' a' rel' cHat', s.opStatus q = .inTransitUnserved m' a' rel' cHat') ∨
       (∃ m' a' rel' cHat' v' z' e' d' ar' c',
         s.opStatus q = .inTransitServed m' a' rel' cHat' v' z' e' d' ar' c')) →
      q.job ≠ o.job := by
    intro q hqo hq hqj
    rcases q with ⟨qi, ⟨qj, hqj_lt⟩⟩
    rcases o with ⟨oi, ⟨oj, hoj_lt⟩⟩
    dsimp at hqj; subst hqj
    rcases Nat.lt_trichotomy qj oj with hlt | heqj | hgt
    · have hne_u : s.opStatus ⟨qi, ⟨oj, hoj_lt⟩⟩ ≠ .uncommitted := by rw [hit]; simp
      obtain ⟨_, _, _, hreal⟩ := hinv.in_order qi qj oj hqj_lt hoj_lt hlt hne_u
      rw [hreal] at hq
      rcases hq with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;> simp at h
    · exact hqo (by subst heqj; rfl)
    · have hne_u : s.opStatus ⟨qi, ⟨qj, hqj_lt⟩⟩ ≠ .uncommitted := by
        rcases hq with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩ <;>
          rw [h] <;> simp
      obtain ⟨_, _, _, hreal⟩ := hinv.in_order qi oj qj hoj_lt hqj_lt hgt hne_u
      rw [hit] at hreal
      simp at hreal
  refine ⟨?_, fun v' ↦ by simpa using hinv.vehFree_nonneg v', ?_, ?_, ?_, ?_, ?_, ?_,
    fun v' ↦ by simpa using hinv.vehLog_chain v',
    fun v' ↦ by simpa using hinv.vehLog_nodup v',
    fun v₁ v₂ hne ↦ by simpa using hinv.vehLog_disjoint v₁ v₂ hne, ?_, ?_, ?_⟩
  · intro m'
    by_cases h : m' = m
    · subst h; simp only [realizeArrivalState_mchBusy, ↓reduceIte]; linarith
    · simp [h, hinv.mchBusy_nonneg m']
  · intro i'
    by_cases h : i' = o.job
    · subst h; simp only [realizeArrivalState_jobReady, ↓reduceIte]; linarith
    · simp [h, hinv.jobReady_nonneg i']
  · intro i' j₁ j₂ h₁ h₂ hj12 hne
    have hne_s : s.opStatus ⟨i', ⟨j₂, h₂⟩⟩ ≠ .uncommitted := by
      by_cases heq : (⟨i', ⟨j₂, h₂⟩⟩ : OpId inst) = o
      · rw [heq, hit]; simp
      · rw [hother _ heq] at hne; exact hne
    obtain ⟨m₁, st₁, comp₁, hstat⟩ := hinv.in_order i' j₁ j₂ h₁ h₂ hj12 hne_s
    have h1o : (⟨i', ⟨j₁, h₁⟩⟩ : OpId inst) ≠ o := fun h ↦ by
      rw [h, hit] at hstat; exact absurd hstat (by simp)
    exact ⟨m₁, st₁, comp₁, (hother _ h1o).trans hstat⟩
  · intro o'
    by_cases heq : o' = o
    · subst heq
      rw [show s'.opStatus o' = .realized m arr comp by simp [s']]
      have hpo : p₀ ≠ o' := fun h ↦ by rw [h, hit] at hsp₀; exact absurd hsp₀ (by simp)
      refine ⟨hm, harr_nn, hcomp, by simp, by simp, ?_⟩
      rw [hp₀]
      refine ⟨mP₀, stP₀, compP₀, (hother p₀ hpo).trans hsp₀,
        fun hsame ↦ absurd (ha₀.trans hsame) hne₀, fun _ ↦ by rw [← ha₀]; linarith⟩
    · cases hs : s.opStatus o' with
      | uncommitted => rw [hother o' heq, hs]; trivial
      | inTransitUnserved m' a' rel' cHat' =>
        have hmne : m' ≠ m := by
          intro h; subst h
          have h0 := huniq o' heq
          rw [isInTransitOn_inTransitUnserved _ _ _ _ _ _ _ _ hs] at h0
          simp at h0
        have hjne : o'.job ≠ o.job := hjob_ne_it o' heq (Or.inl ⟨m', a', rel', cHat', hs⟩)
        rw [hother o' heq, hs]
        exact op_inv_inTransitUnserved_preserved hinv o o' hother hs
          (fun p _ _ _ hsp h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp))
          (by rw [realizeArrivalState_mchBusy, ite_eq_right_iff]; exact fun h ↦ absurd h hmne)
          (by rw [realizeArrivalState_jobReady, ite_eq_right_iff]; exact fun h ↦ absurd h hjne)
          (fun _ _ ho₀ ↦ by
            simp only [s', realizeArrivalState_opStatus, ↓reduceIte,
              OpStatus.realized.injEq] at ho₀
            exact hmne ho₀.1.symm)
          (by simp [isInTransitOn_def, s'])
      | inTransitServed m' a' rel' cHat' v' z' e' d' ar' c' =>
        have hmne : m' ≠ m := by
          intro h; subst h
          have h0 := huniq o' heq
          rw [isInTransitOn_inTransitServed inst s m' m' o' a' rel' cHat' v' z' e' d' ar' c' hs]
            at h0
          simp at h0
        have hjne : o'.job ≠ o.job :=
          hjob_ne_it o' heq (Or.inr ⟨m', a', rel', cHat', v', z', e', d', ar', c', hs⟩)
        have h' : (realizeArrivalState inst s o m arr comp).opStatus o' =
            .inTransitServed m' a' rel' cHat' v' z' e' d' ar' c' := (hother o' heq).trans hs
        rw [h']
        exact op_inv_inTransitServed_preserved (s' := s') hinv (fun _ ↦ by simp [s']) o o' hother hs
          (fun p _ _ _ hsp h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp))
          (by rw [realizeArrivalState_mchBusy, ite_eq_right_iff]; exact fun h ↦ absurd h hmne)
          (by rw [realizeArrivalState_jobReady, ite_eq_right_iff]; exact fun h ↦ absurd h hjne)
          (fun _ _ ho₀ ↦ by
            simp only [s', realizeArrivalState_opStatus, ↓reduceIte,
              OpStatus.realized.injEq] at ho₀
            exact hmne ho₀.1.symm)
          (by simp [isInTransitOn_def, s'])
      | realized m' st' comp' =>
        rw [hother o' heq, hs]
        exact op_inv_realized_preserved hinv hm_mono hj_mono o o' hother
          (fun p hpp ↦ by
            have ho := hinv.op_inv o'; rw [hs, hpp] at ho
            rcases ho.2.2.2.2.2 with ⟨mP, stP, compP, hsp, _⟩
            exact fun h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp)) hs
  · intro o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
    by_cases h1o : o₁ = o
    · subst h1o
      simp only [realizeArrivalState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at h1
      rw [hother o₂ hne.symm] at h2
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hcomp2_le_rel := hdisj o₂ st₂ comp₂ h2
      exact Or.inr (by linarith)
    · by_cases h2o : o₂ = o
      · subst h2o
        rw [hother o₁ h1o] at h1
        simp only [realizeArrivalState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl⟩
        have hcomp1_le_rel := hdisj o₁ st₁ comp₁ h1
        exact Or.inl (by linarith)
      · rw [hother o₁ h1o] at h1; rw [hother o₂ h2o] at h2
        exact hinv.realized_disjoint o₁ o₂ m' st₁ comp₁ st₂ comp₂ hne h1 h2
  · intro m'
    by_cases h : m' = m
    · subst h; right; left
      exact ⟨o, arr, comp, by simp, by simp⟩
    · simp only [realizeArrivalState_mchBusy, h, ↓reduceIte]
      rcases hinv.mchBusy_upper m' with h0' | ⟨o', st', comp', ho', hb'⟩ |
        ⟨o', a', rel', cHat', ho', hb'⟩ |
        ⟨o', a', rel', cHat', v', z', e', d', ar', c', ho', hb'⟩
      · exact Or.inl h0'
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', hit] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inl ⟨o', st', comp', (hother o' ho'o).trans ho', hb'⟩)
      · have ho'o : o' ≠ o := fun h' ↦ by rw [h', hit] at ho'; exact absurd ho' (by simp)
        exact Or.inr (Or.inr (Or.inl ⟨o', a', rel', cHat', (hother o' ho'o).trans ho', hb'⟩))
      · have hne_it : o' ≠ o := fun h' ↦ by
          rw [h', hit, OpStatus.inTransitServed.injEq] at ho'
          exact h ho'.1.symm
        exact Or.inr (Or.inr (Or.inr ⟨o', a', rel', cHat', v', z', e', d', ar', c',
          (hother o' hne_it).trans ho', hb'⟩))
  · intro v'
    simp only [realizeArrivalState_vehFree]
    rcases hinv.vehFree_upper v' with h0' |
      ⟨o', m', a', rel', cHat', z', e', d', ar', c', ho', hv'⟩ |
      ⟨o', m', st', comp', ho', hv'⟩
    · exact Or.inl h0'
    · by_cases ho'o : o' = o
      · subst ho'o; rw [hit, OpStatus.inTransitServed.injEq] at ho'
        rcases ho' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact Or.inr (Or.inr ⟨o', m, arr, comp, by simp, by linarith⟩)
      · exact Or.inr (Or.inl ⟨o', m', a', rel', cHat', z', e', d', ar', c',
          (hother o' ho'o).trans ho', hv'⟩)
    · have ho'o : o' ≠ o := fun h' ↦ by rw [h', hit] at ho'; exact absurd ho' (by simp)
      exact Or.inr (Or.inr ⟨o', m', st', comp', (hother o' ho'o).trans ho', hv'⟩)
  · intro v' t ht
    rw [realizeArrivalState_vehLog] at ht
    rcases hinv.vehLog_task_inv v' t ht with
      ⟨⟨p, mP, stP, compP, hp, hsp, ha, hne, hdep⟩, hstat⟩
    have hpo : p ≠ o := fun h ↦ by rw [h, hit] at hsp; exact absurd hsp (by simp)
    refine ⟨⟨p, mP, stP, compP, hp, (hother p hpo).trans hsp, ha, hne, hdep⟩, ?_⟩
    by_cases hto : t.op = o
    · rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨_, _, hst, _⟩
      · rw [hto, hit, OpStatus.inTransitServed.injEq] at hst
        rcases hst with ⟨hm_eq, _, _, _, _, _, _, _, har_eq, _⟩
        exact Or.inr ⟨m', comp, by simp [hto, hm_eq, har_eq], hcm⟩
      · rw [hto, hit] at hst; exact absurd hst (by simp)
    · rcases hstat with ⟨m', rel', cHat', c', hst, hcm⟩ | ⟨m', c', hst, hcm⟩
      · exact Or.inl ⟨m', rel', cHat', c', (hother t.op hto).trans hst, hcm⟩
      · exact Or.inr ⟨m', c', (hother t.op hto).trans hst, hcm⟩
  · intro o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
    have ho' : o' ≠ o := fun h ↦ by rw [h] at hst; simp at hst
    rw [hother o' ho'] at hst
    simpa using hinv.vehLog_mem_of_inTransitServed o' m' a' rel' cHat' v' z' e' d' ar' comp' hst
  · intro o' p m' mP st' comp' stP compP hpred_op ho' hp' hdiff
    by_cases ho'o : o' = o
    · subst ho'o
      have hmem := hinv.vehLog_mem_of_inTransitServed o' m a rel cHat v z emptySt dep arr comp hit
      exact ⟨v, ⟨o', a, inst.cell m, z, emptySt, dep, arr⟩, by simpa using hmem, rfl⟩
    · rw [hother o' ho'o] at ho'
      have hpo : p ≠ o := by
        intro hpo
        subst hpo
        rw [predOp?_eq_some_iff] at hpred_op
        rcases hpred_op with ⟨hlt, ho'_eq⟩
        have hne_u : s.opStatus o' ≠ .uncommitted := by rw [ho']; simp
        obtain ⟨_, _, _, hreal⟩ := hinv.in_order p.job p.idx.val (p.idx.val + 1) p.idx.isLt hlt
          (Nat.lt_succ_self _) (ho'_eq ▸ hne_u)
        rw [hit] at hreal
        simp at hreal
      rw [hother p hpo] at hp'
      simpa using hinv.vehLog_mem_of_realized_diff o' p m' mP st' comp' stP compP
        hpred_op ho' hp' hdiff

/-! ### Step and reachability invariant theorems -/

lemma StateInvariant.step (inst : JobShopInstance) {s s' : ScheduleState inst}
    (hinv : StateInvariant inst s) (hstep : Step inst s s') :
    StateInvariant inst s' := by
  cases hstep with
  | commitZero i h0 m hm huncomm hunres =>
    exact stateInvariant_commitSameCell inst hinv i 0 h0 m hm huncomm hunres
      (Step.commitZero s i h0 m hm huncomm hunres) (fun _ _ hlt ↦ by omega) (by simp)
  | commitSuccSameCell i j hj m mPrev stPrev compPrev hm huncomm hunres hprev hsame =>
    let p₀ : OpId inst := ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩
    have hp_inv := hinv.op_inv p₀; rw [hprev] at hp_inv
    refine stateInvariant_commitSameCell inst hinv i (j + 1) hj m hm huncomm hunres
      (Step.commitSuccSameCell s i j hj m mPrev stPrev compPrev hm huncomm hunres hprev hsame)
      ?_ ?_
    · intro j₁ h₁ hj1
      by_cases hj1j : j₁ = j
      · subst hj1j; exact ⟨mPrev, stPrev, compPrev, hprev⟩
      · have hne_p : s.opStatus p₀ ≠ .uncommitted := by rw [hprev]; simp
        exact hinv.in_order i j₁ j h₁ (Nat.lt_of_succ_lt hj) (by omega) hne_p
    · rw [predOp?_succ]
      exact ⟨mPrev, stPrev, compPrev, hprev, hsame, hp_inv.2.2.2.2.1.trans (le_max_left _ _)⟩
  | commitSuccInTransit i j hj m mPrev stPrev compPrev hm huncomm hunres hprev hdiff =>
    exact stateInvariant_commitSuccInTransit inst hinv i j hj m mPrev stPrev compPrev
      hm huncomm hunres hprev hdiff
  | serveTransport o m a rel cHat v hit =>
    exact stateInvariant_serveTransport inst hinv o m a rel cHat v hit
  | realizeArrival o m a rel cHat v z emptySt dep arr comp hit =>
    exact stateInvariant_realizeArrival inst hinv o m a rel cHat v z emptySt dep arr comp hit

lemma stateInvariant_of_reachable (inst : JobShopInstance) {s : ScheduleState inst}
    (hreach : IsReachable inst s) :
    StateInvariant inst s := by
  refine IsReachable.ind (motive := fun s _ ↦ StateInvariant inst s)
    (stateInvariant_root inst) (fun _ hstep ih ↦ ih.step inst hstep) hreach

/-! ### Multi-step monotonicity and status persistence -/

lemma mchBusy_mono_of_reachable (inst : JobShopInstance) {s₁ s₂ : ScheduleState inst}
    (h1 : IsReachable inst s₁) (h12 : Reachable inst s₁ s₂) (m : Fin inst.numMachines) :
    s₁.mchBusy m ≤ s₂.mchBusy m := by
  refine Reachable.ind (motive := fun s₂ _ ↦ s₁.mchBusy m ≤ s₂.mchBusy m) le_rfl
    (fun hab hbc ih ↦ ih.trans (mchBusy_mono_of_step inst
      (stateInvariant_of_reachable inst (h1.trans hab)) hbc m)) h12

lemma vehFree_mono_of_reachable (inst : JobShopInstance) {s₁ s₂ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) (v : Fin inst.numVehicles) :
    s₁.vehFree v ≤ s₂.vehFree v := by
  refine Reachable.ind (motive := fun s₂ _ ↦ s₁.vehFree v ≤ s₂.vehFree v) le_rfl
    (fun _ hbc ih ↦ ih.trans (vehFree_mono_of_step inst hbc v)) h12

lemma jobReady_mono_of_reachable (inst : JobShopInstance) {s₁ s₂ : ScheduleState inst}
    (h1 : IsReachable inst s₁) (h12 : Reachable inst s₁ s₂) (i : Fin inst.numJobs) :
    s₁.jobReady i ≤ s₂.jobReady i := by
  refine Reachable.ind (motive := fun s₂ _ ↦ s₁.jobReady i ≤ s₂.jobReady i) le_rfl
    (fun hab hbc ih ↦ ih.trans (jobReady_mono_of_step inst
      (stateInvariant_of_reachable inst (h1.trans hab)) hbc i)) h12

lemma vehLog_prefix_of_reachable (inst : JobShopInstance) {s₁ s₂ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) (v : Fin inst.numVehicles) :
    s₁.vehLog v <+: s₂.vehLog v := by
  refine Reachable.ind (motive := fun s₂ _ ↦ s₁.vehLog v <+: s₂.vehLog v) List.prefix_rfl
    (fun _ hbc ih ↦ ih.trans (vehLog_prefix_of_step inst hbc v)) h12

lemma opStatus_realized_of_reachable {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (h : s₁.opStatus o = .realized m st comp) :
    s₂.opStatus o = .realized m st comp := by
  refine Reachable.ind (motive := fun s₂ _ ↦ s₂.opStatus o = .realized m st comp) h
    (fun _ hbc ih ↦ opStatus_realized_of_step hbc ih) h12

lemma opStatus_inTransitServed_of_reachable {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines}
    {a : Fin inst.numCells} {rel cHat : ℝ} {v : Fin inst.numVehicles} {z : Fin inst.numCells}
    {e d ar comp : ℝ}
    (h : s₁.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) :
    s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp ∨
      s₂.opStatus o = .realized m ar comp := by
  refine Reachable.ind
    (motive := fun s₂ _ ↦
      s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp ∨
        s₂.opStatus o = .realized m ar comp)
    (Or.inl h) (fun _ hbc ih ↦ ?_) h12
  rcases ih with ih | ih
  · exact opStatus_inTransitServed_of_step hbc ih
  · exact Or.inr (opStatus_realized_of_step hbc ih)

lemma opStatus_inTransitUnserved_of_reachable {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines}
    {a : Fin inst.numCells} {rel cHat : ℝ}
    (h : s₁.opStatus o = .inTransitUnserved m a rel cHat) :
    s₂.opStatus o = .inTransitUnserved m a rel cHat ∨
      (∃ v z e d ar comp, s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) ∨
      (∃ st comp, s₂.opStatus o = .realized m st comp) := by
  refine Reachable.ind
    (motive := fun s₂ _ ↦
      s₂.opStatus o = .inTransitUnserved m a rel cHat ∨
        (∃ v z e d ar comp, s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) ∨
        (∃ st comp, s₂.opStatus o = .realized m st comp))
    (Or.inl h) (fun _ hbc ih ↦ ?_) h12
  rcases ih with ih | ⟨v, z, e, d, ar, comp, ih⟩ | ⟨st, comp, ih⟩
  · exact opStatus_inTransitUnserved_of_step hbc ih
  · rcases opStatus_inTransitServed_of_step hbc ih with ih' | ih'
    · exact Or.inr (Or.inl ⟨v, z, e, d, ar, comp, ih'⟩)
    · exact Or.inr (Or.inr ⟨ar, comp, ih'⟩)
  · exact Or.inr (Or.inr ⟨st, comp, opStatus_realized_of_step hbc ih⟩)

end Papers.arxiv_2610_22433
