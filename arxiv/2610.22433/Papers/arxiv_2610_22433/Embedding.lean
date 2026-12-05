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

public import Papers.arxiv_2610_22433.StepInvariants

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith

/-!
# Schedule Extraction (`toSchedule`), Embedding `\mathcal{C}(s) \subseteq \mathcal{F}(s)`

Formalizes the extraction of a complete schedule `toSchedule inst sT` from a state `sT`, proves
that every constructive terminal completion `sT ∈ \mathcal{C}(s)` embeds into the relaxed
disjunctive schedule space `\mathcal{F}(s)` with identical makespan (`toSchedule_makespan_eq`,
`toSchedule_isDisjunctive`), and proves finite termination and nonemptiness of `\mathcal{C}(s)`
whenever `0 < inst.numVehicles` (or under zero-vehicle same-cell compatibility).

## Main declarations

- `Papers.arxiv_2610_22433.toSchedule`.
- `Papers.arxiv_2610_22433.toSchedule_makespan_eq`.
- `Papers.arxiv_2610_22433.toSchedule_isDisjunctive` (embedding
  `\mathcal{C}(s) \subseteq \mathcal{F}(s)`).
- `Papers.arxiv_2610_22433.exists_terminal_reachable_from`,
  `Papers.arxiv_2610_22433.constructiveClass_nonempty`.
- `Papers.arxiv_2610_22433.CanCompleteWithoutVehicles`,
  `Papers.arxiv_2610_22433.canCompleteWithoutVehicles_root`,
  `Papers.arxiv_2610_22433.constructiveClass_nonempty_of_noVehicles`.

## Source correspondence

- `theory.tex`,
  `supplementary.pdf` (Sections XI, XII).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Lookup of unique logged transport tasks -/

private lemma eq_of_mem_of_nodup_map {α β : Type*} {f : α → β} {L : List α}
    (hnodup : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L) (heq : f x = f y) :
    x = y := by
  induction L with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (heq ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnodup.1
    · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnodup.1
    · exact ih hnodup.2 hx' hy'

private noncomputable def findTaskForOp (inst : JobShopInstance) (sT : ScheduleState inst)
    (o : OpId inst) : Option (ServedTask inst) :=
  let all := (Finset.univ : Finset (Fin inst.numVehicles)).toList.flatMap sT.vehLog
  all.find? (fun t ↦ decide (t.op = o))

private lemma findTaskForOp_eq_some_of_mem {inst : JobShopInstance} {sT : ScheduleState inst}
    (hinv : StateInvariant inst sT) {v : Fin inst.numVehicles} {t : ServedTask inst}
    (ht : t ∈ sT.vehLog v) :
    findTaskForOp inst sT t.op = some t := by
  classical
  dsimp [findTaskForOp]
  have ht_all : t ∈ (Finset.univ : Finset (Fin inst.numVehicles)).toList.flatMap sT.vehLog :=
    List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ht⟩
  have hdec : decide (t.op = t.op) = true := decide_eq_true rfl
  have hex : ∃ x,
      ((Finset.univ : Finset (Fin inst.numVehicles)).toList.flatMap sT.vehLog).find?
        (fun t' ↦ decide (t'.op = t.op)) = some x := by
    by_contra hnone
    have hnone' :
        ((Finset.univ : Finset (Fin inst.numVehicles)).toList.flatMap sT.vehLog).find?
          (fun t' ↦ decide (t'.op = t.op)) = none := by
      cases h : ((Finset.univ : Finset (Fin inst.numVehicles)).toList.flatMap sT.vehLog).find?
          (fun t' ↦ decide (t'.op = t.op)) with
      | none => rfl
      | some x => exact absurd ⟨x, h⟩ hnone
    rw [List.find?_eq_none] at hnone'
    exact absurd hdec (hnone' t ht_all)
  obtain ⟨x, hx⟩ := hex
  have hx_mem := List.mem_of_find?_eq_some hx
  have hx_op : x.op = t.op :=
    of_decide_eq_true (List.find?_some (p := fun (t' : ServedTask inst) ↦ decide (t'.op = t.op)) hx)
  rw [List.mem_flatMap] at hx_mem
  obtain ⟨vx, _, htx⟩ := hx_mem
  by_cases hvv : vx = v
  · subst hvv
    have hxt := eq_of_mem_of_nodup_map (hinv.vehLog_nodup vx) htx ht hx_op
    exact hxt ▸ hx
  · exfalso
    exact List.disjoint_left.mp (hinv.vehLog_disjoint v vx (Ne.symm hvv))
      (List.mem_map.mpr ⟨t, ht, rfl⟩) (hx_op ▸ List.mem_map.mpr ⟨x, htx, rfl⟩)

/-! ### Complete schedule extraction (`toSchedule`) -/

/-- Complete schedule extracted from a partial or terminal `ScheduleState`. On terminal states,
`toSchedule inst sT` realizes the exact assignments, starts, vehicle sequences, and transport
timing constructed by the environment. -/
noncomputable def toSchedule (inst : JobShopInstance) (sT : ScheduleState inst) :
    Schedule inst where
  machine o := match sT.opStatus o with
    | .realized m _ _ => m
    | .inTransitUnserved m _ _ _ => m
    | .inTransitServed m _ _ _ _ _ _ _ _ _ => m
    | .uncommitted => Classical.choose (inst.elig_nonempty o.job o.idx)
  start o := match sT.opStatus o with
    | .realized _ st _ => st
    | _ => 0
  vehSeq v := (sT.vehLog v).map (·.op)
  emptyStart o := match findTaskForOp inst sT o with
    | some t => t.emptyStart
    | none => 0
  depart o := match findTaskForOp inst sT o with
    | some t => t.depart
    | none => 0

lemma toSchedule_machine_of_realized (inst : JobShopInstance) (sT : ScheduleState inst)
    {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (h : sT.opStatus o = .realized m st comp) :
    (toSchedule inst sT).machine o = m := by
  simp [toSchedule, h]

lemma toSchedule_start_of_realized (inst : JobShopInstance) (sT : ScheduleState inst)
    {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (h : sT.opStatus o = .realized m st comp) :
    (toSchedule inst sT).start o = st := by
  simp [toSchedule, h]

lemma toSchedule_vehSeq (inst : JobShopInstance) (sT : ScheduleState inst)
    (v : Fin inst.numVehicles) :
    (toSchedule inst sT).vehSeq v = (sT.vehLog v).map (·.op) := by rfl

private lemma toSchedule_emptyStart_of_mem {inst : JobShopInstance} {sT : ScheduleState inst}
    (hinv : StateInvariant inst sT) {v : Fin inst.numVehicles} {t : ServedTask inst}
    (ht : t ∈ sT.vehLog v) :
    (toSchedule inst sT).emptyStart t.op = t.emptyStart := by
  simp [toSchedule, findTaskForOp_eq_some_of_mem hinv ht]

private lemma toSchedule_depart_of_mem {inst : JobShopInstance} {sT : ScheduleState inst}
    (hinv : StateInvariant inst sT) {v : Fin inst.numVehicles} {t : ServedTask inst}
    (ht : t ∈ sT.vehLog v) :
    (toSchedule inst sT).depart t.op = t.depart := by
  simp [toSchedule, findTaskForOp_eq_some_of_mem hinv ht]

lemma toSchedule_completion_of_realized {inst : JobShopInstance} {sT : ScheduleState inst}
    (hinv : StateInvariant inst sT) {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (h : sT.opStatus o = .realized m st comp) :
    completion inst (toSchedule inst sT) o = stateCompletion inst sT o := by
  have ho := hinv.op_inv o
  rw [h] at ho
  rw [completion_def, toSchedule_machine_of_realized inst sT h,
    toSchedule_start_of_realized inst sT h, stateCompletion_realized inst sT o m st comp h]
  exact ho.2.2.1.symm

lemma toSchedule_makespan_eq {inst : JobShopInstance} {sT : ScheduleState inst}
    (hreach : IsReachable inst sT) (hterm : IsTerminal inst sT) :
    makespan inst (toSchedule inst sT) = stateMakespan inst sT := by
  rw [isTerminal_iff] at hterm
  have hinv := stateInvariant_of_reachable inst hreach
  rw [makespan_def, stateMakespan_def]
  refine Finset.sup'_congr (H := jobUniv_nonempty inst) rfl ?_
  intro i _
  obtain ⟨m, st, comp, hst⟩ := hterm (lastOpOfJob inst i)
  exact toSchedule_completion_of_realized hinv hst

/-! ### Embedding `\mathcal{C}(s) \subseteq \mathcal{F}(s)` -/

private lemma isVehLogChain_to_isVehSeqValid {inst : JobShopInstance}
    {sT : ScheduleState inst} (hinv : StateInvariant inst sT) (v : Fin inst.numVehicles)
    {c₀ c₁ : Fin inst.numCells} {f₀ f₁ : ℝ} {L : List (ServedTask inst)}
    (hL : isVehLogChain inst c₀ f₀ c₁ f₁ L)
    (hmem : ∀ t ∈ L, t ∈ sT.vehLog v) :
    isVehSeqValid inst (toSchedule inst sT) c₀ f₀ (L.map (·.op)) := by
  induction L generalizing c₀ f₀ with
  | nil => simp
  | cons t rest ih =>
    rw [isVehLogChain_cons] at hL
    rcases hL with ⟨_, he, hf, hd, ha, hrest⟩
    have ht_mem : t ∈ sT.vehLog v := hmem t (List.mem_cons.mpr (Or.inl rfl))
    have htask := hinv.vehLog_task_inv v t ht_mem
    rcases htask with ⟨⟨p, mP, stP, compP, hp, hsp, haP, _, _⟩, hstat⟩
    have hm_t : inst.cell ((toSchedule inst sT).machine t.op) = t.dropoffCell := by
      rcases hstat with ⟨m, _, _, _, hst, hcm⟩ | ⟨m, _, hst, hcm⟩
      · simpa [toSchedule, hst] using hcm
      · simpa [toSchedule, hst] using hcm
    have hpick : pickupCell inst (toSchedule inst sT) t.op = t.pickupCell := by
      simp only [pickupCell_def, hp, toSchedule_machine_of_realized inst sT hsp, haP]
    have harr : arrival inst (toSchedule inst sT) t.op = t.arrival := by
      rw [arrival_def, toSchedule_depart_of_mem hinv ht_mem, hpick, hm_t, ← ha]
    rw [List.map_cons, isVehSeqValid_cons, toSchedule_emptyStart_of_mem hinv ht_mem,
      toSchedule_depart_of_mem hinv ht_mem, hpick, hm_t, harr]
    refine ⟨he, hf, le_of_eq hd.symm, ?_⟩
    exact ih hrest (fun x hx ↦ hmem x (List.mem_cons.mpr (Or.inr hx)))

private lemma isVehLogChain_arrival_eq {inst : JobShopInstance} {c₀ c₁ : Fin inst.numCells}
    {f₀ f₁ : ℝ} {L : List (ServedTask inst)} (hL : isVehLogChain inst c₀ f₀ c₁ f₁ L)
    {t : ServedTask inst} (ht : t ∈ L) :
    t.arrival = t.depart + inst.tau t.pickupCell t.dropoffCell := by
  induction L generalizing c₀ f₀ with
  | nil => simp at ht
  | cons x xs ih =>
    rw [isVehLogChain_cons] at hL
    rcases List.mem_cons.mp ht with rfl | hxs
    · exact hL.2.2.2.2.1
    · exact ih hL.2.2.2.2.2 hxs

/-- Every terminal state `sT ∈ 𝒞(s)` embeds into the relaxed CP-SAT disjunctive space
`ℱ(s)` via `toSchedule inst sT`. -/
theorem toSchedule_isDisjunctive {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT) :
    toSchedule inst sT ∈ DisjunctiveClass inst s := by
  rw [isTerminal_iff] at hterm
  let π := toSchedule inst sT
  have hinvS := stateInvariant_of_reachable inst hreach
  have hinvT := stateInvariant_of_reachable inst (hreach.trans h12)
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o
    obtain ⟨m, st, comp, ho⟩ := hterm o
    rw [toSchedule_machine_of_realized inst sT ho]
    have ho_inv := hinvT.op_inv o; rw [ho] at ho_inv
    exact ho_inv.1
  · intro o
    obtain ⟨m, st, comp, ho⟩ := hterm o
    rw [toSchedule_start_of_realized inst sT ho]
    have ho_inv := hinvT.op_inv o; rw [ho] at ho_inv
    exact ho_inv.2.1
  · intro o₁ o₂ hne hm
    obtain ⟨m₁, st₁, comp₁, h1⟩ := hterm o₁
    obtain ⟨m₂, st₂, comp₂, h2⟩ := hterm o₂
    rw [toSchedule_machine_of_realized inst sT h1,
      toSchedule_machine_of_realized inst sT h2] at hm
    subst hm
    rw [toSchedule_completion_of_realized hinvT h1, toSchedule_completion_of_realized hinvT h2,
      stateCompletion_realized inst sT o₁ m₁ st₁ comp₁ h1,
      stateCompletion_realized inst sT o₂ m₁ st₂ comp₂ h2,
      toSchedule_start_of_realized inst sT h1, toSchedule_start_of_realized inst sT h2]
    exact hinvT.realized_disjoint o₁ o₂ m₁ st₁ comp₁ st₂ comp₂ hne h1 h2
  · intro o p hp
    obtain ⟨m, st, comp, ho⟩ := hterm o
    obtain ⟨mP, stP, compP, hp_s⟩ := hterm p
    have ho_inv := hinvT.op_inv o
    rw [ho, hp] at ho_inv
    rcases ho_inv.2.2.2.2.2 with ⟨mP', stP', compP', hp_s', hsame, _⟩
    rw [hp_s, OpStatus.realized.injEq] at hp_s'
    rcases hp_s' with ⟨rfl, rfl, rfl⟩
    have hm_o : π.machine o = m := toSchedule_machine_of_realized inst sT ho
    have hm_p : π.machine p = mP := toSchedule_machine_of_realized inst sT hp_s
    have hst_o : π.start o = st := toSchedule_start_of_realized inst sT ho
    have hcomp_p : completion inst π p = compP := by
      rw [toSchedule_completion_of_realized hinvT hp_s,
        stateCompletion_realized inst sT p mP stP compP hp_s]
    constructor
    · intro hcell
      rw [hm_o, hm_p] at hcell
      rw [hcomp_p, hst_o]
      exact hsame hcell
    · intro hdiff
      rw [hm_o, hm_p] at hdiff
      obtain ⟨v, t, ht_mem, htop⟩ :=
        hinvT.vehLog_mem_of_realized_diff o p m mP st comp stP compP hp ho hp_s hdiff
      subst htop
      have htask := hinvT.vehLog_task_inv v t ht_mem
      rcases htask with ⟨⟨p', mP', stP', compP', hp', hsp', haP', _, hdep⟩, hstat⟩
      rw [hp, Option.some.injEq] at hp'
      subst hp'
      rw [hp_s, OpStatus.realized.injEq] at hsp'
      rcases hsp' with ⟨rfl, rfl, rfl⟩
      have hst_eq : t.arrival = st := by
        rcases hstat with ⟨_, _, _, _, hst, _⟩ | ⟨_, _, hst, _⟩
        · rw [ho] at hst; exact absurd hst (by simp)
        · rw [ho, OpStatus.realized.injEq] at hst; exact hst.2.1.symm
      have hdrop : inst.cell m = t.dropoffCell := by
        rcases hstat with ⟨m', _, _, _, hst, hcm⟩ | ⟨m', _, hst, hcm⟩
        · rw [ho] at hst; exact absurd hst (by simp)
        · rw [ho, OpStatus.realized.injEq] at hst; exact hst.1.symm ▸ hcm
      have hchain_arr : t.arrival = t.depart + inst.tau t.pickupCell t.dropoffCell :=
        isVehLogChain_arrival_eq (hinvT.vehLog_chain v) ht_mem
      have hpick : pickupCell inst π t.op = t.pickupCell := by
        simp only [pickupCell_def, hp, hm_p, haP']
      have harr_eq : arrival inst π t.op = st := by
        rw [arrival_def, toSchedule_depart_of_mem hinvT ht_mem, hpick, hm_o, hdrop, ← hchain_arr,
          hst_eq]
      refine ⟨?_, ?_⟩
      · rw [hcomp_p, toSchedule_depart_of_mem hinvT ht_mem]
        exact hdep
      · rw [harr_eq, hst_o]
  · intro v
    exact hinvT.vehLog_nodup v
  · intro v₁ v₂ hne
    exact hinvT.vehLog_disjoint v₁ v₂ hne
  · intro o
    obtain ⟨m, st, comp, ho⟩ := hterm o
    constructor
    · rintro ⟨v, hv⟩
      rw [toSchedule_vehSeq, List.mem_map] at hv
      obtain ⟨t, ht_mem, htop⟩ := hv
      rcases (hinvT.vehLog_task_inv v t ht_mem).1 with ⟨p, mP, _, _, hp, hsp, haP, hne, _⟩
      rcases (hinvT.vehLog_task_inv v t ht_mem).2 with ⟨_, _, _, _, hst, _⟩ | ⟨m', _, hst, hcm⟩
      · rw [htop, ho] at hst; exact absurd hst (by simp)
      · rw [htop, ho, OpStatus.realized.injEq] at hst
        rw [htop] at hp
        have hm_eq : m' = m := hst.1.symm
        simp only [needsTransport_def, hp, toSchedule_machine_of_realized inst sT hsp,
          toSchedule_machine_of_realized inst sT ho]
        exact decide_eq_true (by rw [← haP, ← hm_eq, hcm]; exact hne)
    · intro hneed
      rw [needsTransport_def] at hneed
      cases hp : predOp? inst o with
      | none => rw [hp] at hneed; simp at hneed
      | some p =>
        rw [hp, decide_eq_true_iff] at hneed
        obtain ⟨mP, stP, compP, hp_s⟩ := hterm p
        rw [toSchedule_machine_of_realized inst sT hp_s,
          toSchedule_machine_of_realized inst sT ho] at hneed
        obtain ⟨v, t, ht_mem, htop⟩ :=
          hinvT.vehLog_mem_of_realized_diff o p m mP st comp stP compP hp ho hp_s hneed
        exact ⟨v, by rw [toSchedule_vehSeq, List.mem_map]; exact ⟨t, ht_mem, htop⟩⟩
  · intro v
    exact isVehLogChain_to_isVehSeqValid hinvT v (hinvT.vehLog_chain v) (fun _ ht ↦ ht)
  · intro o m st comp hs
    have ho := opStatus_realized_of_reachable h12 hs
    exact ⟨toSchedule_machine_of_realized inst sT ho, toSchedule_start_of_realized inst sT ho⟩
  · intro o m a rel cHat hs
    rcases opStatus_inTransitUnserved_of_reachable h12 hs with hs' | ⟨_, _, _, _, _, _, hs'⟩ |
        ⟨st, comp, hs'⟩ <;>
      simp [toSchedule, hs']
  · intro o m a rel cHat v z emptySt dep arr comp hs
    have ho : sT.opStatus o = .realized m arr comp := by
      rcases opStatus_inTransitServed_of_reachable h12 hs with hs' | hs'
      · obtain ⟨m', st', comp', hterm_o⟩ := hterm o
        rw [hterm_o] at hs'; exact absurd hs' (by simp)
      · exact hs'
    have hmem_s := hinvS.vehLog_mem_of_inTransitServed o m a rel cHat v z emptySt dep arr comp hs
    obtain ⟨L₂, hsplit⟩ := vehLog_prefix_of_reachable inst h12 v
    have hmem_T : (⟨o, a, inst.cell m, z, emptySt, dep, arr⟩ : ServedTask inst) ∈ sT.vehLog v := by
      rw [← hsplit, List.mem_append]
      exact Or.inl hmem_s
    refine ⟨toSchedule_machine_of_realized inst sT ho,
      toSchedule_emptyStart_of_mem hinvT hmem_T,
      toSchedule_depart_of_mem hinvT hmem_T, ?_⟩
    rw [toSchedule_vehSeq, List.mem_map]
    exact ⟨⟨o, a, inst.cell m, z, emptySt, dep, arr⟩, hmem_T, rfl⟩
  · intro v o hmem hnot_s
    rw [toSchedule_vehSeq, List.mem_map] at hmem
    obtain ⟨t, ht_T, rfl⟩ := hmem
    obtain ⟨L₂, hsplit⟩ := vehLog_prefix_of_reachable inst h12 v
    have ht_L₂ : t ∈ L₂ := by
      rw [← hsplit, List.mem_append] at ht_T
      rcases ht_T with ht_s | ht_L₂
      · exact absurd (List.mem_map.mpr ⟨t, ht_s, rfl⟩) hnot_s
      · exact ht_L₂
    have hchain₂ := isVehLogChain_split (hinvS.vehLog_chain v)
      (hsplit ▸ hinvT.vehLog_chain v)
    rw [toSchedule_emptyStart_of_mem hinvT (hsplit ▸ List.mem_append.mpr (Or.inr ht_L₂))]
    exact isVehLogChain_mem_ge_curFree hchain₂ ht_L₂

/-! ### Finite termination and nonemptiness of `𝒞(s)` -/

private def opMeasure (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) : ℕ :=
  match s.opStatus o with
  | .uncommitted => 3
  | .inTransitUnserved _ _ _ _ => 2
  | .inTransitServed _ _ _ _ _ _ _ _ _ _ => 1
  | .realized _ _ _ => 0

private def stateMeasure (inst : JobShopInstance) (s : ScheduleState inst) : ℕ :=
  ∑ o : OpId inst, opMeasure inst s o

private lemma stateMeasure_lt_of_single_update {inst : JobShopInstance}
    {s s' : ScheduleState inst} (o : OpId inst)
    (hother : ∀ q, q ≠ o → s'.opStatus q = s.opStatus q)
    (hlt : opMeasure inst s' o < opMeasure inst s o) :
    stateMeasure inst s' < stateMeasure inst s := by
  classical
  rw [stateMeasure, stateMeasure,
    ← Finset.add_sum_erase Finset.univ (opMeasure inst s') (Finset.mem_univ o),
    ← Finset.add_sum_erase Finset.univ (opMeasure inst s) (Finset.mem_univ o)]
  have heq : ∑ q ∈ Finset.univ.erase o, opMeasure inst s' q =
      ∑ q ∈ Finset.univ.erase o, opMeasure inst s q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp only [opMeasure, hother q (Finset.ne_of_mem_erase hq)]
  omega

private lemma exists_step_of_not_terminal (inst : JobShopInstance) (hv : 0 < inst.numVehicles)
    (s : ScheduleState inst) (hnot : ¬ IsTerminal inst s) :
    ∃ s', Step inst s s' ∧ stateMeasure inst s' < stateMeasure inst s := by
  classical
  by_cases hserved :
      ∃ o m a rel cHat v z e d ar comp,
        s.opStatus o = .inTransitServed m a rel cHat v z e d ar comp
  · obtain ⟨o, m, a, rel, cHat, v, z, e, d, ar, comp, hit⟩ := hserved
    refine ⟨realizeArrivalState inst s o m ar comp,
      Step.realizeArrival s o m a rel cHat v z e d ar comp hit, ?_⟩
    refine stateMeasure_lt_of_single_update o (fun q hq ↦ by simp [hq]) ?_
    simp [opMeasure, hit]
  · by_cases hunserved : ∃ o m a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat
    · obtain ⟨o, m, a, rel, cHat, hit⟩ := hunserved
      let v : Fin inst.numVehicles := ⟨0, hv⟩
      refine ⟨serveTransportState inst s o m a rel cHat v,
        Step.serveTransport s o m a rel cHat v hit, ?_⟩
      refine stateMeasure_lt_of_single_update o (fun q hq ↦ by simp [hq]) ?_
      simp [opMeasure, hit]
    · have hno_res : ∀ m, ¬ IsMchReserved inst s m := by
        intro m
        rw [not_isMchReserved_iff]
        intro o
        rw [isInTransitOn_def]
        cases hs : s.opStatus o with
        | uncommitted => rfl
        | realized => rfl
        | inTransitUnserved m' a rel cHat =>
          exact False.elim (hunserved ⟨o, m', a, rel, cHat, hs⟩)
        | inTransitServed m' a rel cHat v z e d ar comp =>
          exact False.elim (hserved ⟨o, m', a, rel, cHat, v, z, e, d, ar, comp, hs⟩)
      have ho₀ : ∃ o₀, s.opStatus o₀ = .uncommitted := by
        by_contra hnone
        apply hnot
        rw [isTerminal_iff]
        intro o
        cases hs : s.opStatus o with
        | uncommitted => exact False.elim (hnone ⟨o, hs⟩)
        | realized m st comp => exact ⟨m, st, comp, rfl⟩
        | inTransitUnserved m a rel cHat =>
          exact False.elim (hunserved ⟨o, m, a, rel, cHat, hs⟩)
        | inTransitServed m a rel cHat v z e d ar comp =>
          exact False.elim (hserved ⟨o, m, a, rel, cHat, v, z, e, d, ar, comp, hs⟩)
      obtain ⟨o₀, ho₀⟩ := ho₀
      let i := o₀.job
      let U : Finset (Fin (inst.numOps i)) :=
        Finset.univ.filter (fun j ↦ s.opStatus ⟨i, j⟩ = .uncommitted)
      have hU : U.Nonempty := ⟨o₀.idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho₀⟩⟩
      obtain ⟨j, hjU, hj_min⟩ := U.exists_min_image (fun j : Fin (inst.numOps i) ↦ j.val) hU
      have hj_uncomm : s.opStatus ⟨i, j⟩ = .uncommitted := (Finset.mem_filter.mp hjU).2
      rcases j with ⟨k, hk⟩
      cases k with
      | zero =>
        obtain ⟨m, hm⟩ := inst.elig_nonempty i ⟨0, hk⟩
        refine ⟨commitSameCellState inst s ⟨i, ⟨0, hk⟩⟩ m,
          Step.commitZero s i hk m hm hj_uncomm (hno_res m), ?_⟩
        refine stateMeasure_lt_of_single_update ⟨i, ⟨0, hk⟩⟩ (fun q hq ↦ by simp [hq]) ?_
        simp [opMeasure, hj_uncomm]
      | succ k' =>
        let p : OpId inst := ⟨i, ⟨k', Nat.lt_of_succ_lt hk⟩⟩
        have hp_not_uncomm : s.opStatus p ≠ .uncommitted := by
          intro hpu
          have hmem : (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin (inst.numOps i)) ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
          have hle := hj_min ⟨k', Nat.lt_of_succ_lt hk⟩ hmem
          simp only at hle
          omega
        cases hp : s.opStatus p with
        | uncommitted => exact False.elim (hp_not_uncomm hp)
        | inTransitUnserved m' a rel cHat =>
          exact False.elim (hunserved ⟨p, m', a, rel, cHat, hp⟩)
        | inTransitServed m' a rel cHat v z e d ar comp =>
          exact False.elim (hserved ⟨p, m', a, rel, cHat, v, z, e, d, ar, comp, hp⟩)
        | realized mPrev stPrev compPrev =>
          obtain ⟨m, hm⟩ := inst.elig_nonempty i ⟨k' + 1, hk⟩
          by_cases hsame : inst.cell mPrev = inst.cell m
          · refine ⟨commitSameCellState inst s ⟨i, ⟨k' + 1, hk⟩⟩ m,
              Step.commitSuccSameCell s i k' hk m mPrev stPrev compPrev hm hj_uncomm (hno_res m)
                hp hsame, ?_⟩
            refine stateMeasure_lt_of_single_update ⟨i, ⟨k' + 1, hk⟩⟩
              (fun q hq ↦ by simp [hq]) ?_
            simp [opMeasure, hj_uncomm]
          · refine ⟨commitInTransitState inst s ⟨i, ⟨k' + 1, hk⟩⟩ m (inst.cell mPrev),
              Step.commitSuccInTransit s i k' hk m mPrev stPrev compPrev hm hj_uncomm (hno_res m)
                hp hsame, ?_⟩
            refine stateMeasure_lt_of_single_update ⟨i, ⟨k' + 1, hk⟩⟩
              (fun q hq ↦ by simp [hq]) ?_
            simp [opMeasure, hj_uncomm]

private lemma exists_terminal_reachable_from_aux (inst : JobShopInstance)
    (hv : 0 < inst.numVehicles) :
    ∀ n (s : ScheduleState inst), stateMeasure inst s = n →
      ∃ sT, Reachable inst s sT ∧ IsTerminal inst sT := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn
    by_cases hterm : IsTerminal inst s
    · exact ⟨s, reachable_refl inst s, hterm⟩
    · obtain ⟨s', hstep, hlt⟩ := exists_step_of_not_terminal inst hv s hterm
      rw [hn] at hlt
      obtain ⟨sT, hreach, htermT⟩ := ih (stateMeasure inst s') hlt s' rfl
      exact ⟨sT, Reachable.head hstep hreach, htermT⟩

/-- Whenever `0 < inst.numVehicles`, every partial state `s` can be completed in finitely many
steps to a terminal state `sT ∈ 𝒞(s)`. -/
theorem exists_terminal_reachable_from (inst : JobShopInstance) (hv : 0 < inst.numVehicles)
    (s : ScheduleState inst) :
    ∃ sT, Reachable inst s sT ∧ IsTerminal inst sT :=
  exists_terminal_reachable_from_aux inst hv (stateMeasure inst s) s rfl

/-- Whenever `0 < inst.numVehicles`, the constructive completion class `𝒞(s)` is nonempty. -/
theorem constructiveClass_nonempty (inst : JobShopInstance) (hv : 0 < inst.numVehicles)
    (s : ScheduleState inst) :
    (ConstructiveClass inst s).Nonempty := by
  rw [constructiveClass_def]
  obtain ⟨sT, hreach, hterm⟩ := exists_terminal_reachable_from inst hv s
  exact ⟨sT, hreach, hterm⟩

/-- Same-cell compatibility invariant allowing zero-vehicle completion: no operation is unserved
in transit, and every uncommitted transition admits a same-cell successor for any realized or
eligible predecessor machine. -/
def CanCompleteWithoutVehicles (inst : JobShopInstance) (s : ScheduleState inst) : Prop :=
  (∀ o m a rel cHat, s.opStatus o ≠ .inTransitUnserved m a rel cHat) ∧
  (∀ o p, predOp? inst o = some p → s.opStatus o = .uncommitted →
    (∀ mP stP compP, s.opStatus p = .realized mP stP compP →
      ∃ m ∈ inst.elig o.job o.idx, inst.cell mP = inst.cell m) ∧
    (s.opStatus p = .uncommitted →
      ∀ m₁ ∈ inst.elig p.job p.idx, ∃ m₂ ∈ inst.elig o.job o.idx, inst.cell m₁ = inst.cell m₂))

lemma canCompleteWithoutVehicles_root (inst : JobShopInstance)
    (hsame : ∀ o p, predOp? inst o = some p →
      ∀ m₁ ∈ inst.elig p.job p.idx, ∃ m₂ ∈ inst.elig o.job o.idx, inst.cell m₁ = inst.cell m₂) :
    CanCompleteWithoutVehicles inst (rootState inst) := by
  refine ⟨fun o _ _ _ _ h ↦ by simp at h, fun o p hp _ ↦ ⟨fun _ _ _ h ↦ by simp at h, ?_⟩⟩
  intro _
  exact hsame o p hp

private lemma canCompleteWithoutVehicles_commitSameCell {inst : JobShopInstance}
    {s : ScheduleState inst} (hcompat : CanCompleteWithoutVehicles inst s)
    (o : OpId inst) {m : Fin inst.numMachines} (hm : m ∈ inst.elig o.job o.idx)
    (ho : s.opStatus o = .uncommitted) :
    CanCompleteWithoutVehicles inst (commitSameCellState inst s o m) := by
  let s' := commitSameCellState inst s o m
  have hother : ∀ q, q ≠ o → s'.opStatus q = s.opStatus q := fun q hq ↦ by simp [s', hq]
  refine ⟨?_, ?_⟩
  · intro q m' a rel cHat
    by_cases hqo : q = o
    · subst hqo; simp
    · rw [hother q hqo]; exact hcompat.1 q m' a rel cHat
  · intro o' p' hp' ho'
    have ho'o : o' ≠ o := fun h ↦ by rw [h] at ho'; simp at ho'
    rw [hother o' ho'o] at ho'
    have hcomp_o := hcompat.2 o' p' hp' ho'
    by_cases hpo : p' = o
    · subst hpo
      refine ⟨fun mP stP compP hs' ↦ ?_, fun hs' ↦ by simp at hs'⟩
      simp only [commitSameCellState_opStatus, ↓reduceIte, OpStatus.realized.injEq] at hs'
      rw [← hs'.1]
      exact hcomp_o.2 ho m hm
    · rw [hother p' hpo]
      exact hcomp_o

private lemma exists_step_of_noVehicles {inst : JobShopInstance} (hz : inst.numVehicles = 0)
    {s : ScheduleState inst} (hcompat : CanCompleteWithoutVehicles inst s)
    (hnot : ¬ IsTerminal inst s) :
    ∃ s', Step inst s s' ∧ CanCompleteWithoutVehicles inst s' ∧
      stateMeasure inst s' < stateMeasure inst s := by
  classical
  have hno_served : ∀ o m a rel cHat v z e d ar comp,
      s.opStatus o ≠ .inTransitServed m a rel cHat v z e d ar comp := by
    intro o m a rel cHat v
    exact Fin.elim0 (hz ▸ v)
  have hno_res : ∀ m, ¬ IsMchReserved inst s m := by
    intro m
    rw [not_isMchReserved_iff]
    intro o
    rw [isInTransitOn_def]
    cases hs : s.opStatus o with
    | uncommitted => rfl
    | realized => rfl
    | inTransitUnserved m' a rel cHat => exact False.elim (hcompat.1 o m' a rel cHat hs)
    | inTransitServed m' a rel cHat v z e d ar comp =>
      exact False.elim (hno_served o m' a rel cHat v z e d ar comp hs)
  have ho₀ : ∃ o₀, s.opStatus o₀ = .uncommitted := by
    by_contra hnone
    apply hnot
    rw [isTerminal_iff]
    intro o
    cases hs : s.opStatus o with
    | uncommitted => exact False.elim (hnone ⟨o, hs⟩)
    | realized m st comp => exact ⟨m, st, comp, rfl⟩
    | inTransitUnserved m a rel cHat => exact False.elim (hcompat.1 o m a rel cHat hs)
    | inTransitServed m a rel cHat v z e d ar comp =>
      exact False.elim (hno_served o m a rel cHat v z e d ar comp hs)
  obtain ⟨o₀, ho₀⟩ := ho₀
  let i := o₀.job
  let U : Finset (Fin (inst.numOps i)) :=
    Finset.univ.filter (fun j ↦ s.opStatus ⟨i, j⟩ = .uncommitted)
  have hU : U.Nonempty := ⟨o₀.idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho₀⟩⟩
  obtain ⟨j, hjU, hj_min⟩ := U.exists_min_image (fun j : Fin (inst.numOps i) ↦ j.val) hU
  have hj_uncomm : s.opStatus ⟨i, j⟩ = .uncommitted := (Finset.mem_filter.mp hjU).2
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    obtain ⟨m, hm⟩ := inst.elig_nonempty i ⟨0, hk⟩
    refine ⟨commitSameCellState inst s ⟨i, ⟨0, hk⟩⟩ m,
      Step.commitZero s i hk m hm hj_uncomm (hno_res m),
      canCompleteWithoutVehicles_commitSameCell hcompat ⟨i, ⟨0, hk⟩⟩ hm hj_uncomm, ?_⟩
    refine stateMeasure_lt_of_single_update ⟨i, ⟨0, hk⟩⟩ (fun q hq ↦ by simp [hq]) ?_
    simp [opMeasure, hj_uncomm]
  | succ k' =>
    let p : OpId inst := ⟨i, ⟨k', Nat.lt_of_succ_lt hk⟩⟩
    have hp_not_uncomm : s.opStatus p ≠ .uncommitted := by
      intro hpu
      have hmem : (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin (inst.numOps i)) ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
      have hle := hj_min ⟨k', Nat.lt_of_succ_lt hk⟩ hmem
      simp only at hle
      omega
    cases hp : s.opStatus p with
    | uncommitted => exact False.elim (hp_not_uncomm hp)
    | inTransitUnserved m' a rel cHat => exact False.elim (hcompat.1 p m' a rel cHat hp)
    | inTransitServed m' a rel cHat v z e d ar comp =>
      exact False.elim (hno_served p m' a rel cHat v z e d ar comp hp)
    | realized mPrev stPrev compPrev =>
      obtain ⟨m, hm, hsame⟩ :=
        (hcompat.2 ⟨i, ⟨k' + 1, hk⟩⟩ p (predOp?_succ inst i k' hk) hj_uncomm).1
          mPrev stPrev compPrev hp
      refine ⟨commitSameCellState inst s ⟨i, ⟨k' + 1, hk⟩⟩ m,
        Step.commitSuccSameCell s i k' hk m mPrev stPrev compPrev hm hj_uncomm (hno_res m)
          hp hsame,
        canCompleteWithoutVehicles_commitSameCell hcompat ⟨i, ⟨k' + 1, hk⟩⟩ hm hj_uncomm, ?_⟩
      refine stateMeasure_lt_of_single_update ⟨i, ⟨k' + 1, hk⟩⟩ (fun q hq ↦ by simp [hq]) ?_
      simp [opMeasure, hj_uncomm]

private lemma exists_terminal_reachable_from_noVehicles_aux {inst : JobShopInstance}
    (hz : inst.numVehicles = 0) :
    ∀ n (s : ScheduleState inst), CanCompleteWithoutVehicles inst s → stateMeasure inst s = n →
      ∃ sT, Reachable inst s sT ∧ IsTerminal inst sT := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcompat hn
    by_cases hterm : IsTerminal inst s
    · exact ⟨s, reachable_refl inst s, hterm⟩
    · obtain ⟨s', hstep, hcompat', hlt⟩ := exists_step_of_noVehicles hz hcompat hterm
      rw [hn] at hlt
      obtain ⟨sT, hreach, htermT⟩ := ih (stateMeasure inst s') hlt s' hcompat' rfl
      exact ⟨sT, Reachable.head hstep hreach, htermT⟩

/-- When `inst.numVehicles = 0`, any compatible state (e.g., same-cell routes) completes to a
terminal state in `𝒞(s)`. -/
theorem constructiveClass_nonempty_of_noVehicles {inst : JobShopInstance}
    (hz : inst.numVehicles = 0) {s : ScheduleState inst}
    (hcompat : CanCompleteWithoutVehicles inst s) :
    (ConstructiveClass inst s).Nonempty := by
  rw [constructiveClass_def]
  obtain ⟨sT, hreach, hterm⟩ :=
    exists_terminal_reachable_from_noVehicles_aux hz (stateMeasure inst s) s hcompat rfl
  exact ⟨sT, hreach, hterm⟩

end Papers.arxiv_2610_22433
