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

public import Papers.arxiv_2610_22433.Embedding
public import Papers.arxiv_2610_22433.Bounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissibility of Multi-Bottleneck Relaxations on `\mathcal{C}(s)` and `\mathcal{F}(s_0)`

Proves Lemma S1 (append-only machine and vehicle releases), Lemma S2 (optimistic in-transit
completion envelope `\hat{c}`), Propositions S1–S3 (component admissibility of `bChain`,
`bMch`, `bVeh`, and `bVehAgg` over `\mathcal{C}(s)`), Remark S1 (step monotonicity of
`bVehAggRaw`), and Corollary 2 / Supplement Section XIV root admissibility over `\mathcal{F}(s_0)`
including the refined fleet bound `rootRefinedVehBound`.

## Main declarations

- `Papers.arxiv_2610_22433.uncommitted_start_ge_mchBusy`,
  `Papers.arxiv_2610_22433.veh_future_depart_ge_vehFree` (Lemma S1).
- `Papers.arxiv_2610_22433.inTransitUnserved_completion_ge_cHat`,
  `Papers.arxiv_2610_22433.inTransitServed_completion_ge_cHat` (Lemma S2).
- `Papers.arxiv_2610_22433.chainFloor_le_completion`,
  `Papers.arxiv_2610_22433.chainFloor_eq_completion_of_realized`,
  `Papers.arxiv_2610_22433.bChain_le_makespan` (Proposition S1).
- `Papers.arxiv_2610_22433.bMch_le_makespan`,
  `Papers.arxiv_2610_22433.bMch_terminal_le_stateMakespan` (Proposition S2).
- `Papers.arxiv_2610_22433.bVehAgg_le_makespan`,
  `Papers.arxiv_2610_22433.bVeh_le_makespan` (Proposition S3).
- `Papers.arxiv_2610_22433.bVehAggRaw_mono_of_step`,
  `Papers.arxiv_2610_22433.bVehAggRaw_mono_of_reachable` (Remark S1).
- `Papers.arxiv_2610_22433.boltBoundWith_root_le_makespan`,
  `Papers.arxiv_2610_22433.rootRefinedVehBound_le_makespan` (Corollary 2 & Section XIV).

## Source correspondence

- `theory.tex`,
  `supplementary.pdf` (Sections XI, XII, XIV).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Helper lemmas on disjunctive schedules `ℱ(s)` -/

private lemma completion_le_completion_of_le {inst : JobShopInstance} {s : ScheduleState inst}
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    (i : Fin inst.numJobs) :
    ∀ (j₁ j₂ : ℕ) (h₁ : j₁ < inst.numOps i) (h₂ : j₂ < inst.numOps i),
      j₁ ≤ j₂ → completion inst π ⟨i, ⟨j₁, h₁⟩⟩ ≤ completion inst π ⟨i, ⟨j₂, h₂⟩⟩ := by
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
  rcases hπ with ⟨helig, _, _, hprec, _⟩
  intro j₁ j₂ h₁ h₂ hle
  induction j₂ with
  | zero =>
    have hj1 : j₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hj1
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hle with hle' | rfl
    · have hk : k < inst.numOps i := Nat.lt_of_succ_lt h₂
      have hp_step :
          completion inst π ⟨i, ⟨k, hk⟩⟩ ≤ completion inst π ⟨i, ⟨k + 1, h₂⟩⟩ := by
        let p : OpId inst := ⟨i, ⟨k, hk⟩⟩
        let o : OpId inst := ⟨i, ⟨k + 1, h₂⟩⟩
        have hlag := inst.lag_nonneg i ⟨k, hk⟩
        have hproc := inst.proc_pos i ⟨k + 1, h₂⟩ (π.machine o) (helig o)
        have hst_le : completion inst π p ≤ π.start o := by
          by_cases hcell : inst.cell (π.machine p) = inst.cell (π.machine o)
          · linarith [(hprec o p (predOp?_succ inst i k h₂)).1 hcell]
          · obtain ⟨hdep, harr⟩ := (hprec o p (predOp?_succ inst i k h₂)).2 hcell
            have hτ := inst.tau_nonneg (pickupCell inst π o) (inst.cell (π.machine o))
            rw [arrival_def] at harr
            linarith
        rw [completion_def inst π o]
        linarith
      exact (ih hk hle').trans hp_step
    · exact le_rfl

private lemma completion_le_makespan_of_disjunctive {inst : JobShopInstance}
    {s : ScheduleState inst} {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    (o : OpId inst) :
    completion inst π o ≤ makespan inst π := by
  have hle : o.idx.val ≤ inst.numOps o.job - 1 := Nat.le_pred_of_lt o.idx.isLt
  have h1 := completion_le_completion_of_le hπ o.job o.idx.val (inst.numOps o.job - 1)
    o.idx.isLt (Nat.sub_lt (inst.numOps_pos o.job) zero_lt_one) hle
  rw [← lastOpOfJob_def] at h1
  exact h1.trans (completion_last_le_makespan inst π o.job)

private lemma makespan_nonneg_of_disjunctive {inst : JobShopInstance}
    {s : ScheduleState inst} {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s) :
    0 ≤ makespan inst π := by
  obtain ⟨o, _⟩ := opIdUniv_nonempty inst
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨helig, hstart, _⟩
  have h0 : 0 ≤ completion inst π o := by
    rw [completion_def]
    linarith [hstart o, inst.proc_pos o.job o.idx (π.machine o) (helig o)]
  exact h0.trans (completion_le_makespan_of_disjunctive hπ o)

private lemma isVehSeqValid_pairwise_Ico_disjoint {inst : JobShopInstance}
    {π : Schedule inst} {c₀ : Fin inst.numCells} {f₀ : ℝ} {L : List (OpId inst)}
    (hL : isVehSeqValid inst π c₀ f₀ L) :
    ∀ {o₁ o₂ : OpId inst}, o₁ ∈ L → o₂ ∈ L → o₁ ≠ o₂ →
      Disjoint (Set.Ico (π.depart o₁) (arrival inst π o₁))
        (Set.Ico (π.depart o₂) (arrival inst π o₂)) := by
  have hmem_ge : ∀ {c : Fin inst.numCells} {f : ℝ} {M : List (OpId inst)},
      isVehSeqValid inst π c f M → ∀ {x : OpId inst}, x ∈ M → f ≤ π.depart x := by
    intro c f M hM
    induction M generalizing c f with
    | nil => intro x hx; simp at hx
    | cons a xs ih =>
      rw [isVehSeqValid_cons] at hM
      rcases hM with ⟨_, hf, hd, hrest⟩
      have hte := inst.tauEmpty_nonneg c (pickupCell inst π a)
      have ht := inst.tau_nonneg (pickupCell inst π a) (inst.cell (π.machine a))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · linarith
      · have harr_le : f ≤ arrival inst π a := by
          rw [arrival_def]; linarith
        exact harr_le.trans (ih hrest hxs)
  induction L generalizing c₀ f₀ with
  | nil => intro o₁ o₂ h1; simp at h1
  | cons a xs ih =>
    rw [isVehSeqValid_cons] at hL
    rcases hL with ⟨_, _, _, hrest⟩
    intro o₁ o₂ h1 h2 hne
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact disjoint_Ico_of_le (Or.inl (hmem_ge hrest h2'))
    · exact disjoint_Ico_of_le (Or.inr (hmem_ge hrest h1'))
    · exact ih hrest h1' h2' hne

private lemma isVehSeqValid_le_end_of_mem {inst : JobShopInstance}
    {π : Schedule inst} {c₀ : Fin inst.numCells} {f₀ : ℝ} {L : List (OpId inst)}
    (hL : isVehSeqValid inst π c₀ f₀ L) {o₁ o₂ : OpId inst}
    (h1 : o₁ ∈ L) (h2 : o₂ ∈ L) :
    π.depart o₁ ≤ arrival inst π o₂ ∨ π.depart o₂ ≤ arrival inst π o₁ := by
  have hmem_ge : ∀ {c : Fin inst.numCells} {f : ℝ} {M : List (OpId inst)},
      isVehSeqValid inst π c f M → ∀ {x : OpId inst}, x ∈ M → f ≤ π.depart x := by
    intro c f M hM
    induction M generalizing c f with
    | nil => intro x hx; simp at hx
    | cons a xs ih =>
      rw [isVehSeqValid_cons] at hM
      rcases hM with ⟨_, hf, _, hrest⟩
      have hte := inst.tauEmpty_nonneg c (pickupCell inst π a)
      have ht := inst.tau_nonneg (pickupCell inst π a) (inst.cell (π.machine a))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · linarith
      · have harr_le : f ≤ arrival inst π a := by rw [arrival_def]; linarith
        exact harr_le.trans (ih hrest hxs)
  induction L generalizing c₀ f₀ with
  | nil => simp at h1
  | cons a xs ih =>
    rw [isVehSeqValid_cons] at hL
    rcases hL with ⟨_, _, _, hrest⟩
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with rfl | h2'
    · have ht := inst.tau_nonneg (pickupCell inst π o₂) (inst.cell (π.machine o₂))
      left; rw [arrival_def]; linarith
    · have h12 := hmem_ge hrest h2'
      have ht1 := inst.tau_nonneg (pickupCell inst π o₁) (inst.cell (π.machine o₁))
      have ht2 := inst.tau_nonneg (pickupCell inst π o₂) (inst.cell (π.machine o₂))
      left; rw [arrival_def] at *; linarith
    · have h21 := hmem_ge hrest h1'
      have ht1 := inst.tau_nonneg (pickupCell inst π o₁) (inst.cell (π.machine o₁))
      have ht2 := inst.tau_nonneg (pickupCell inst π o₂) (inst.cell (π.machine o₂))
      right; rw [arrival_def] at *; linarith
    · exact ih hrest h1' h2'

/-! ### Lemma S1 & Lemma S2: Append-only releases and optimistic in-transit envelope -/

/-- **Lemma S1(i)**: In every constructive completion `sT ∈ 𝒞(s)`, any operation `o` uncommitted at
`s` and assigned to machine `m` starts no earlier than `s.mchBusy m`. -/
theorem uncommitted_start_ge_mchBusy {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT)
    {o : OpId inst} (huncomm : s.opStatus o = .uncommitted)
    {m : Fin inst.numMachines} (hm : (toSchedule inst sT).machine o = m) :
    s.mchBusy m ≤ (toSchedule inst sT).start o := by
  rw [isTerminal_iff] at hterm
  obtain ⟨mT, stT, compT, hoT⟩ := hterm o
  rw [toSchedule_machine_of_realized inst sT hoT] at hm
  subst hm
  rw [toSchedule_start_of_realized inst sT hoT]
  have aux : ∀ {s₁ s₂ : ScheduleState inst},
      IsReachable inst s₁ → Reachable inst s₁ s₂ →
      s₁.opStatus o = .uncommitted →
      s₂.opStatus o = .realized mT stT compT →
      s₁.mchBusy mT ≤ stT := by
    intro s₁ s₂ hr₁ h12'
    refine Reachable.ind_head
      (motive := fun a ↦
        IsReachable inst a →
        a.opStatus o = .uncommitted →
        s₂.opStatus o = .realized mT stT compT →
        a.mchBusy mT ≤ stT)
      (fun _ hu hr ↦ by rw [hu] at hr; simp at hr)
      (fun {a b} hab hbc ih hra ha_uncomm hs2 ↦ ?_) h12' hr₁
    have hinvA := stateInvariant_of_reachable inst hra
    have hrb : IsReachable inst b := hra.step hab
    by_cases hb_uncomm : b.opStatus o = .uncommitted
    · exact (mchBusy_mono_of_step inst hinvA hab mT).trans (ih hrb hb_uncomm hs2)
    · cases hab with
      | commitZero i h0 m₀ hm₀ huncomm₀ hunres₀ =>
        by_cases ho_eq : o = ⟨i, ⟨0, h0⟩⟩
        · subst ho_eq
          have hb_real := commitSameCellState_opStatus inst a ⟨i, ⟨0, h0⟩⟩ m₀ ⟨i, ⟨0, h0⟩⟩
          simp only [↓reduceIte] at hb_real
          have hs2' := opStatus_realized_of_reachable hbc hb_real
          rw [hs2, OpStatus.realized.injEq] at hs2'
          rcases hs2' with ⟨rfl, rfl, _⟩
          exact le_max_right _ _
        · exfalso; apply hb_uncomm; simp [ho_eq, ha_uncomm]
      | commitSuccSameCell i j hj m₀ mPrev stPrev compPrev hm₀ huncomm₀ hunres₀ hprev hsame =>
        by_cases ho_eq : o = ⟨i, ⟨j + 1, hj⟩⟩
        · subst ho_eq
          have hb_real :=
            commitSameCellState_opStatus inst a ⟨i, ⟨j + 1, hj⟩⟩ m₀ ⟨i, ⟨j + 1, hj⟩⟩
          simp only [↓reduceIte] at hb_real
          have hs2' := opStatus_realized_of_reachable hbc hb_real
          rw [hs2, OpStatus.realized.injEq] at hs2'
          rcases hs2' with ⟨rfl, rfl, _⟩
          exact le_max_right _ _
        · exfalso; apply hb_uncomm; simp [ho_eq, ha_uncomm]
      | commitSuccInTransit i j hj m₀ mPrev stPrev compPrev hm₀ huncomm₀ hunres₀ hprev hdiff =>
        by_cases ho_eq : o = ⟨i, ⟨j + 1, hj⟩⟩
        · subst ho_eq
          let o' : OpId inst := ⟨i, ⟨j + 1, hj⟩⟩
          have hb_it := commitInTransitState_opStatus inst a o' m₀ (inst.cell mPrev) o'
          simp only [↓reduceIte] at hb_it
          have hrel_le : ∀ {x y : ScheduleState inst}, Reachable inst x y →
              ∀ {rel cHat : ℝ},
                x.opStatus o' = .inTransitUnserved m₀ (inst.cell mPrev) rel cHat →
                y.opStatus o' = .realized mT stT compT →
                rel ≤ stT := by
            intro x y hxy
            refine Reachable.ind_head
              (motive := fun z ↦ ∀ {rel cHat : ℝ},
                z.opStatus o' = .inTransitUnserved m₀ (inst.cell mPrev) rel cHat →
                y.opStatus o' = .realized mT stT compT →
                rel ≤ stT)
              (fun hu hr ↦ by rw [hu] at hr; simp at hr)
              (fun {x₁ x₂} hstep hx₂y ih {rel cHat} hx₁ hy ↦ ?_) hxy
            cases hstep with
            | commitZero i₁ h0₁ m₁ _ huncomm₁ _ =>
              have hne : o' ≠ ⟨i₁, ⟨0, h0₁⟩⟩ := fun h ↦ by rw [h, huncomm₁] at hx₁; simp at hx₁
              exact ih (by simpa [commitSameCellState_opStatus, hne] using hx₁) hy
            | commitSuccSameCell i₁ j₁ hj₁ m₁ _ _ _ _ huncomm₁ _ _ _ =>
              have hne : o' ≠ ⟨i₁, ⟨j₁ + 1, hj₁⟩⟩ :=
                fun h ↦ by rw [h, huncomm₁] at hx₁; simp at hx₁
              exact ih (by simpa [commitSameCellState_opStatus, hne] using hx₁) hy
            | commitSuccInTransit i₁ j₁ hj₁ m₁ mP₁ _ _ _ huncomm₁ _ _ _ =>
              have hne : o' ≠ ⟨i₁, ⟨j₁ + 1, hj₁⟩⟩ :=
                fun h ↦ by rw [h, huncomm₁] at hx₁; simp at hx₁
              exact ih (by simpa [commitInTransitState_opStatus, hne] using hx₁) hy
            | serveTransport o₁ m₁ a₁ rel₁ cHat₁ v hit =>
              by_cases ho1 : o' = o₁
              · subst ho1
                rw [hx₁, OpStatus.inTransitUnserved.injEq] at hit
                rcases hit with ⟨rfl, rfl, rfl, rfl⟩
                have hs_srv := serveTransportState_opStatus inst x₁ o' m₀
                  (inst.cell mPrev) rel cHat v o'
                simp only [↓reduceIte] at hs_srv
                rcases opStatus_inTransitServed_of_reachable hx₂y hs_srv with h1 | h2
                · rw [hy] at h1; simp at h1
                · rw [hy, OpStatus.realized.injEq] at h2
                  rcases h2 with ⟨rfl, rfl, rfl⟩
                  have hte := inst.tauEmpty_nonneg (x₁.vehCell v) (inst.cell mPrev)
                  have ht := inst.tau_nonneg (inst.cell mPrev) (inst.cell mT)
                  linarith [le_max_right (x₁.vehFree v) rel]
              · exact ih (by simpa [serveTransportState_opStatus, ho1] using hx₁) hy
            | realizeArrival o₁ _ _ _ _ _ _ _ _ _ _ hit =>
              have hne : o' ≠ o₁ := fun h ↦ by rw [h, hit] at hx₁; simp at hx₁
              exact ih (by simpa [realizeArrivalState_opStatus, hne] using hx₁) hy
          rcases opStatus_inTransitUnserved_of_reachable hbc hb_it with h1 |
            ⟨v, z, e, d, ar, comp, h2⟩ | ⟨st', comp', h3⟩
          · rw [hs2] at h1; simp at h1
          · rw [hs2] at h2; simp at h2
          · rw [hs2, OpStatus.realized.injEq] at h3
            rcases h3 with ⟨rfl, rfl, rfl⟩
            exact (le_max_right (a.jobReady i) (a.mchBusy mT)).trans (hrel_le hbc hb_it hs2)
        · exfalso; apply hb_uncomm; simp [ho_eq, ha_uncomm]
      | serveTransport o' _ _ _ _ _ hit =>
        exfalso; apply hb_uncomm
        by_cases ho_eq : o = o'
        · subst ho_eq; rw [hit] at ha_uncomm; simp at ha_uncomm
        · simp [ho_eq, ha_uncomm]
      | realizeArrival o' _ _ _ _ _ _ _ _ _ _ hit =>
        exfalso; apply hb_uncomm
        by_cases ho_eq : o = o'
        · subst ho_eq; rw [hit] at ha_uncomm; simp at ha_uncomm
        · simp [ho_eq, ha_uncomm]
  exact aux hreach h12 huncomm hoT

/-- **Lemma S1(ii)**: In every constructive completion `sT ∈ 𝒞(s)`, any future transport task
served by vehicle `v` (not already in `s.vehLog v`) departs no earlier than `s.vehFree v`. -/
theorem veh_future_depart_ge_vehFree {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT)
    {v : Fin inst.numVehicles} {o : OpId inst}
    (hmem : o ∈ (toSchedule inst sT).vehSeq v)
    (hnot : o ∉ (s.vehLog v).map (·.op)) :
    s.vehFree v ≤ (toSchedule inst sT).depart o := by
  have hπ := toSchedule_isDisjunctive hreach h12 hterm
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
  rcases hπ with ⟨_, _, _, _, _, _, _, hvalid, _, _, _, hfree⟩
  have he := hfree v o hmem hnot
  have aux : ∀ {c : Fin inst.numCells} {f : ℝ} {L : List (OpId inst)},
      isVehSeqValid inst (toSchedule inst sT) c f L → o ∈ L →
      (toSchedule inst sT).emptyStart o ≤ (toSchedule inst sT).depart o := by
    intro c f L hL
    induction L generalizing c f with
    | nil => intro h; simp at h
    | cons x xs ih =>
      rw [isVehSeqValid_cons] at hL
      rcases hL with ⟨_, _, hd, hrest⟩
      have hte' := inst.tauEmpty_nonneg c (pickupCell inst (toSchedule inst sT) x)
      intro hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · linarith
      · exact ih hrest hxs
  exact he.trans (aux (hvalid v) hmem)

/-- **Lemma S2** (served branch): For any served in-transit operation `o` at reachable state `s`
and any `π ∈ ℱ(s)`, `cHat ≤ completion inst π o`. -/
theorem inTransitServed_completion_ge_cHat {inst : JobShopInstance} {s : ScheduleState inst}
    (hinv : StateInvariant inst s) {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    {o : OpId inst} {m : Fin inst.numMachines} {a : Fin inst.numCells} {rel cHat : ℝ}
    {v : Fin inst.numVehicles} {z : Fin inst.numCells} {e d ar comp : ℝ}
    (hit : s.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) :
    cHat ≤ completion inst π o := by
  have ho_inv := hinv.op_inv o
  rw [hit] at ho_inv
  rcases ho_inv with ⟨_, ⟨p, mPrev, stPrev, compPrev, hp, hsp, ha, hdiff, _⟩,
    hcHat, hrel, hd, harr, _, _, _, _, _, _⟩
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
  rcases hπ with ⟨_, _, _, hprec, _, _, _, _, hreal_f, _, hserved_f, _⟩
  obtain ⟨hm_o, _, hd_o, _⟩ := hserved_f o m a rel cHat v z e d ar comp hit
  obtain ⟨hm_p, _⟩ := hreal_f p mPrev stPrev compPrev hsp
  have hpick : pickupCell inst π o = a := by
    simp only [pickupCell_def, hp, hm_p, ha]
  have hcell_ne : inst.cell (π.machine p) ≠ inst.cell (π.machine o) := by
    rw [hm_p, hm_o, ← ha]; exact hdiff
  have harr_le := ((hprec o p hp).2 hcell_ne).2
  rw [arrival_def, hpick, hm_o, hd_o, hd] at harr_le
  have hte := inst.tauEmpty_nonneg z a
  rw [completion_def, hm_o]
  linarith

/-- **Lemma S2** (unserved branch): For any unserved in-transit operation `o` at reachable state
`s` and any constructive completion `sT ∈ 𝒞(s)`, `cHat ≤ completion inst (toSchedule inst sT) o`. -/
theorem inTransitUnserved_completion_ge_cHat {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT)
    {o : OpId inst} {m : Fin inst.numMachines} {a : Fin inst.numCells} {rel cHat : ℝ}
    (hit : s.opStatus o = .inTransitUnserved m a rel cHat) :
    cHat ≤ completion inst (toSchedule inst sT) o := by
  rw [isTerminal_iff] at hterm
  obtain ⟨mT, stT, compT, hoT⟩ := hterm o
  have aux : ∀ {s₁ s₂ : ScheduleState inst},
      IsReachable inst s₁ → Reachable inst s₁ s₂ →
      s₁.opStatus o = .inTransitUnserved m a rel cHat →
      s₂.opStatus o = .realized mT stT compT →
      cHat ≤ compT := by
    intro s₁ s₂ hr₁ h12'
    refine Reachable.ind_head
      (motive := fun a₀ ↦
        IsReachable inst a₀ →
        a₀.opStatus o = .inTransitUnserved m a rel cHat →
        s₂.opStatus o = .realized mT stT compT →
        cHat ≤ compT)
      (fun _ hu hr ↦ by rw [hu] at hr; simp at hr)
      (fun {a₀ b₀} hab hbc ih hra ha_it hs2 ↦ ?_) h12' hr₁
    rcases opStatus_inTransitUnserved_of_step hab ha_it with hb_it |
      ⟨v, z, e, d, ar, comp, hb_srv⟩ | ⟨st', comp', hb_real⟩
    · exact ih (hra.step hab) hb_it hs2
    · have hs2' := opStatus_inTransitServed_of_reachable hbc hb_srv
      rcases hs2' with h1 | h2
      · rw [hs2] at h1; simp at h1
      · rw [hs2, OpStatus.realized.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl⟩
        have hinvB := stateInvariant_of_reachable inst (hra.step hab)
        have hoB := hinvB.op_inv o; rw [hb_srv] at hoB
        rcases hoB with ⟨_, _, hcHat, hrel, hd, harr, hcomp, _, _, _, _, _⟩
        have hte := inst.tauEmpty_nonneg z a
        linarith
    · exfalso
      cases hab with
      | commitZero i h0 _ _ huncomm _ =>
        by_cases ho_eq : o = ⟨i, ⟨0, h0⟩⟩
        · subst ho_eq; rw [huncomm] at ha_it; simp at ha_it
        · simp [ho_eq, ha_it] at hb_real
      | commitSuccSameCell i j hj _ _ _ _ _ huncomm _ _ _ =>
        by_cases ho_eq : o = ⟨i, ⟨j + 1, hj⟩⟩
        · subst ho_eq; rw [huncomm] at ha_it; simp at ha_it
        · simp [ho_eq, ha_it] at hb_real
      | commitSuccInTransit i j hj _ _ _ _ _ huncomm _ _ _ =>
        by_cases ho_eq : o = ⟨i, ⟨j + 1, hj⟩⟩
        · subst ho_eq; rw [huncomm] at ha_it; simp at ha_it
        · simp [ho_eq, ha_it] at hb_real
      | serveTransport o' _ _ _ _ _ hit' =>
        by_cases ho_eq : o = o'
        · subst ho_eq; simp at hb_real
        · simp [ho_eq, ha_it] at hb_real
      | realizeArrival o' _ _ _ _ _ _ _ _ _ _ hit' =>
        by_cases ho_eq : o = o'
        · subst ho_eq; rw [hit'] at ha_it; simp at ha_it
        · simp [ho_eq, ha_it] at hb_real
  have hle := aux hreach h12 hit hoT
  rw [toSchedule_completion_of_realized (stateInvariant_of_reachable inst (hreach.trans h12)) hoT,
    stateCompletion_realized inst sT o mT stT compT hoT]
  exact hle

/-! ### Proposition S1: Chain floor admissibility and realized equality -/

private lemma chainFloor_le_completion_of_disjunctive {inst : JobShopInstance}
    {s : ScheduleState inst} (hinv : StateInvariant inst s)
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    (hunserved : ∀ q m a rel cHat,
      s.opStatus q = .inTransitUnserved m a rel cHat → cHat ≤ completion inst π q)
    (o : OpId inst) :
    chainFloor inst s o ≤ completion inst π o := by
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨helig, hstart, _, hprec, _, _, _, _, hreal_f, _, _, _⟩
  rcases o with ⟨i, ⟨j, hj⟩⟩
  induction j with
  | zero =>
    cases hs : s.opStatus ⟨i, ⟨0, hj⟩⟩ with
    | realized m st comp =>
      rw [chainFloor_realized inst s ⟨i, ⟨0, hj⟩⟩ m st comp hs]
      have ho := hinv.op_inv ⟨i, ⟨0, hj⟩⟩; rw [hs] at ho
      obtain ⟨hm, hst⟩ := hreal_f ⟨i, ⟨0, hj⟩⟩ m st comp hs
      rw [completion_def, hm, hst]
      exact le_of_eq ho.2.2.1
    | inTransitUnserved m a rel cHat =>
      rw [chainFloor_inTransitUnserved inst s ⟨i, ⟨0, hj⟩⟩ m a rel cHat hs]
      exact hunserved ⟨i, ⟨0, hj⟩⟩ m a rel cHat hs
    | inTransitServed m a rel cHat v z e d ar comp =>
      rw [chainFloor_inTransitServed inst s ⟨i, ⟨0, hj⟩⟩ m a rel cHat v z e d ar comp hs]
      exact inTransitServed_completion_ge_cHat hinv hπ hs
    | uncommitted =>
      rw [chainFloor_uncommitted_zero inst s i hj hs, completion_def]
      have hp := minProc_le inst ⟨i, ⟨0, hj⟩⟩ (helig ⟨i, ⟨0, hj⟩⟩)
      linarith [hstart ⟨i, ⟨0, hj⟩⟩]
  | succ k ih =>
    cases hs : s.opStatus ⟨i, ⟨k + 1, hj⟩⟩ with
    | realized m st comp =>
      rw [chainFloor_realized inst s ⟨i, ⟨k + 1, hj⟩⟩ m st comp hs]
      have ho := hinv.op_inv ⟨i, ⟨k + 1, hj⟩⟩; rw [hs] at ho
      obtain ⟨hm, hst⟩ := hreal_f ⟨i, ⟨k + 1, hj⟩⟩ m st comp hs
      rw [completion_def, hm, hst]
      exact le_of_eq ho.2.2.1
    | inTransitUnserved m a rel cHat =>
      rw [chainFloor_inTransitUnserved inst s ⟨i, ⟨k + 1, hj⟩⟩ m a rel cHat hs]
      exact hunserved ⟨i, ⟨k + 1, hj⟩⟩ m a rel cHat hs
    | inTransitServed m a rel cHat v z e d ar comp =>
      rw [chainFloor_inTransitServed inst s ⟨i, ⟨k + 1, hj⟩⟩ m a rel cHat v z e d ar comp hs]
      exact inTransitServed_completion_ge_cHat hinv hπ hs
    | uncommitted =>
      let p : OpId inst := ⟨i, ⟨k, Nat.lt_of_succ_lt hj⟩⟩
      let o : OpId inst := ⟨i, ⟨k + 1, hj⟩⟩
      rw [chainFloor_uncommitted_succ inst s i k hj hs]
      have hih := ih (Nat.lt_of_succ_lt hj)
      have hproc := minProc_le inst o (helig o)
      have htr := minTravel_le inst (predOp?_succ inst i k hj) (helig p) (helig o)
      rw [completion_def inst π o]
      by_cases hcell : inst.cell (π.machine p) = inst.cell (π.machine o)
      · have hz := minTravel_eq_zero_of_same_cell inst (predOp?_succ inst i k hj)
          (helig p) (helig o) hcell
        have hst := (hprec o p (predOp?_succ inst i k hj)).1 hcell
        linarith
      · obtain ⟨hdep, harr⟩ := (hprec o p (predOp?_succ inst i k hj)).2 hcell
        simp only [arrival_def, pickupCell_def, o, predOp?_succ] at harr
        linarith

/-- **Proposition S1** (per-operation bound): For every reachable `s`, every `sT ∈ 𝒞(s)`, and
every operation `o`, `c(o) ≤ \gamma_\pi(o)`. -/
theorem chainFloor_le_completion {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT)
    (o : OpId inst) :
    chainFloor inst s o ≤ completion inst (toSchedule inst sT) o :=
  chainFloor_le_completion_of_disjunctive (stateInvariant_of_reachable inst hreach)
    (toSchedule_isDisjunctive hreach h12 hterm)
    (fun _ _ _ _ _ hit ↦ inTransitUnserved_completion_ge_cHat hreach h12 hterm hit) o

/-- **Proposition S1** (realized equality): For every reachable `s`, every `sT ∈ 𝒞(s)`, and
every realized operation `o` at `s`, `c(o) = \gamma_\pi(o)`. -/
theorem chainFloor_eq_completion_of_realized {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (_hterm : IsTerminal inst sT)
    {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (hreal : s.opStatus o = .realized m st comp) :
    chainFloor inst s o = completion inst (toSchedule inst sT) o := by
  have hinvT := stateInvariant_of_reachable inst (hreach.trans h12)
  have hoT := opStatus_realized_of_reachable h12 hreal
  rw [chainFloor_realized inst s o m st comp hreal,
    toSchedule_completion_of_realized hinvT hoT,
    stateCompletion_realized inst sT o m st comp hoT]

/-- **Proposition S1**: At every reachable state `s` and every `sT ∈ 𝒞(s)`,
`B_chain(s) ≤ C_max(\pi)`. -/
theorem bChain_le_makespan {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT) :
    bChain inst s ≤ makespan inst (toSchedule inst sT) := by
  have hπ := toSchedule_isDisjunctive hreach h12 hterm
  rw [bChain_def, Finset.sup'_le_iff]
  intro o _
  exact (chainFloor_le_completion hreach h12 hterm o).trans
    (completion_le_makespan_of_disjunctive hπ o)

/-! ### Proposition S2: Machine-capacity relaxation admissibility -/

private lemma bMch_le_makespan_of_bound {inst : JobShopInstance} (_hpure : IsTypePure inst)
    {s : ScheduleState inst} {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    (hm_le_C : ∀ m, s.mchBusy m ≤ makespan inst π)
    (hm_start : ∀ o m, s.opStatus o = .uncommitted → π.machine o = m →
      s.mchBusy m ≤ π.start o) :
    bMch inst s ≤ makespan inst π := by
  classical
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨helig, _, hnoov, _⟩
  let C := makespan inst π
  rw [bMch_def, Finset.sup'_le_iff]
  intro g hg
  have hg_ne : g.Nonempty := mem_eligGroups_nonempty inst hg
  have hg_pos : (0 : ℝ) < (g.card : ℝ) := Nat.cast_pos.mpr hg_ne.card_pos
  rw [div_le_iff₀ hg_pos]
  let U_g : Finset (OpId inst) := (Finset.univ : Finset (OpId inst)).filter
    (fun o ↦ s.opStatus o = .uncommitted ∧ inst.elig o.job o.idx = g)
  have hmaps : ∀ o ∈ U_g, π.machine o ∈ g := by
    intro o ho
    rw [Finset.mem_filter] at ho
    rw [← ho.2.2]
    exact helig o
  have hwork_eq : groupWork inst s g =
      ∑ m ∈ g, ∑ o ∈ U_g.filter (fun o ↦ π.machine o = m), minProc inst o := by
    rw [groupWork_def]
    convert (Finset.sum_fiberwise_of_maps_to hmaps (minProc inst)).symm
  have hper_m : ∀ m ∈ g,
      s.mchBusy m + ∑ o ∈ U_g.filter (fun o ↦ π.machine o = m), minProc inst o ≤ C := by
    intro m hm_g
    let U_m := U_g.filter (fun o ↦ π.machine o = m)
    have hsum_le :
        ∑ o ∈ U_m, minProc inst o ≤ ∑ o ∈ U_m, (completion inst π o - π.start o) := by
      refine Finset.sum_le_sum fun o ho ↦ ?_
      rw [Finset.mem_filter] at ho
      have hproc := minProc_le inst o (helig o)
      rw [completion_def]
      linarith
    have hpack :
        ∑ o ∈ U_m, (completion inst π o - π.start o) ≤ C - s.mchBusy m := by
      refine sum_sub_le_of_pairwiseDisjoint_Ico U_m π.start (completion inst π) ?_ ?_
        (s.mchBusy m) C (hm_le_C m) ?_
      · intro o _
        rw [completion_def]
        linarith [inst.proc_pos o.job o.idx (π.machine o) (helig o)]
      · intro o₁ ho₁ o₂ ho₂ hne
        rw [Finset.mem_coe, Finset.mem_filter] at ho₁ ho₂
        exact disjoint_Ico_of_le (hnoov o₁ o₂ hne (ho₁.2.trans ho₂.2.symm))
      · intro o ho
        rw [Finset.mem_filter, Finset.mem_filter] at ho
        exact ⟨hm_start o m ho.1.2.1 ho.2, completion_le_makespan_of_disjunctive hπ o⟩
    linarith
  have htot :
      groupBusy inst s g + groupWork inst s g ≤ ∑ _m ∈ g, C := by
    rw [groupBusy_def, hwork_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper_m
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using htot

/-- **Proposition S2**: Under type-pure machine eligibility (`IsTypePure inst`), at every
reachable state `s` and every `sT ∈ 𝒞(s)`, `B_mch(s) ≤ C_max(\pi)`. -/
theorem bMch_le_makespan {inst : JobShopInstance} (hpure : IsTypePure inst)
    {s sT : ScheduleState inst} (hreach : IsReachable inst s)
    (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT) :
    bMch inst s ≤ makespan inst (toSchedule inst sT) := by
  have hinv := stateInvariant_of_reachable inst hreach
  have hπ := toSchedule_isDisjunctive hreach h12 hterm
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨_, _, _, _, _, _, _, _, hreal_f, hit_u, hit_s, _⟩
  refine bMch_le_makespan_of_bound hpure hπ ?_ ?_
  · intro m
    rcases hinv.mchBusy_upper m with h0 | ⟨o, st, comp, ho, hb⟩ |
      ⟨o, a, rel, cHat, ho, hb⟩ | ⟨o, a, rel, cHat, v, z, e, d, ar, comp, ho, hb⟩
    · rw [h0]; exact makespan_nonneg_of_disjunctive hπ
    · have ho_inv := hinv.op_inv o; rw [ho] at ho_inv
      obtain ⟨hm, hst⟩ := hreal_f o m st comp ho
      have hcomp : completion inst (toSchedule inst sT) o = comp := by
        rw [completion_def, hm, hst]; exact ho_inv.2.2.1.symm
      rw [hb, ← hcomp]
      exact completion_le_makespan_of_disjunctive hπ o
    · rw [hb]
      exact (inTransitUnserved_completion_ge_cHat hreach h12 hterm ho).trans
        (completion_le_makespan_of_disjunctive hπ o)
    · rw [hb]
      exact (inTransitServed_completion_ge_cHat hinv hπ ho).trans
        (completion_le_makespan_of_disjunctive hπ o)
  · intro o m huncomm hm
    exact uncommitted_start_ge_mchBusy hreach h12 hterm huncomm hm

/-- At any reachable terminal state `sT`, `B_mch(sT) ≤ C_max(sT)` holds unconditionally. -/
theorem bMch_terminal_le_stateMakespan {inst : JobShopInstance} {sT : ScheduleState inst}
    (hreach : IsReachable inst sT) (hterm : IsTerminal inst sT) :
    bMch inst sT ≤ stateMakespan inst sT := by
  have hreach' := hreach
  rw [isReachable_iff] at hreach'
  have hinv := stateInvariant_of_reachable inst hreach
  have hπ := toSchedule_isDisjunctive (isReachable_root inst) hreach' hterm
  have hC_nn : 0 ≤ stateMakespan inst sT := by
    rw [← toSchedule_makespan_eq hreach hterm]
    exact makespan_nonneg_of_disjunctive hπ
  have hterm' := hterm
  rw [isTerminal_iff] at hterm'
  have hm_le : ∀ m : Fin inst.numMachines, sT.mchBusy m ≤ stateMakespan inst sT := by
    intro m
    rcases hinv.mchBusy_upper m with h0 | ⟨o, st, comp, ho, hb⟩ |
      ⟨o, a, rel, cHat, ho, _⟩ | ⟨o, a, rel, cHat, v, z, e, d, ar, comp, ho, _⟩
    · rw [h0]; exact hC_nn
    · rw [← toSchedule_makespan_eq hreach hterm, hb,
        ← stateCompletion_realized inst sT o m st comp ho,
        ← toSchedule_completion_of_realized hinv ho]
      exact completion_le_makespan_of_disjunctive hπ o
    · obtain ⟨m', st', comp', hreal⟩ := hterm' o
      rw [hreal] at ho; simp at ho
    · obtain ⟨m', st', comp', hreal⟩ := hterm' o
      rw [hreal] at ho; simp at ho
  rw [bMch_def, Finset.sup'_le_iff]
  intro g hg
  have hg_ne : g.Nonempty := mem_eligGroups_nonempty inst hg
  have hg_pos : (0 : ℝ) < (g.card : ℝ) := Nat.cast_pos.mpr hg_ne.card_pos
  rw [groupWork_eq_zero_of_terminal inst hterm g, add_zero, div_le_iff₀ hg_pos, groupBusy_def]
  have hsum : ∑ m ∈ g, sT.mchBusy m ≤ ∑ _m ∈ g, stateMakespan inst sT :=
    Finset.sum_le_sum fun m _ ↦ hm_le m
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-! ### Proposition S3: Fleet-capacity relaxation admissibility & Remark S1 monotonicity -/

private lemma bVehAgg_le_makespan_of_bound {inst : JobShopInstance}
    {s : ScheduleState inst} (hinv : StateInvariant inst s)
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    (hv_le_C : ∀ v, s.vehFree v ≤ makespan inst π) :
    bVehAgg inst s ≤ makespan inst π := by
  classical
  rw [bVehAgg_def]
  split_ifs with hw
  · have hπ' := hπ
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
    rcases hπ' with ⟨helig, _, _, hprec, _, hveh_disj, hveh_iff, hveh_valid,
      hreal_f, hit_u, _, hveh_free⟩
    let C := makespan inst π
    have hop_in_seq : ∀ o : OpId inst, 0 < opPendingTransport inst s o →
        ∃ v : Fin inst.numVehicles,
          o ∈ π.vehSeq v ∧ o ∉ (s.vehLog v).map (·.op) ∧
          opPendingTransport inst s o ≤ arrival inst π o - π.depart o := by
      intro o hop
      cases hs : s.opStatus o with
      | realized m st comp =>
        rw [opPendingTransport_realized inst s o m st comp hs] at hop
        exact absurd hop (lt_irrefl 0)
      | inTransitServed m a rel cHat v z e d ar comp =>
        rw [opPendingTransport_inTransitServed inst s o m a rel cHat v z e d ar comp hs] at hop
        exact absurd hop (lt_irrefl 0)
      | inTransitUnserved m a rel cHat =>
        rw [opPendingTransport_inTransitUnserved inst s o m a rel cHat hs] at hop
        have ho_inv := hinv.op_inv o; rw [hs] at ho_inv
        rcases ho_inv with ⟨_, ⟨p, mPrev, stPrev, compPrev, hp, hsp, ha, hdiff, _⟩, _⟩
        have hm_o : π.machine o = m := hit_u o m a rel cHat hs
        have hm_p : π.machine p = mPrev := (hreal_f p mPrev stPrev compPrev hsp).1
        have hneed : needsTransport inst π o = true := by
          simp only [needsTransport_def, hp, hm_p, hm_o, ← ha]
          exact decide_eq_true hdiff
        obtain ⟨v, hv⟩ := (hveh_iff o).mpr hneed
        have hnot : o ∉ (s.vehLog v).map (·.op) := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨t, ht_mem, ht_op⟩ := hmem
          rcases (hinv.vehLog_task_inv v t ht_mem).2 with ⟨_, _, _, _, hst, _⟩ | ⟨_, _, hst, _⟩
          · rw [ht_op, hs] at hst; simp at hst
          · rw [ht_op, hs] at hst; simp at hst
        refine ⟨v, hv, hnot, ?_⟩
        simp only [opPendingTransport_inTransitUnserved inst s o m a rel cHat hs,
          arrival_def, pickupCell_def, hp, hm_p, hm_o, ha]
        linarith
      | uncommitted =>
        rw [opPendingTransport_uncommitted inst s o hs] at hop
        obtain ⟨p, hp⟩ := exists_pred_of_isMandatoryMove inst ((isMandatoryMove_iff inst o).mpr hop)
        have htr_le : minTravel inst o ≤
            inst.tau (inst.cell (π.machine p)) (inst.cell (π.machine o)) :=
          minTravel_le inst hp (helig p) (helig o)
        have hdiff : inst.cell (π.machine p) ≠ inst.cell (π.machine o) := by
          intro hcell
          rw [hcell, inst.tau_self] at htr_le
          linarith
        have hneed : needsTransport inst π o = true := by
          simp only [needsTransport_def, hp]
          exact decide_eq_true hdiff
        obtain ⟨v, hv⟩ := (hveh_iff o).mpr hneed
        have hnot : o ∉ (s.vehLog v).map (·.op) := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨t, ht_mem, ht_op⟩ := hmem
          rcases (hinv.vehLog_task_inv v t ht_mem).2 with ⟨_, _, _, _, hst, _⟩ | ⟨_, _, hst, _⟩
          · rw [ht_op, hs] at hst; simp at hst
          · rw [ht_op, hs] at hst; simp at hst
        refine ⟨v, hv, hnot, ?_⟩
        simp only [opPendingTransport_uncommitted inst s o hs, arrival_def, pickupCell_def, hp]
        linarith
    have hex_pos : ∃ o : OpId inst, 0 < opPendingTransport inst s o := by
      by_contra hall
      push Not at hall
      have hle : pendingTransportWork inst s ≤ 0 := by
        rw [pendingTransportWork_def]
        exact Finset.sum_nonpos fun o _ ↦ hall o
      linarith
    obtain ⟨o₀, ho₀⟩ := hex_pos
    obtain ⟨v₀, _, _, _⟩ := hop_in_seq o₀ ho₀
    have hv_pos : 0 < inst.numVehicles := v₀.pos
    rw [bVehAggRaw_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hv_pos hn),
      div_le_iff₀ (Nat.cast_pos.mpr hv_pos)]
    let P_v : Fin inst.numVehicles → Finset (OpId inst) := fun v ↦
      (π.vehSeq v).toFinset.filter (fun o ↦ o ∉ (s.vehLog v).map (·.op))
    have hwork_le : pendingTransportWork inst s ≤
        ∑ v : Fin inst.numVehicles, ∑ o ∈ P_v v, (arrival inst π o - π.depart o) := by
      rw [pendingTransportWork_def]
      let posOps := (Finset.univ : Finset (OpId inst)).filter
        (fun o ↦ 0 < opPendingTransport inst s o)
      have hsum_pos :
          ∑ o : OpId inst, opPendingTransport inst s o =
            ∑ o ∈ posOps, opPendingTransport inst s o := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun o ↦ 0 < opPendingTransport inst s o)]
        have hz : ∑ o ∈ Finset.univ.filter (fun o ↦ ¬ 0 < opPendingTransport inst s o),
            opPendingTransport inst s o = 0 := by
          apply Finset.sum_eq_zero
          intro o ho
          rw [Finset.mem_filter] at ho
          linarith [opPendingTransport_nonneg inst s o, not_lt.mp ho.2]
        rw [hz, add_zero]
      rw [hsum_pos]
      have hdisj_P :
          ((Finset.univ : Finset (Fin inst.numVehicles)) :
            Set (Fin inst.numVehicles)).PairwiseDisjoint P_v := by
        intro v₁ _ v₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho₁ ho₂
        rw [Finset.mem_filter, List.mem_toFinset] at ho₁ ho₂
        exact List.disjoint_left.mp (hveh_disj v₁ v₂ hne) ho₁.1 ho₂.1
      rw [← Finset.sum_biUnion hdisj_P]
      have hsub_P : posOps ⊆ Finset.univ.biUnion P_v := by
        intro o ho
        rw [Finset.mem_filter] at ho
        obtain ⟨v, hv_mem, hv_not, _⟩ := hop_in_seq o ho.2
        rw [Finset.mem_biUnion]
        exact ⟨v, Finset.mem_univ v,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_mem, hv_not⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_P
        (fun o _ _ ↦ opPendingTransport_nonneg inst s o)).trans ?_
      · refine Finset.sum_le_sum fun o ho ↦ ?_
        rw [Finset.mem_biUnion] at ho
        obtain ⟨v, _, ho_v⟩ := ho
        rw [Finset.mem_filter, List.mem_toFinset] at ho_v
        by_cases hpos : 0 < opPendingTransport inst s o
        · obtain ⟨v', hv'_mem, _, hle'⟩ := hop_in_seq o hpos
          exact hle'
        · have hz : opPendingTransport inst s o = 0 := by
            linarith [opPendingTransport_nonneg inst s o, not_lt.mp hpos]
          rw [hz, arrival_def]
          linarith [inst.tau_nonneg (pickupCell inst π o) (inst.cell (π.machine o))]
    have hper_v : ∀ v : Fin inst.numVehicles,
        s.vehFree v + ∑ o ∈ P_v v, (arrival inst π o - π.depart o) ≤ C := by
      intro v
      have hpack :
          ∑ o ∈ P_v v, (arrival inst π o - π.depart o) ≤ C - s.vehFree v := by
        refine sum_sub_le_of_pairwiseDisjoint_Ico (P_v v) π.depart (arrival inst π) ?_ ?_
          (s.vehFree v) C (hv_le_C v) ?_
        · intro o _
          rw [arrival_def]
          linarith [inst.tau_nonneg (pickupCell inst π o) (inst.cell (π.machine o))]
        · intro o₁ ho₁ o₂ ho₂ hne
          rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ho₁ ho₂
          exact isVehSeqValid_pairwise_Ico_disjoint (hveh_valid v) ho₁.1 ho₂.1 hne
        · intro o ho
          rw [Finset.mem_filter, List.mem_toFinset] at ho
          have he := hveh_free v o ho.1 ho.2
          have hneed : needsTransport inst π o = true := (hveh_iff o).mp ⟨v, ho.1⟩
          rw [needsTransport_def] at hneed
          cases hp : predOp? inst o with
          | none => rw [hp] at hneed; simp at hneed
          | some p =>
            rw [hp, decide_eq_true_iff] at hneed
            have harr_le := ((hprec o p hp).2 hneed).2
            have hcomp_le : π.start o ≤ completion inst π o := by
              rw [completion_def]
              linarith [inst.proc_pos o.job o.idx (π.machine o) (helig o)]
            have hdep_ge : s.vehFree v ≤ π.depart o := by
              have aux : ∀ {c : Fin inst.numCells} {f : ℝ} {L : List (OpId inst)},
                  isVehSeqValid inst π c f L → o ∈ L → π.emptyStart o ≤ π.depart o := by
                intro c f L hL
                induction L generalizing c f with
                | nil => intro h; simp at h
                | cons x xs ih =>
                  rw [isVehSeqValid_cons] at hL
                  rcases hL with ⟨_, _, hd, hrest⟩
                  have hte' := inst.tauEmpty_nonneg c (pickupCell inst π x)
                  intro hx
                  rcases List.mem_cons.mp hx with rfl | hxs
                  · linarith
                  · exact ih hrest hxs
              exact he.trans (aux (hveh_valid v) ho.1)
            exact ⟨hdep_ge,
              harr_le.trans (hcomp_le.trans (completion_le_makespan_of_disjunctive hπ o))⟩
      linarith
    have htot :
        (∑ v : Fin inst.numVehicles, s.vehFree v) + pendingTransportWork inst s ≤
          ∑ _v : Fin inst.numVehicles, C := by
      have h1 := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) ↦ hper_v v)
      rw [Finset.sum_add_distrib] at h1
      linarith
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using htot
  · exact makespan_nonneg_of_disjunctive hπ

/-- **Proposition S3** (aggregate form): At every reachable state `s` and every `sT ∈ 𝒞(s)`,
`B_veh^agg(s) ≤ C_max(\pi)`. -/
theorem bVehAgg_le_makespan {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT) :
    bVehAgg inst s ≤ makespan inst (toSchedule inst sT) := by
  have hinv := stateInvariant_of_reachable inst hreach
  have hπ := toSchedule_isDisjunctive hreach h12 hterm
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨helig, _, _, hprec, _, _, hveh_iff, _, hreal_f, _, hserved_f, _⟩
  refine bVehAgg_le_makespan_of_bound hinv hπ ?_
  intro v
  rcases hinv.vehFree_upper v with h0 |
    ⟨o, m, a, rel, cHat, z, e, d, ar, comp, ho, hv⟩ |
    ⟨o, m, st, comp, ho, hv⟩
  · rw [h0]; exact makespan_nonneg_of_disjunctive hπ
  · obtain ⟨hm_o, _, hd_o, hmem_o⟩ := hserved_f o m a rel cHat v z e d ar comp ho
    have ho_inv := hinv.op_inv o; rw [ho] at ho_inv
    rcases ho_inv with ⟨_, ⟨p, mPrev, stPrev, compPrev, hp, hsp, ha, hdiff, _⟩,
      _, _, hd, harr, _, _, _, _, _, _⟩
    obtain ⟨hm_p, _⟩ := hreal_f p mPrev stPrev compPrev hsp
    have hcell_ne : inst.cell ((toSchedule inst sT).machine p) ≠
        inst.cell ((toSchedule inst sT).machine o) := by
      rw [hm_p, hm_o, ← ha]; exact hdiff
    have harr_le := ((hprec o p hp).2 hcell_ne).2
    simp only [arrival_def, pickupCell_def, hp, hm_p, hm_o, ha, hd_o, hd] at harr_le
    have hcomp_le : (toSchedule inst sT).start o ≤ completion inst (toSchedule inst sT) o := by
      rw [completion_def]
      linarith [inst.proc_pos o.job o.idx ((toSchedule inst sT).machine o) (helig o)]
    have hcomp_C := completion_le_makespan_of_disjunctive hπ o
    rw [hv, harr, hd, ha]
    linarith
  · obtain ⟨hm_o, hst_o⟩ := hreal_f o m st comp ho
    have ho_inv := hinv.op_inv o; rw [ho] at ho_inv
    have hcomp : completion inst (toSchedule inst sT) o = comp := by
      rw [completion_def, hm_o, hst_o]; exact ho_inv.2.2.1.symm
    exact hv.trans (hcomp ▸ completion_le_makespan_of_disjunctive hπ o)

/-- **Proposition S3** (head form): At every reachable state `s` and every `sT ∈ 𝒞(s)`,
`B_veh(s) ≤ C_max(\pi)`. -/
theorem bVeh_le_makespan {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (h12 : Reachable inst s sT) (hterm : IsTerminal inst sT) :
    bVeh inst s ≤ makespan inst (toSchedule inst sT) :=
  (bVeh_le_bVehAgg inst s).trans (bVehAgg_le_makespan hreach h12 hterm)

/-- **Remark S1**: The unmasked aggregate fleet expression
`(\sum_v f_v + W_tr(s)) / |V|` is nondecreasing across every single constructive transition. -/
theorem bVehAggRaw_mono_of_step {inst : JobShopInstance} {s s' : ScheduleState inst}
    (hinv : StateInvariant inst s) (hstep : Step inst s s') :
    bVehAggRaw inst s ≤ bVehAggRaw inst s' := by
  classical
  rw [bVehAggRaw_def, bVehAggRaw_def]
  split_ifs with hv
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    cases hstep with
    | commitZero i h0 m _ huncomm _ =>
      simp_rw [commitSameCellState_vehFree]
      refine add_le_add le_rfl ?_
      rw [pendingTransportWork_def, pendingTransportWork_def]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hqo : q = ⟨i, ⟨0, h0⟩⟩
      · subst hqo
        rw [opPendingTransport_uncommitted inst s ⟨i, ⟨0, h0⟩⟩ huncomm]
        simp [opPendingTransport_def, minTravel_zero inst i h0]
      · simp [opPendingTransport_def, hqo]
    | commitSuccSameCell i j hj m mPrev stPrev compPrev hm huncomm _ hprev hsame =>
      let p : OpId inst := ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩
      have hp_inv := hinv.op_inv p; rw [hprev] at hp_inv
      simp_rw [commitSameCellState_vehFree]
      refine add_le_add le_rfl ?_
      rw [pendingTransportWork_def, pendingTransportWork_def]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hqo : q = ⟨i, ⟨j + 1, hj⟩⟩
      · subst hqo
        rw [opPendingTransport_uncommitted inst s ⟨i, ⟨j + 1, hj⟩⟩ huncomm,
          minTravel_eq_zero_of_same_cell inst (predOp?_succ inst i j hj) hp_inv.1 hm hsame]
        simp [opPendingTransport_def]
      · simp [opPendingTransport_def, hqo]
    | commitSuccInTransit i j hj m mPrev stPrev compPrev hm huncomm _ hprev _ =>
      let p : OpId inst := ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩
      have hp_inv := hinv.op_inv p; rw [hprev] at hp_inv
      simp_rw [commitInTransitState_vehFree]
      refine add_le_add le_rfl ?_
      rw [pendingTransportWork_def, pendingTransportWork_def]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hqo : q = ⟨i, ⟨j + 1, hj⟩⟩
      · subst hqo
        rw [opPendingTransport_uncommitted inst s ⟨i, ⟨j + 1, hj⟩⟩ huncomm]
        simpa [opPendingTransport_def] using
          minTravel_le inst (predOp?_succ inst i j hj) hp_inv.1 hm
      · simp [opPendingTransport_def, hqo]
    | serveTransport o m a rel cHat v hit =>
      let z := s.vehCell v
      let dep := max (s.vehFree v) rel
      let emptyEnd := dep + inst.tauEmpty z a
      let arr := emptyEnd + inst.tau a (inst.cell m)
      let comp := arr + inst.proc o.job o.idx m
      have hvf_sum :
          ∑ v' : Fin inst.numVehicles, (serveTransportState inst s o m a rel cHat v).vehFree v' =
            (∑ v' : Fin inst.numVehicles, s.vehFree v') + (arr - s.vehFree v) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase Finset.univ s.vehFree (Finset.mem_univ v)]
        have h_erase :
            ∑ v' ∈ Finset.univ.erase v,
              (serveTransportState inst s o m a rel cHat v).vehFree v' =
              ∑ v' ∈ Finset.univ.erase v, s.vehFree v' := by
          refine Finset.sum_congr rfl fun v' hv' ↦ ?_
          simp [Finset.ne_of_mem_erase hv']
        have h_at : (serveTransportState inst s o m a rel cHat v).vehFree v = arr := by
          simp [arr, emptyEnd, dep, z]
        rw [h_erase, h_at]
        ring
      have hw_sum :
          pendingTransportWork inst (serveTransportState inst s o m a rel cHat v) +
            inst.tau a (inst.cell m) = pendingTransportWork inst s := by
        rw [pendingTransportWork_def, pendingTransportWork_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o),
          ← Finset.add_sum_erase Finset.univ (opPendingTransport inst s) (Finset.mem_univ o)]
        have h_erase :
            ∑ q ∈ Finset.univ.erase o,
              opPendingTransport inst (serveTransportState inst s o m a rel cHat v) q =
              ∑ q ∈ Finset.univ.erase o, opPendingTransport inst s q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          simp [opPendingTransport_def, Finset.ne_of_mem_erase hq]
        have h_at :
            opPendingTransport inst (serveTransportState inst s o m a rel cHat v) o = 0 :=
          opPendingTransport_inTransitServed inst _ o m a rel cHat v z dep emptyEnd arr comp
            (by simp [z, dep, emptyEnd, arr, comp])
        rw [h_erase, h_at, opPendingTransport_inTransitUnserved inst s o m a rel cHat hit]
        ring
      have hte := inst.tauEmpty_nonneg z a
      have hle_arr : s.vehFree v + inst.tau a (inst.cell m) ≤ arr := by
        dsimp [arr, emptyEnd, dep]
        linarith [le_max_left (s.vehFree v) rel]
      rw [hvf_sum]
      linarith
    | realizeArrival o m _ _ _ _ _ _ _ arr comp hit =>
      have hvf : ∀ v, (realizeArrivalState inst s o m arr comp).vehFree v = s.vehFree v :=
        fun v ↦ realizeArrivalState_vehFree inst s o m arr comp v
      simp_rw [hvf]
      refine add_le_add le_rfl ?_
      rw [pendingTransportWork_def, pendingTransportWork_def]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hqo : q = o
      · subst hqo
        rw [opPendingTransport_inTransitServed inst s q m _ _ _ _ _ _ _ _ _ hit,
          opPendingTransport_realized inst _ q m arr comp (by simp)]
      · simp [opPendingTransport_def, hqo]
  · exact le_rfl

/-- **Remark S1** (multi-step): `bVehAggRaw` is nondecreasing along any reachable transition
sequence. -/
theorem bVehAggRaw_mono_of_reachable {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (h1 : IsReachable inst s₁) (h12 : Reachable inst s₁ s₂) :
    bVehAggRaw inst s₁ ≤ bVehAggRaw inst s₂ := by
  refine Reachable.ind (motive := fun s₂ _ ↦ bVehAggRaw inst s₁ ≤ bVehAggRaw inst s₂) le_rfl
    (fun hab hbc ih ↦ ih.trans (bVehAggRaw_mono_of_step
      (stateInvariant_of_reachable inst (h1.trans hab)) hbc)) h12

/-! ### Corollary 2 & Supplement Section XIV: Root admissibility over `ℱ(s_0)` -/

/-- At the root state `s_0`, `B_chain(s_0) ≤ C_max(\pi)` for every disjunctive schedule
`\pi ∈ \mathcal{F}(s_0)`. -/
theorem bChain_root_le_makespan {inst : JobShopInstance} {π : Schedule inst}
    (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    bChain inst (rootState inst) ≤ makespan inst π := by
  rw [bChain_def, Finset.sup'_le_iff]
  intro o _
  have hle := chainFloor_le_completion_of_disjunctive (stateInvariant_root inst) hπ
    (fun q _ _ _ _ hit ↦ by simp at hit) o
  exact hle.trans (completion_le_makespan_of_disjunctive hπ o)

/-- At the root state `s_0`, under type-pure eligibility, `B_mch(s_0) ≤ C_max(\pi)` for every
disjunctive schedule `\pi ∈ \mathcal{F}(s_0)`. -/
theorem bMch_root_le_makespan {inst : JobShopInstance} (hpure : IsTypePure inst)
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    bMch inst (rootState inst) ≤ makespan inst π := by
  have hπ' := hπ
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
  rcases hπ' with ⟨_, hstart, _⟩
  refine bMch_le_makespan_of_bound hpure hπ
    (fun m ↦ by simp [makespan_nonneg_of_disjunctive hπ])
    (fun o m _ _ ↦ by simp [hstart o])

/-- At the root state `s_0`, `B_veh(s_0) ≤ C_max(\pi)` for every disjunctive schedule
`\pi ∈ \mathcal{F}(s_0)`. -/
theorem bVeh_root_le_makespan {inst : JobShopInstance} {π : Schedule inst}
    (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    bVeh inst (rootState inst) ≤ makespan inst π := by
  refine (bVeh_le_bVehAgg inst (rootState inst)).trans ?_
  exact bVehAgg_le_makespan_of_bound (stateInvariant_root inst) hπ
    (fun v ↦ by simp [makespan_nonneg_of_disjunctive hπ])

/-- **Corollary 2** (root admissibility over `\mathcal{F}(s_0)`): At the root state `s_0`, the
composite bound `boltBoundWith \chi_m \chi_v` bounds `C_max(\pi)` for every `\pi ∈ \mathcal{F}(s_0)`
(assuming `IsTypePure inst` when `\chi_m = true`). -/
theorem boltBoundWith_root_le_makespan (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst) {π : Schedule inst}
    (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    boltBoundWith χm χv inst (rootState inst) ≤ makespan inst π := by
  have hC := makespan_nonneg_of_disjunctive hπ
  rw [boltBoundWith_def, max_le_iff, max_le_iff]
  refine ⟨bChain_root_le_makespan hπ, ?_, ?_⟩
  · cases χm with
    | false => simpa using hC
    | true => simpa using bMch_root_le_makespan (hpure rfl) hπ
  · by_cases hv : χv ∧ 0 < inst.numVehicles
    · simp only [hv]
      exact bVeh_root_le_makespan hπ
    · simp only [hv]
      exact hC

/-- **Supplement Section XIV** (root lead-in / lead-out refinement): At the root state `s_0`,
`h + W_tr(s_0) / |V| + t ≤ C_max(\pi)` for every disjunctive schedule `\pi ∈ \mathcal{F}(s_0)`. -/
theorem rootRefinedVehBound_le_makespan {inst : JobShopInstance} {π : Schedule inst}
    (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    rootRefinedVehBound inst ≤ makespan inst π := by
  classical
  rw [rootRefinedVehBound_def]
  split_ifs with hcond
  · rcases hcond with ⟨hv_pos, hM⟩
    have hπ' := hπ
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
    rcases hπ' with ⟨helig, _, _, hprec, _, hveh_disj, hveh_iff, hveh_valid, _⟩
    let C := makespan inst π
    have hmand_props : ∀ o ∈ mandatoryOps inst,
        (∃ v : Fin inst.numVehicles, o ∈ π.vehSeq v) ∧
        leadInRoot inst hM ≤ π.depart o ∧
        minTravel inst o ≤ arrival inst π o - π.depart o ∧
        arrival inst π o + leadOutRoot inst hM ≤ C := by
      intro o ho
      rw [mem_mandatoryOps_iff] at ho
      obtain ⟨p, hp⟩ := exists_pred_of_isMandatoryMove inst ho
      have hdiff := cell_ne_of_isMandatoryMove inst ho hp (helig p) (helig o)
      have hneed : needsTransport inst π o = true := by
        simp only [needsTransport_def, hp]; exact decide_eq_true hdiff
      obtain ⟨v, hv_mem⟩ := (hveh_iff o).mpr hneed
      obtain ⟨hdep_ge, harr_le⟩ := (hprec o p hp).2 hdiff
      have hp_floor : chainFloor inst (rootState inst) p ≤ completion inst π p :=
        chainFloor_le_completion_of_disjunctive (stateInvariant_root inst) hπ
          (fun q _ _ _ _ hit ↦ by simp at hit) p
      have hready : moveReadyRoot inst o ≤ π.depart o := by
        rw [moveReadyRoot_def, hp]
        linarith
      have hleadIn : leadInRoot inst hM ≤ π.depart o := by
        rw [leadInRoot_def]
        exact (Finset.inf'_le (moveReadyRoot inst)
          (mem_mandatoryOps_iff inst o |>.mpr ho)).trans hready
      have htr : minTravel inst o ≤ arrival inst π o - π.depart o := by
        simp only [arrival_def, pickupCell_def, hp]
        have htl := minTravel_le inst hp (helig p) (helig o)
        linarith
      have hleadOut : leadOutRoot inst hM ≤ minProc inst o := by
        rw [leadOutRoot_def]
        exact Finset.inf'_le (minProc inst) (mem_mandatoryOps_iff inst o |>.mpr ho)
      have hproc := minProc_le inst o (helig o)
      have hcomp := completion_le_makespan_of_disjunctive hπ o
      rw [completion_def inst π o] at hcomp
      refine ⟨⟨v, hv_mem⟩, hleadIn, htr, ?_⟩
      linarith
    let M_v : Fin inst.numVehicles → Finset (OpId inst) := fun v ↦
      (π.vehSeq v).toFinset.filter (fun o ↦ o ∈ mandatoryOps inst)
    let L_v : Fin inst.numVehicles → ℝ := fun v ↦
      ∑ o ∈ M_v v, (arrival inst π o - π.depart o)
    have hwork_le :
        pendingTransportWork inst (rootState inst) ≤ ∑ v : Fin inst.numVehicles, L_v v := by
      rw [pendingTransportWork_def]
      have hsum_m :
          ∑ o : OpId inst, opPendingTransport inst (rootState inst) o =
            ∑ o ∈ mandatoryOps inst, minTravel inst o := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o ↦ IsMandatoryMove inst o)]
        have hz : ∑ o ∈ Finset.univ.filter (fun o ↦ ¬ IsMandatoryMove inst o),
            opPendingTransport inst (rootState inst) o = 0 := by
          apply Finset.sum_eq_zero
          intro o ho
          rw [Finset.mem_filter] at ho
          have hnot_lt : ¬ 0 < minTravel inst o := (isMandatoryMove_iff inst o).not.mp ho.2
          rw [opPendingTransport_uncommitted inst (rootState inst) o (rootState_opStatus _ _)]
          linarith [minTravel_nonneg inst o, not_lt.mp hnot_lt]
        rw [hz, add_zero]
        refine Finset.sum_congr (by ext x; simp [mem_mandatoryOps_iff]) fun o _ ↦ ?_
        exact opPendingTransport_uncommitted inst (rootState inst) o (rootState_opStatus _ _)
      rw [hsum_m]
      have hdisj_M :
          ((Finset.univ : Finset (Fin inst.numVehicles)) :
            Set (Fin inst.numVehicles)).PairwiseDisjoint M_v := by
        intro v₁ _ v₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho₁ ho₂
        rw [Finset.mem_filter, List.mem_toFinset] at ho₁ ho₂
        exact List.disjoint_left.mp (hveh_disj v₁ v₂ hne) ho₁.1 ho₂.1
      rw [← Finset.sum_biUnion hdisj_M]
      have hsub_M : mandatoryOps inst ⊆ Finset.univ.biUnion M_v := by
        intro o ho
        obtain ⟨⟨v, hv_mem⟩, _, _, _⟩ := hmand_props o ho
        rw [Finset.mem_biUnion]
        exact ⟨v, Finset.mem_univ v,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_mem, ho⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_M
        (fun o _ _ ↦ minTravel_nonneg inst o)).trans ?_
      · refine Finset.sum_le_sum fun o ho ↦ ?_
        rw [Finset.mem_biUnion] at ho
        obtain ⟨v, _, ho_v⟩ := ho
        rw [Finset.mem_filter] at ho_v
        exact (hmand_props o ho_v.2).2.2.1
    obtain ⟨vStar, _, hvStar_max⟩ :=
      Finset.univ.exists_max_image L_v ⟨⟨0, hv_pos⟩, Finset.mem_univ _⟩
    have hV_pos : (0 : ℝ) < (inst.numVehicles : ℝ) := Nat.cast_pos.mpr hv_pos
    have hdiv_le :
        pendingTransportWork inst (rootState inst) / (inst.numVehicles : ℝ) ≤ L_v vStar := by
      rw [div_le_iff₀ hV_pos]
      have hsum_le : ∑ v : Fin inst.numVehicles, L_v v ≤ ∑ _v : Fin inst.numVehicles, L_v vStar :=
        Finset.sum_le_sum fun v _ ↦ hvStar_max v (Finset.mem_univ v)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
        hwork_le.trans hsum_le
    obtain ⟨o₀, ho₀⟩ := hM
    have hw_pos : 0 < pendingTransportWork inst (rootState inst) := by
      rw [pendingTransportWork_def]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun o _ ↦ opPendingTransport_nonneg inst (rootState inst) o) (Finset.mem_univ o₀))
      rw [opPendingTransport_uncommitted inst (rootState inst) o₀ (rootState_opStatus _ _)]
      exact (isMandatoryMove_iff inst o₀).mp ((mem_mandatoryOps_iff inst o₀).mp ho₀)
    have hLv_pos : 0 < L_v vStar := (div_pos hw_pos hV_pos).trans_le hdiv_le
    have hMv_ne : (M_v vStar).Nonempty := by
      by_contra hemp
      dsimp [L_v] at hLv_pos
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hLv_pos
      simp at hLv_pos
    obtain ⟨oFirst, hoFirst, hmin_dep⟩ := (M_v vStar).exists_min_image π.depart hMv_ne
    obtain ⟨oLast, hoLast, hmax_arr⟩ := (M_v vStar).exists_max_image (arrival inst π) hMv_ne
    have hfirst_le_last : π.depart oFirst ≤ arrival inst π oLast := by
      rw [Finset.mem_filter, List.mem_toFinset] at hoFirst hoLast
      rcases isVehSeqValid_le_end_of_mem (hveh_valid vStar) hoFirst.1 hoLast.1 with h12 | h21
      · exact h12
      · have h1 := hmin_dep oLast (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hoLast.1, hoLast.2⟩)
        have h2 := hmax_arr oFirst
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hoFirst.1, hoFirst.2⟩)
        linarith
    have hpack_v : L_v vStar ≤ arrival inst π oLast - π.depart oFirst := by
      refine sum_sub_le_of_pairwiseDisjoint_Ico (M_v vStar) π.depart (arrival inst π) ?_ ?_
        (π.depart oFirst) (arrival inst π oLast) hfirst_le_last ?_
      · intro o _
        rw [arrival_def]
        linarith [inst.tau_nonneg (pickupCell inst π o) (inst.cell (π.machine o))]
      · intro o₁ ho₁ o₂ ho₂ hne
        rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at ho₁ ho₂
        exact isVehSeqValid_pairwise_Ico_disjoint (hveh_valid vStar) ho₁.1 ho₂.1 hne
      · intro o ho
        exact ⟨hmin_dep o ho, hmax_arr o ho⟩
    have hleadIn_first := (hmand_props oFirst (Finset.mem_filter.mp hoFirst).2).2.1
    have hleadOut_last := (hmand_props oLast (Finset.mem_filter.mp hoLast).2).2.2.2
    linarith
  · exact makespan_nonneg_of_disjunctive hπ

end Papers.arxiv_2610_22433
