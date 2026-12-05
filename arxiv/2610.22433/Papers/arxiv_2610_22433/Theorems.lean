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

public import Papers.arxiv_2610_22433.Admissibility
public import Papers.arxiv_2610_22433.ControlVariate

import PaperLib.Order.Interval.Subdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Corollaries of BOLT

Formalizes Proposition 1 (`proposition_components`), Theorem 1(a)–(c)
(`boltBoundWith_admissible`, `boltBoundWith_tight_terminal`, `telescoping_stepReward`,
`telescoping_boltStepReward`, `argmax_return_iff_argmin_makespan`), Corollary 1
(`boltActionPrice_admissible`), Corollary 2 (`boltBoundWith_root_le_sInf_disjunctive`,
`sInf_disjunctive_le_sInf_constructive`, `relativeGap_certificate`), Remark S4 (potential shaping
form), Remark S5 (degenerate `\tau \equiv 0` reduction), and the BOLT specialization of the
bound-counterfactual baseline (`bcb_bolt_unbiased_policy_gradient`).

## Main declarations

- `Papers.arxiv_2610_22433.proposition_components` (Proposition 1).
- `Papers.arxiv_2610_22433.boltBoundWith_admissible`,
  `Papers.arxiv_2610_22433.boltBound_admissible` (Theorem 1(a)).
- `Papers.arxiv_2610_22433.boltBoundWith_tight_terminal`,
  `Papers.arxiv_2610_22433.boltBound_tight_terminal` (Theorem 1(b)).
- `Papers.arxiv_2610_22433.telescoping_stepReward`,
  `Papers.arxiv_2610_22433.telescoping_boltStepReward`,
  `Papers.arxiv_2610_22433.argmax_return_iff_argmin_makespan` (Theorem 1(c)).
- `Papers.arxiv_2610_22433.potential_shaping_identity`,
  `Papers.arxiv_2610_22433.terminal_potential_eq_neg_scaled_makespan` (Remark S4).
- `Papers.arxiv_2610_22433.boltActionPrice_admissible`,
  `Papers.arxiv_2610_22433.boltActionPrice_zero_le_makespan` (Corollary 1).
- `Papers.arxiv_2610_22433.boltBoundWith_root_le_sInf_disjunctive`,
  `Papers.arxiv_2610_22433.sInf_disjunctive_le_sInf_constructive`,
  `Papers.arxiv_2610_22433.relativeGap_certificate` (Corollary 2).
- `Papers.arxiv_2610_22433.zeroTravel_reduction` (Remark S5).
- `Papers.arxiv_2610_22433.bcb_bolt_unbiased_policy_gradient` (Section 5.4 / Section XIII).

## Source correspondence

- `theory.tex`,
  `method.tex`,
  `supplementary.pdf` (Sections XI, XII, XIII).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Proposition 1: Component admissibility -/

/-- **Proposition 1**: At every reachable state `s` and every
constructive completion `sT ∈ \mathcal{C}(s)` with induced schedule
`\pi = \mathrm{toSchedule}(s_T)`, `B_chain(s)`, `B_mch(s)` (under `IsTypePure inst`), and
`B_veh(s)` each lower-bound `C_max(\pi)`, and every realized operation satisfies
`c(o) = \gamma_\pi(o)`. -/
theorem proposition_components {inst : JobShopInstance} {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (hsT : sT ∈ ConstructiveClass inst s) :
    bChain inst s ≤ makespan inst (toSchedule inst sT) ∧
    (IsTypePure inst → bMch inst s ≤ makespan inst (toSchedule inst sT)) ∧
    bVeh inst s ≤ makespan inst (toSchedule inst sT) ∧
    (∀ o m st comp, s.opStatus o = .realized m st comp →
      chainFloor inst s o = completion inst (toSchedule inst sT) o) := by
  rw [mem_constructiveClass_iff] at hsT
  refine ⟨bChain_le_makespan hreach hsT.1 hsT.2,
    fun hpure ↦ bMch_le_makespan hpure hreach hsT.1 hsT.2,
    bVeh_le_makespan hreach hsT.1 hsT.2,
    fun o m st comp hreal ↦ chainFloor_eq_completion_of_realized hreach hsT.1 hsT.2 hreal⟩

/-! ### Theorem 1: Admissibility, tightness, and objective faithfulness -/

/-- **Theorem 1(a)** (`\label{thm:main}`, admissibility): For any component selectors
`\chi_m, \chi_v \in \{\mathrm{false}, \mathrm{true}\}` (assuming `IsTypePure inst` when
`\chi_m = \mathrm{true}`), every reachable state `s`, and every `sT ∈ \mathcal{C}(s)`,
`B(s) ≤ C_max(\pi)`. -/
theorem boltBoundWith_admissible (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst) {s sT : ScheduleState inst}
    (hreach : IsReachable inst s) (hsT : sT ∈ ConstructiveClass inst s) :
    boltBoundWith χm χv inst s ≤ makespan inst (toSchedule inst sT) := by
  rw [mem_constructiveClass_iff] at hsT
  have hπ := toSchedule_isDisjunctive hreach hsT.1 hsT.2
  have hC : 0 ≤ makespan inst (toSchedule inst sT) := by
    have hπ' := hπ
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ'
    let o := lastOpOfJob inst ⟨0, inst.numJobs_pos⟩
    have h1 := hπ'.2.1 o
    have h2 := (inst.proc_pos o.job o.idx ((toSchedule inst sT).machine o) (hπ'.1 o)).le
    have h3 := completion_last_le_makespan inst (toSchedule inst sT) ⟨0, inst.numJobs_pos⟩
    rw [completion_def] at h3
    linarith
  rw [boltBoundWith_def, max_le_iff, max_le_iff]
  refine ⟨bChain_le_makespan hreach hsT.1 hsT.2, ?_, ?_⟩
  · cases χm with
    | false => simpa using hC
    | true => simpa using bMch_le_makespan (hpure rfl) hreach hsT.1 hsT.2
  · by_cases hv : χv ∧ 0 < inst.numVehicles
    · simp only [hv]
      exact bVeh_le_makespan hreach hsT.1 hsT.2
    · simp only [hv]
      exact hC

/-- **Theorem 1(a)** (headline `\chi_m = \chi_v = \mathrm{true}` form): Under type-pure
eligibility, `boltBound inst s ≤ C_max(\pi)` for every reachable `s` and `sT ∈ \mathcal{C}(s)`. -/
theorem boltBound_admissible {inst : JobShopInstance} (hpure : IsTypePure inst)
    {s sT : ScheduleState inst} (hreach : IsReachable inst s)
    (hsT : sT ∈ ConstructiveClass inst s) :
    boltBound inst s ≤ makespan inst (toSchedule inst sT) := by
  rw [boltBound_def]
  exact boltBoundWith_admissible true true (fun _ ↦ hpure) hreach hsT

/-- **Theorem 1(b)** (`\label{thm:main}`, terminal tightness): At every reachable terminal state
`s_T`, `B(s_T) = C_max(s_T)`, the realized makespan. -/
theorem boltBoundWith_tight_terminal (χm χv : Bool) {inst : JobShopInstance}
    {sT : ScheduleState inst} (hreach : IsReachable inst sT) (hterm : IsTerminal inst sT) :
    boltBoundWith χm χv inst sT = stateMakespan inst sT := by
  have hterm' := (isTerminal_iff inst sT).mp hterm
  have hreach' := (isReachable_iff inst sT).mp hreach
  have hchain_eq : bChain inst sT = stateMakespan inst sT := by
    rw [bChain_def, stateMakespan_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro o _
      obtain ⟨m, st, comp, ho⟩ := hterm' o
      rw [chainFloor_realized inst sT o m st comp ho,
        ← stateCompletion_realized inst sT o m st comp ho, ← stateMakespan_def]
      have hinv := stateInvariant_of_reachable inst hreach
      have hmono : ∀ (d : ℕ) (hd : o.idx.val + d < inst.numOps o.job),
          stateCompletion inst sT o ≤ stateCompletion inst sT ⟨o.job, ⟨o.idx.val + d, hd⟩⟩ := by
        intro d
        induction d with
        | zero => intro hd; exact le_rfl
        | succ k ih =>
          intro hd
          have hk : o.idx.val + k < inst.numOps o.job := Nat.lt_of_succ_lt hd
          let p' : OpId inst := ⟨o.job, ⟨o.idx.val + k, hk⟩⟩
          let q' : OpId inst := ⟨o.job, ⟨o.idx.val + k + 1, hd⟩⟩
          obtain ⟨mp, stp, compp, hp⟩ := hterm' p'
          obtain ⟨mq, stq, compq, hq⟩ := hterm' q'
          have hq_inv := hinv.op_inv ⟨o.job, ⟨o.idx.val + k + 1, hd⟩⟩
          rw [hq, predOp?_succ] at hq_inv
          rcases hq_inv.2.2.2.2.2 with ⟨mP', stP', compP', hp', hsame_le, hdiff_le⟩
          rw [hp, OpStatus.realized.injEq] at hp'
          rcases hp' with ⟨rfl, rfl, rfl⟩
          have hlag := inst.lag_nonneg p'.job p'.idx
          have hproc := inst.proc_pos q'.job q'.idx mq hq_inv.1
          have hstep_le : compp ≤ compq := by
            by_cases hc : inst.cell mp = inst.cell mq
            · have := hsame_le hc; linarith [hq_inv.2.2.1]
            · have := hdiff_le hc
              have hτ := inst.tau_nonneg (inst.cell mp) (inst.cell mq)
              linarith [hq_inv.2.2.1]
          refine (ih hk).trans ?_
          change stateCompletion inst sT p' ≤ stateCompletion inst sT q'
          rw [stateCompletion_realized inst sT p' mp stp compp hp,
            stateCompletion_realized inst sT q' mq stq compq hq]
          exact hstep_le
      have hlast_idx : o.idx.val + (inst.numOps o.job - 1 - o.idx.val) = inst.numOps o.job - 1 := by
        have := o.idx.isLt; omega
      have hlast_lt : o.idx.val + (inst.numOps o.job - 1 - o.idx.val) < inst.numOps o.job := by
        have := inst.numOps_pos o.job; omega
      have hle_last :
          stateCompletion inst sT o ≤ stateCompletion inst sT (lastOpOfJob inst o.job) := by
        have h1 := hmono (inst.numOps o.job - 1 - o.idx.val) hlast_lt
        have heq :
            (⟨o.job, ⟨o.idx.val + (inst.numOps o.job - 1 - o.idx.val), hlast_lt⟩⟩ : OpId inst) =
            lastOpOfJob inst o.job := by
          rw [lastOpOfJob_def]
          simp [hlast_idx]
        rwa [heq] at h1
      exact hle_last.trans (stateCompletion_last_le_stateMakespan inst sT o.job)
    · rw [Finset.sup'_le_iff]
      intro i _
      let o := lastOpOfJob inst i
      obtain ⟨m, st, comp, ho⟩ := hterm' o
      rw [stateCompletion_realized inst sT o m st comp ho,
        ← chainFloor_realized inst sT o m st comp ho, ← bChain_def]
      exact chainFloor_le_bChain inst sT o
  have hmch_le : bMch inst sT ≤ stateMakespan inst sT :=
    bMch_terminal_le_stateMakespan hreach hterm
  have hveh_eq : bVeh inst sT = 0 := bVeh_terminal inst hterm
  have hC_nn : 0 ≤ stateMakespan inst sT := by
    rw [← toSchedule_makespan_eq hreach hterm]
    have hπ := toSchedule_isDisjunctive (isReachable_root inst) hreach' hterm
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
    let o := lastOpOfJob inst ⟨0, inst.numJobs_pos⟩
    have h1 := hπ.2.1 o
    have h2 := (inst.proc_pos o.job o.idx ((toSchedule inst sT).machine o) (hπ.1 o)).le
    have h3 := completion_last_le_makespan inst (toSchedule inst sT) ⟨0, inst.numJobs_pos⟩
    rw [completion_def] at h3
    linarith
  rw [boltBoundWith_def, hchain_eq, hveh_eq]
  apply le_antisymm
  · rw [max_le_iff, max_le_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  · exact le_max_left _ _

/-- **Theorem 1(b)** (headline `\chi_m = \chi_v = \mathrm{true}` form): At every reachable
terminal state `s_T`, `boltBound inst sT = stateMakespan inst s_T`. -/
theorem boltBound_tight_terminal {inst : JobShopInstance} {sT : ScheduleState inst}
    (hreach : IsReachable inst sT) (hterm : IsTerminal inst sT) :
    boltBound inst sT = stateMakespan inst sT := by
  rw [boltBound_def]
  exact boltBoundWith_tight_terminal true true hreach hterm

/-- **Theorem 1(c)** (reward telescoping): For any trajectory
`s : Fin (T + 1) → ScheduleState inst`, potential `B`, and scale `\kappa`,
`\sum_{t=0}^{T-1} (B(s_t) - B(s_{t+1})) \kappa = (B(s_0) - B(s_T)) \kappa`. -/
theorem telescoping_stepReward {inst : JobShopInstance} (B : ScheduleState inst → ℝ) (κ : ℝ)
    (T : ℕ) (s : Fin (T + 1) → ScheduleState inst) :
    ∑ t : Fin T, stepReward B κ (s t.castSucc) (s t.succ) =
      (B (s 0) - B (s (Fin.last T))) * κ := by
  simp_rw [stepReward_def]
  rw [← Finset.sum_mul]
  have hsub : ∑ t : Fin T, (B (s t.succ) - B (s t.castSucc)) =
      B (s (Fin.last T)) - B (s 0) :=
    Order.sum_sub_apply_succ_castSucc B s
  have hneg : ∑ t : Fin T, (B (s t.castSucc) - B (s t.succ)) =
      - ∑ t : Fin T, (B (s t.succ) - B (s t.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hneg, hsub]
  ring

/-- **Theorem 1(c)** (undiscounted return identity along any terminal rollout from `s_0`):
`\sum_{t=0}^{T-1} r_t = (B(s_0) - C_max(s_T)) \kappa`. -/
theorem telescoping_boltStepReward (χm χv : Bool) {inst : JobShopInstance} (ε : ℝ)
    (T : ℕ) (s : Fin (T + 1) → ScheduleState inst)
    (h0 : s 0 = rootState inst)
    (hreachT : IsReachable inst (s (Fin.last T)))
    (htermT : IsTerminal inst (s (Fin.last T))) :
    ∑ t : Fin T,
        stepReward (boltBoundWith χm χv inst) (rewardScale inst ε) (s t.castSucc) (s t.succ) =
      (boltBoundWith χm χv inst (rootState inst) - stateMakespan inst (s (Fin.last T))) *
        rewardScale inst ε := by
  rw [telescoping_stepReward, h0, boltBoundWith_tight_terminal χm χv hreachT htermT]

/-- **Theorem 1(c)** (objective faithfulness): For any `\varepsilon > 0`, maximizing the
undiscounted return `(B(s_0) - C_max) \kappa` over terminal makespans `C_max` is equivalent to
minimizing `C_max`. -/
theorem argmax_return_iff_argmin_makespan (χm χv : Bool) {inst : JobShopInstance}
    {ε : ℝ} (hε : 0 < ε) (C₁ C₂ : ℝ) :
    (boltBoundWith χm χv inst (rootState inst) - C₁) * rewardScale inst ε ≤
      (boltBoundWith χm χv inst (rootState inst) - C₂) * rewardScale inst ε ↔
      C₂ ≤ C₁ := by
  have hκ : 0 < rewardScale inst ε := rewardScale_pos inst hε
  rw [mul_le_mul_iff_left₀ hκ]
  constructor <;> intro h <;> linarith

/-! ### Remark S4: Potential-based shaping representation -/

/-- **Remark S4**: With potential `\Phi(s) = -\kappa B(s)` and discount factor `\gamma = 1`, the
bound-difference reward equals `1 \cdot \Phi(s') - \Phi(s)`. -/
theorem potential_shaping_identity {inst : JobShopInstance} (B : ScheduleState inst → ℝ)
    (κ : ℝ) (s s' : ScheduleState inst) :
    (1 : ℝ) * (-κ * B s') - (-κ * B s) = stepReward B κ s s' := by
  rw [stepReward_def]
  ring

/-- **Remark S4** (terminal boundary value): At a reachable terminal state `s_T`, the potential
`\Phi(s_T) = -\kappa B(s_T)` equals `-\kappa C_max(s_T)` rather than `0`. -/
theorem terminal_potential_eq_neg_scaled_makespan (χm χv : Bool) {inst : JobShopInstance}
    (κ : ℝ) {sT : ScheduleState inst}
    (hreach : IsReachable inst sT) (hterm : IsTerminal inst sT) :
    -κ * boltBoundWith χm χv inst sT = -κ * stateMakespan inst sT := by
  rw [boltBoundWith_tight_terminal χm χv hreach hterm]

/-! ### Corollary 1: Certified candidate action prices -/

/-- **Corollary 1**: For every reachable state `s`, every feasible action
`a`, and every constructive completion `sT ∈ \mathcal{C}(s \cdot a)` beginning with `a`,
`B(s) + \Delta(s, a) ≤ C_max(\pi)` where `\Delta(s, a) = \max(B(s \cdot a) - B(s), 0)`. -/
theorem boltActionPrice_admissible (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst) {s : ScheduleState inst}
    (hreach : IsReachable inst s) {a : Action inst} (hfeas : IsFeasibleAction inst s a)
    {sT : ScheduleState inst} (hsT : sT ∈ ConstructiveClass inst (applyAction inst s a)) :
    boltBoundWith χm χv inst s + boltActionPrice χm χv inst s a ≤
      makespan inst (toSchedule inst sT) := by
  have hstep : Step inst s (applyAction inst s a) := applyAction_step hfeas
  have hreach' : IsReachable inst (applyAction inst s a) := hreach.step hstep
  have hsT_s : sT ∈ ConstructiveClass inst s := constructiveClass_mono_of_step inst hsT hstep
  rw [boltBoundWith_add_actionPrice, max_le_iff]
  exact ⟨boltBoundWith_admissible χm χv hpure hreach' hsT,
    boltBoundWith_admissible χm χv hpure hreach hsT_s⟩

/-- **Corollary 1** (zero-price certification): When `\Delta(s, a) = 0`, `B(s)` itself remains an
admissible lower bound on every completion beginning with `a`. -/
theorem boltActionPrice_zero_le_makespan (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst) {s : ScheduleState inst}
    (hreach : IsReachable inst s) {a : Action inst} (hfeas : IsFeasibleAction inst s a)
    {sT : ScheduleState inst} (hsT : sT ∈ ConstructiveClass inst (applyAction inst s a))
    (hzero : boltActionPrice χm χv inst s a = 0) :
    boltBoundWith χm χv inst s ≤ makespan inst (toSchedule inst sT) := by
  have h := boltActionPrice_admissible χm χv hpure hreach hfeas hsT
  rw [hzero, add_zero] at h
  exact h

/-! ### Corollary 2: Root lower bound on the true optimum and quality certificate -/

/-- **Corollary 2** (`\label{cor:root}`, root bound on `\mathrm{opt}_{\mathcal{F}}(s_0)`):
Whenever `\mathcal{F}(s_0)` is nonempty (e.g., whenever `0 < |V|`),
`B(s_0) ≤ \inf_{\pi \in \mathcal{F}(s_0)} C_max(\pi)`. -/
theorem boltBoundWith_root_le_sInf_disjunctive (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst)
    (hne : (DisjunctiveClass inst (rootState inst)).Nonempty) :
    boltBoundWith χm χv inst (rootState inst) ≤
      sInf (makespan inst '' DisjunctiveClass inst (rootState inst)) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact boltBoundWith_root_le_makespan χm χv hpure hπ

/-- **Corollary 2** (`\mathrm{opt}_{\mathcal{F}}(s_0) \le \mathrm{opt}_{\mathcal{C}}(s_0)`):
Because `\mathcal{C}(s_0)` embeds into `\mathcal{F}(s_0)` with identical makespan, the relaxed
CP-SAT infimum is at most the constructive infimum. -/
theorem sInf_disjunctive_le_sInf_constructive {inst : JobShopInstance}
    (hne : (ConstructiveClass inst (rootState inst)).Nonempty) :
    sInf (makespan inst '' DisjunctiveClass inst (rootState inst)) ≤
      sInf ((fun sT ↦ stateMakespan inst sT) '' ConstructiveClass inst (rootState inst)) := by
  have hbdd : BddBelow (makespan inst '' DisjunctiveClass inst (rootState inst)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
    let o := lastOpOfJob inst ⟨0, inst.numJobs_pos⟩
    have h1 := hπ.2.1 o
    have h2 := (inst.proc_pos o.job o.idx (π.machine o) (hπ.1 o)).le
    have h3 := completion_last_le_makespan inst π ⟨0, inst.numJobs_pos⟩
    rw [completion_def] at h3
    linarith
  refine csInf_le_csInf hbdd (hne.image _) ?_
  rintro _ ⟨sT, hsT, rfl⟩
  rw [mem_constructiveClass_iff] at hsT
  have hrT : IsReachable inst sT := (isReachable_iff inst sT).mpr hsT.1
  refine ⟨toSchedule inst sT,
    toSchedule_isDisjunctive (isReachable_root inst) hsT.1 hsT.2,
    toSchedule_makespan_eq hrT hsT.2⟩

/-- **Corollary 2** (solver-free optimality gap certificate): For any disjunctive schedule
`\pi \in \mathcal{F}(s_0)` of makespan `C = C_max(\pi)`, the certificate
`(C - B(s_0)) / B(s_0)` is nonnegative and upper-bounds
`(C - \mathrm{opt}_{\mathcal{F}}(s_0)) / B(s_0)`. -/
theorem relativeGap_certificate (χm χv : Bool) {inst : JobShopInstance}
    (hpure : χm = true → IsTypePure inst)
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst (rootState inst)) :
    0 ≤ relativeGap χm χv inst (makespan inst π) ∧
    makespan inst π - sInf (makespan inst '' DisjunctiveClass inst (rootState inst)) ≤
      relativeGap χm χv inst (makespan inst π) * boltBoundWith χm χv inst (rootState inst) := by
  have hB_pos : 0 < boltBoundWith χm χv inst (rootState inst) := boltBoundWith_root_pos χm χv inst
  have hB_le : boltBoundWith χm χv inst (rootState inst) ≤ makespan inst π :=
    boltBoundWith_root_le_makespan χm χv hpure hπ
  have hB_inf : boltBoundWith χm χv inst (rootState inst) ≤
      sInf (makespan inst '' DisjunctiveClass inst (rootState inst)) :=
    boltBoundWith_root_le_sInf_disjunctive χm χv hpure ⟨π, hπ⟩
  rw [relativeGap_def, div_mul_cancel₀ _ hB_pos.ne']
  refine ⟨div_nonneg (by linarith) hB_pos.le, by linarith⟩

/-! ### Remark S5: Degenerate zero-travel reduction -/

/-- **Remark S5**: When `\tau(a, b) = 0` for all cell pairs `(a, b)`, every static travel envelope
`\delta_{\min}(o)` vanishes, `W_tr(s) = 0`, `B_veh(s) = 0`, and the composite bound reduces to
`\max(B_chain(s), B_mch(s))`. -/
theorem zeroTravel_reduction {inst : JobShopInstance}
    (hzero : ∀ a b, inst.tau a b = 0) {s : ScheduleState inst}
    (hinv : StateInvariant inst s) :
    (∀ o : OpId inst, minTravel inst o = 0) ∧
    pendingTransportWork inst s = 0 ∧
    bVeh inst s = 0 ∧
    boltBound inst s = max (bChain inst s) (bMch inst s) := by
  have hmt : ∀ o : OpId inst, minTravel inst o = 0 := by
    intro o
    have h0 := minTravel_nonneg inst o
    rw [minTravel_def] at h0 ⊢
    cases hp : predOp? inst o with
    | none => rfl
    | some p =>
      rw [hp] at h0
      have hle : ((inst.elig p.job p.idx) ×ˢ (inst.elig o.job o.idx)).inf'
          ((inst.elig_nonempty p.job p.idx).product (inst.elig_nonempty o.job o.idx))
          (fun mm ↦ inst.tau (inst.cell mm.1) (inst.cell mm.2)) ≤ 0 := by
        obtain ⟨m₁, hm₁⟩ := inst.elig_nonempty p.job p.idx
        obtain ⟨m₂, hm₂⟩ := inst.elig_nonempty o.job o.idx
        have h1 := Finset.inf'_le
          (f := fun mm : Fin inst.numMachines × Fin inst.numMachines ↦
            inst.tau (inst.cell mm.1) (inst.cell mm.2))
          (Finset.mem_product.mpr ⟨hm₁, hm₂⟩ :
            (m₁, m₂) ∈ inst.elig p.job p.idx ×ˢ inst.elig o.job o.idx)
        rw [hzero] at h1
        exact h1
      linarith
  have hw : pendingTransportWork inst s = 0 := by
    rw [pendingTransportWork_def]
    apply Finset.sum_eq_zero
    intro o _
    cases hs : s.opStatus o with
    | uncommitted => rw [opPendingTransport_uncommitted inst s o hs, hmt o]
    | inTransitUnserved m a rel cHat =>
      rw [opPendingTransport_inTransitUnserved inst s o m a rel cHat hs, hzero]
    | inTransitServed m a rel cHat v z e d ar comp =>
      exact opPendingTransport_inTransitServed inst s o m a rel cHat v z e d ar comp hs
    | realized m st comp =>
      exact opPendingTransport_realized inst s o m st comp hs
  have hbv : bVeh inst s = 0 := bVeh_eq_zero_of_le inst s (le_of_eq hw)
  have hm_nn : 0 ≤ bMch inst s := by
    obtain ⟨g, hg⟩ := eligGroups_nonempty inst
    have hgb : 0 ≤ groupBusy inst s g := by
      rw [groupBusy_def]
      exact Finset.sum_nonneg fun m _ ↦ hinv.mchBusy_nonneg m
    have hgw : 0 ≤ groupWork inst s g := by
      rw [groupWork_def]
      exact Finset.sum_nonneg fun o _ ↦ (minProc_pos inst o).le
    have hdiv : 0 ≤ (groupBusy inst s g + groupWork inst s g) / (g.card : ℝ) :=
      div_nonneg (add_nonneg hgb hgw) (Nat.cast_nonneg _)
    exact hdiv.trans (group_le_bMch inst s hg)
  have hbolt : boltBound inst s = max (bChain inst s) (bMch inst s) := by
    rw [boltBound_eq_max_three, hbv, max_eq_left hm_nn]
  exact ⟨hmt, hw, hbv, hbolt⟩

/-! ### Section 5.4 / Section XIII: BOLT bound-counterfactual baseline unbiasedness -/

open MeasureTheory ProbabilityTheory in
/-- **BOLT Bound-Counterfactual Baseline (`BCB`) Unbiasedness**: instantiating the
bound-counterfactual baseline with `B = boltBoundWith χm χv inst` and `κ = rewardScale inst ε`
leaves the expected policy-gradient estimator strictly unbiased. -/
theorem bcb_bolt_unbiased_policy_gradient (χm χv : Bool) (ε : ℝ) (inst : JobShopInstance)
    {Ω Θ A : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : ℕ) (ℱ : Fin T → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ m)
    (state : Fin T → Ω → ScheduleState inst)
    (passFloor : ScheduleState inst → ℝ)
    (π : Fin T → Θ → Ω → A → ℝ) (θ : Θ) (act : Fin T → Ω → A)
    (adv : Fin T → Ω → ℝ)
    (hrPass : ∀ t, StronglyMeasurable[ℱ t]
      (fun ω ↦ (boltBoundWith χm χv inst (state t ω) - passFloor (state t ω)) *
        rewardScale inst ε))
    (hact : ∀ t, Measurable (act t))
    (hdiff : ∀ t ω a, DifferentiableAt ℝ (fun θ' ↦ π t θ' ω a) θ)
    (hnz : ∀ t ω a, π t θ ω a ≠ 0)
    (hsum : ∀ t ω, ∀ᶠ θ' in nhds θ, ∑ a : A, π t θ' ω a = 1)
    (hscore_meas : ∀ t a, StronglyMeasurable[ℱ t]
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ))
    (hint_score_a : ∀ t a, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) θ) μ)
    (hcond_ind : ∀ t a, (μ[fun ω ↦ if act t ω = a then (1 : ℝ) else 0 | ℱ t]) =ᵐ[μ]
      fun ω ↦ π t θ ω a)
    (hint_score : ∀ t, Integrable
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_adv : ∀ t, Integrable
      (fun ω ↦ adv t ω • fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ)
    (hint_pass : ∀ t, Integrable
      (fun ω ↦ ((boltBoundWith χm χv inst (state t ω) - passFloor (state t ω)) *
        rewardScale inst ε) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ) μ) :
    ∫ ω, ∑ t : Fin T,
        (adv t ω - (boltBoundWith χm χv inst (state t ω) - passFloor (state t ω)) *
          rewardScale inst ε) •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ =
      ∫ ω, ∑ t : Fin T, adv t ω •
        fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ :=
  bcb_unbiased_policy_gradient inst μ T ℱ hℱ state
    (boltBoundWith χm χv inst) passFloor (rewardScale inst ε)
    π θ act adv hrPass hact hdiff hnz hsum hscore_meas hint_score_a hcond_ind hint_score
    hint_adv hint_pass

end Papers.arxiv_2610_22433
