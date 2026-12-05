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

public import Papers.arxiv_2610_22433.Theorems
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Counterexamples

Concrete constructive witnesses and counterexamples verifying that all main theorem hypotheses
are jointly inhabited on non-degenerate FJSP-TL-T instances, and formalizing the paper's four
structural remarks:

- `intended_domain_nonvacuity` & `exNonPureInst_boltBoundWith_admissible`: non-degenerate flexible
  instances (both `IsTypePure` and non-`IsTypePure`), reachable mid-episode and terminal states,
  `TransportTask`, `Schedule`, and joint application of Proposition 1, Theorem 1, Corollary 1,
  and Corollary 2.
- `bcb_bolt_nonvacuous_witness`: joint inhabitation of all hypotheses of
  `bcb_bolt_unbiased_policy_gradient` on `exInst` with a genuinely parameter-dependent softmax
  policy.
- `fleet_bottleneck_gap` (Remark 1 / Remark S2): parametric `K`-job single-vehicle family where
  `B_chain = 2 + \tau` and `B_mch = 1` remain `O(1)` in `K`, while `B_veh = K \tau \le C_max(\pi)`
  grows linearly in `K`.
- `bVeh_nonmonotone_witness` (Remark S1): dispatching a slower vehicle than `\arg\min_v f_v` causes
  `B_veh` to strictly decrease (`2 < 4`) while `bVehAggRaw` remains nondecreasing (`5 \le 5`).
- `mid_episode_nonadmissible_over_disjunctive` (Remark S3): mid-episode state `s` where
  `B(s) \ge 115` exceeds `C_max(\pi) = 105` for a valid disjunctive schedule
  `\pi \in \mathcal{F}(s)` because `\mathcal{F}(s)` permits overlapping an inter-cell move with an
  already-realized machine occupation.

## Main declarations

- `Papers.arxiv_2610_22433.exInst`, `Papers.arxiv_2610_22433.exNonPureInst`,
  `Papers.arxiv_2610_22433.intended_domain_nonvacuity`,
  `Papers.arxiv_2610_22433.exNonPureInst_boltBoundWith_admissible`.
- `Papers.arxiv_2610_22433.bcb_bolt_nonvacuous_witness`.
- `Papers.arxiv_2610_22433.fleetInst`, `Papers.arxiv_2610_22433.fleet_bottleneck_gap`.
- `Papers.arxiv_2610_22433.bVeh_nonmonotone_witness`.
- `Papers.arxiv_2610_22433.mid_episode_nonadmissible_over_disjunctive`.

## Source correspondence

- `theory.tex`,
  `supplementary.pdf` (Section XI Remarks S1–S3, Section XIII).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Non-degenerate flexible FJSP-TL-T instance and joint theorem witnesses -/

/-- A concrete 2-job, 3-machine, 2-cell, 2-vehicle flexible FJSP-TL-T instance with type-pure
eligibility groups `{0, 1}` (cell `0`) and `{2}` (cell `1`), positive machine-free lags (`1`),
and positive inter-cell loaded (`5`) and empty (`2`) travel times. -/
def exInst : JobShopInstance where
  numJobs := 2
  numJobs_pos := by decide
  numOps := fun _ ↦ 2
  numOps_pos := fun _ ↦ by decide
  numMachines := 3
  numCells := 2
  cell := fun m ↦ if m.val < 2 then 0 else 1
  elig := fun _ j ↦ if j.val = 0 then {0, 1} else {2}
  elig_nonempty := fun _ j ↦ by
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  proc := fun _ j m ↦ if j.val = 0 then (if m.val = 0 then 2 else 3) else 4
  proc_pos := fun _ j m _ ↦ by
    split_ifs <;> norm_num
  lag := fun _ _ ↦ 1
  lag_nonneg := fun _ _ ↦ by norm_num
  tau := fun a b ↦ if a = b then 0 else 5
  tau_nonneg := fun a b ↦ by
    split_ifs <;> norm_num
  tau_self := fun a ↦ by simp
  tauEmpty := fun a b ↦ if a = b then 0 else 2
  tauEmpty_nonneg := fun a b ↦ by
    split_ifs <;> norm_num
  numVehicles := 2
  vehInitCell := fun v ↦ if v.val = 0 then 0 else 1

lemma exInst_isTypePure : IsTypePure exInst := by
  rw [isTypePure_def]
  refine ⟨?_, ?_⟩
  · intro i j m₁ hm₁ m₂ hm₂
    rcases j with ⟨_ | _ | k, hj⟩
    · have he0 : exInst.elig i ⟨0, hj⟩ =
          ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      rw [he0, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;> rfl
    · have he1 : exInst.elig i ⟨1, hj⟩ = ({⟨2, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      rw [he1, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂; rfl
    · dsimp [exInst] at hj; omega
  · intro i₁ j₁ i₂ j₂ m hm₁ hm₂
    rcases j₁ with ⟨_ | _ | k₁, hj₁⟩ <;> rcases j₂ with ⟨_ | _ | k₂, hj₂⟩
    · rfl
    · have he0 : exInst.elig i₁ ⟨0, hj₁⟩ =
          ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      have he1 : exInst.elig i₂ ⟨1, hj₂⟩ =
          ({⟨2, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      rw [he0] at hm₁; rw [he1, Finset.mem_singleton] at hm₂; subst hm₂
      rcases Finset.mem_insert.mp hm₁ with h | h
      · cases h
      · cases Finset.mem_singleton.mp h
    · dsimp [exInst] at hj₂; omega
    · have he1 : exInst.elig i₁ ⟨1, hj₁⟩ =
          ({⟨2, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      have he0 : exInst.elig i₂ ⟨0, hj₂⟩ =
          ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin exInst.numMachines)) := rfl
      rw [he1, Finset.mem_singleton] at hm₁; rw [he0] at hm₂; subst hm₁
      rcases Finset.mem_insert.mp hm₂ with h | h
      · cases h
      · cases Finset.mem_singleton.mp h
    · rfl
    · dsimp [exInst] at hj₂; omega
    · dsimp [exInst] at hj₁; omega
    · dsimp [exInst] at hj₁; omega
    · dsimp [exInst] at hj₁; omega

/-- A concrete 2-job, 2-machine instance whose overlapping eligibility sets `{0, 1}` and `{0}`
violate `IsTypePure`, demonstrating that `boltBoundWith false true` remains admissible without
type-purity. -/
def exNonPureInst : JobShopInstance where
  numJobs := 2
  numJobs_pos := by decide
  numOps := fun _ ↦ 1
  numOps_pos := fun _ ↦ by decide
  numMachines := 2
  numCells := 1
  cell := fun _ ↦ 0
  elig := fun i _ ↦ if i.val = 0 then {0, 1} else {0}
  elig_nonempty := fun i _ ↦ by
    by_cases hi : i.val = 0 <;> simp [hi]
  proc := fun _ _ _ ↦ 2
  proc_pos := fun _ _ _ _ ↦ by norm_num
  lag := fun _ _ ↦ 0
  lag_nonneg := fun _ _ ↦ by norm_num
  tau := fun _ _ ↦ 0
  tau_nonneg := fun _ _ ↦ by norm_num
  tau_self := fun _ ↦ rfl
  tauEmpty := fun _ _ ↦ 0
  tauEmpty_nonneg := fun _ _ ↦ by norm_num
  numVehicles := 1
  vehInitCell := fun _ ↦ 0

lemma exNonPureInst_not_typePure : ¬ IsTypePure exNonPureInst := by
  rw [isTypePure_def]
  rintro ⟨_, h2⟩
  have h0 : exNonPureInst.elig ⟨0, by decide⟩ ⟨0, by decide⟩ = ({0, 1} : Finset (Fin 2)) := rfl
  have h1 : exNonPureInst.elig ⟨1, by decide⟩ ⟨0, by decide⟩ = ({0} : Finset (Fin 2)) := rfl
  have hm0 : (⟨0, by decide⟩ : Fin exNonPureInst.numMachines) ∈
      exNonPureInst.elig ⟨0, by decide⟩ ⟨0, by decide⟩ := by
    change (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)); simp
  have hm1 : (⟨0, by decide⟩ : Fin exNonPureInst.numMachines) ∈
      exNonPureInst.elig ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    change (0 : Fin 2) ∈ ({0} : Finset (Fin 2)); simp
  have h := h2 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ hm0 hm1
  rw [h0, h1] at h
  have h' : ({0, 1} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := h
  have hmem : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by simp
  rw [h'] at hmem
  simp at hmem

/-- Without `IsTypePure`, `boltBoundWith false true` (disabling `B_mch`) is still jointly
inhabited and admissible on every constructive completion of `exNonPureInst`. -/
theorem exNonPureInst_boltBoundWith_admissible :
    ¬ IsTypePure exNonPureInst ∧
    ∃ sT ∈ ConstructiveClass exNonPureInst (rootState exNonPureInst),
      boltBoundWith false true exNonPureInst (rootState exNonPureInst) ≤
        makespan exNonPureInst (toSchedule exNonPureInst sT) := by
  have hv : 0 < exNonPureInst.numVehicles := by decide
  obtain ⟨sT, hsT⟩ := constructiveClass_nonempty exNonPureInst hv (rootState exNonPureInst)
  exact ⟨exNonPureInst_not_typePure, sT, hsT,
    boltBoundWith_admissible false true (fun h ↦ absurd h (by decide))
      (isReachable_root exNonPureInst) hsT⟩

/-- Joint intended-domain non-vacuity witness on `exInst`: exhibits a non-degenerate type-pure
instance (`n = 2`, `|V| = 2`), a concrete `TransportTask`, a reachable mid-episode state `s₂`
with a feasible vehicle dispatch action `a`, and a terminal completion `sT ∈ 𝒞(s₂ · a)` on which
Proposition 1, Theorem 1(a)–(b), Corollary 1, and Corollary 2 all apply simultaneously. -/
theorem intended_domain_nonvacuity :
    IsTypePure exInst ∧
    (∃ ρ : TransportTask exInst, ρ.originCell ≠ ρ.destCell) ∧
    ∃ (s : ScheduleState exInst) (a : Action exInst) (sT : ScheduleState exInst),
      IsReachable exInst s ∧
      IsFeasibleAction exInst s a ∧
      sT ∈ ConstructiveClass exInst (applyAction exInst s a) ∧
      boltBound exInst s + boltActionPrice true true exInst s a ≤
        makespan exInst (toSchedule exInst sT) ∧
      boltBound exInst sT = stateMakespan exInst sT ∧
      0 ≤ relativeGap true true exInst (makespan exInst (toSchedule exInst sT)) := by
  let o00 : OpId exInst := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let o01 : OpId exInst := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let m0 : Fin exInst.numMachines := ⟨0, by decide⟩
  let m2 : Fin exInst.numMachines := ⟨2, by decide⟩
  let c0 : Fin exInst.numCells := ⟨0, by decide⟩
  let c1 : Fin exInst.numCells := ⟨1, by decide⟩
  let v0 : Fin exInst.numVehicles := ⟨0, by decide⟩
  let s1 := applyAction exInst (rootState exInst) (.assignOp o00 m0)
  have hf0 : IsFeasibleAction exInst (rootState exInst) (.assignOp o00 m0) := by
    rw [isFeasibleAction_assignOp_iff]
    have hp0 : predOp? exInst o00 = none := predOp?_zero exInst _ _
    refine ⟨by change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp,
      rootState_opStatus exInst o00, ?_, by rw [hp0]; trivial⟩
    rw [not_isMchReserved_iff]
    intro q
    exact isInTransitOn_uncommitted exInst (rootState exInst) m0 q (rootState_opStatus _ _)
  have hr1 : IsReachable exInst s1 := (isReachable_root exInst).step (applyAction_step hf0)
  have hs1_eq : s1 = commitSameCellState exInst (rootState exInst) o00 m0 :=
    applyAction_assignOp_none exInst (rootState exInst) o00 m0 (predOp?_zero exInst _ _)
  have hs1_o00 : s1.opStatus o00 = .realized m0 0 2 := by
    rw [hs1_eq, commitSameCellState_opStatus]
    simp only [↓reduceIte, OpStatus.realized.injEq, true_and]
    simp [exInst, o00, m0]
  have hs1_o01 : s1.opStatus o01 = .uncommitted := by
    have hne : o01 ≠ o00 := by
      intro h; have := congrArg (fun x ↦ x.idx.val) h; simp [o00, o01] at this
    rw [hs1_eq, commitSameCellState_opStatus]
    simp [hne]
  have hs1_m2 : ¬ IsMchReserved exInst s1 m2 := by
    rw [not_isMchReserved_iff]
    intro q
    by_cases hq : q = o00
    · subst hq; exact isInTransitOn_realized exInst s1 m2 m0 o00 0 2 hs1_o00
    · have hqu : s1.opStatus q = .uncommitted := by
        rw [hs1_eq, commitSameCellState_opStatus]; simp [hq]
      exact isInTransitOn_uncommitted exInst s1 m2 q hqu
  let s2 := applyAction exInst s1 (.assignOp o01 m2)
  have hf1 : IsFeasibleAction exInst s1 (.assignOp o01 m2) := by
    rw [isFeasibleAction_assignOp_iff]
    refine ⟨by change (2 : Fin 3) ∈ ({2} : Finset (Fin 3)); simp,
      hs1_o01, hs1_m2, ?_⟩
    rw [predOp?_succ]
    exact ⟨m0, 0, 2, hs1_o00⟩
  have hr2 : IsReachable exInst s2 := hr1.step (applyAction_step hf1)
  have hcell : exInst.cell m0 ≠ exInst.cell m2 := by decide
  have hcell0 : exInst.cell m0 = c0 := rfl
  have hs2_eq : s2 = commitInTransitState exInst s1 o01 m2 (exInst.cell m0) :=
    applyAction_assignOp_some_diff exInst s1 o01 o00 m2 m0 0 2 (predOp?_succ exInst _ 0 _)
      hs1_o00 hcell
  have hs2_o01 : s2.opStatus o01 = .inTransitUnserved m2 c0 3 12 := by
    rw [hs2_eq, commitInTransitState_opStatus]
    simp only [↓reduceIte, OpStatus.inTransitUnserved.injEq, true_and, hcell0]
    have hj1 : s1.jobReady o01.job = 3 := by
      rw [hs1_eq, commitSameCellState_jobReady]
      simp [exInst, o00, o01, m0]
      norm_num
    have hm2 : s1.mchBusy m2 = 0 := by
      have hne : m2 ≠ m0 := by decide
      rw [hs1_eq, commitSameCellState_mchBusy]
      simp [hne]
    rw [hj1, hm2]
    simp [exInst, o01, m2, c0]
    norm_num
  let a : Action exInst := .dispatchVeh o01 v0
  have hfa : IsFeasibleAction exInst s2 a := by
    rw [isFeasibleAction_dispatchVeh_iff]
    exact ⟨m2, c0, 3, 12, hs2_o01⟩
  have hra : IsReachable exInst (applyAction exInst s2 a) := hr2.step (applyAction_step hfa)
  have hv : 0 < exInst.numVehicles := by decide
  obtain ⟨sT, hsT⟩ := constructiveClass_nonempty exInst hv (applyAction exInst s2 a)
  have hsT' := (mem_constructiveClass_iff exInst _ sT).mp hsT
  have hrT : IsReachable exInst sT := hra.trans hsT'.1
  have hπ_root : toSchedule exInst sT ∈ DisjunctiveClass exInst (rootState exInst) :=
    toSchedule_isDisjunctive (isReachable_root exInst)
      ((isReachable_iff exInst sT).mp hrT) hsT'.2
  let ρ : TransportTask exInst :=
    { op := o01, predOp := o00, isPred := predOp?_succ exInst _ 0 _, originCell := c0,
      destCell := c1, cells_ne := by decide, jobReadyTime := 3, releaseTime := 3,
      jobReady_le_release := le_rfl }
  refine ⟨exInst_isTypePure, ⟨ρ, by decide⟩, s2, a, sT, hr2, hfa, hsT, ?_, ?_, ?_⟩
  · simpa [boltBound_def] using
      boltActionPrice_admissible true true (fun _ ↦ exInst_isTypePure) hr2 hfa hsT
  · exact boltBound_tight_terminal hrT hsT'.2
  · exact (relativeGap_certificate true true (fun _ ↦ exInst_isTypePure) hπ_root).1

/-! ### Non-vacuity of BOLT Bound-Counterfactual Baseline (`BCB`) unbiasedness -/

/-- Joint non-vacuity witness for `bcb_bolt_unbiased_policy_gradient` on `exInst` with a
non-constant smooth policy `\pi_\theta(a = 0) = (1 + \sin \theta)/3` and a two-point trajectory
measure on `Fin 2`. -/
theorem bcb_bolt_nonvacuous_witness :
    ∃ (μ : MeasureTheory.Measure (Fin 2))
      (_ : MeasureTheory.IsFiniteMeasure μ)
      (ℱ : Fin 1 → MeasurableSpace (Fin 2))
      (_ : ∀ t, ℱ t ≤ (inferInstance : MeasurableSpace (Fin 2)))
      (state : Fin 1 → Fin 2 → ScheduleState exInst)
      (passFloor : ScheduleState exInst → ℝ)
      (π : Fin 1 → ℝ → Fin 2 → Fin 2 → ℝ) (θ : ℝ)
      (act : Fin 1 → Fin 2 → Fin 2)
      (adv : Fin 1 → Fin 2 → ℝ),
      (∀ t ω a, DifferentiableAt ℝ (fun θ' ↦ π t θ' ω a) θ) ∧
      (∀ t ω a, π t θ ω a ≠ 0) ∧
      (∀ t ω, ∀ᶠ θ' in nhds θ, ∑ a : Fin 2, π t θ' ω a = 1) ∧
      ∫ ω, ∑ t : Fin 1,
          (adv t ω - (boltBoundWith true true exInst (state t ω) - passFloor (state t ω)) *
            rewardScale exInst 1) •
          fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ =
        ∫ ω, ∑ t : Fin 1, adv t ω •
          fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω (act t ω))) θ ∂μ := by
  let μ : MeasureTheory.Measure (Fin 2) :=
    ENNReal.ofReal (1 / 3) • MeasureTheory.Measure.dirac 0 +
      ENNReal.ofReal (2 / 3) • MeasureTheory.Measure.dirac 1
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, MeasureTheory.Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one, add_apply, smul_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hint_all : ∀ (E : Type) [NormedAddCommGroup E] (g : Fin 2 → E),
      MeasureTheory.Integrable g μ := fun _ _ g ↦
    MeasureTheory.integrable_add_measure.mpr
      ⟨(MeasureTheory.integrableOn_univ.mp (by simp)).smul_measure ENNReal.ofReal_ne_top,
       (MeasureTheory.integrableOn_univ.mp (by simp)).smul_measure ENNReal.ofReal_ne_top⟩
  let ℱ : Fin 1 → MeasurableSpace (Fin 2) := fun _ ↦ ⊥
  let state : Fin 1 → Fin 2 → ScheduleState exInst := fun _ _ ↦ rootState exInst
  let passFloor : ScheduleState exInst → ℝ := fun s ↦ bChain exInst s
  let π : Fin 1 → ℝ → Fin 2 → Fin 2 → ℝ := fun _ θ' _ a ↦
    if a = 0 then (1 + Real.sin θ') / 3 else 1 - (1 + Real.sin θ') / 3
  let act : Fin 1 → Fin 2 → Fin 2 := fun _ ω ↦ ω
  let adv : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 7
  have hdiff : ∀ t ω a, DifferentiableAt ℝ (fun θ' ↦ π t θ' ω a) (0 : ℝ) := by
    intro t ω a
    dsimp [π]
    split_ifs
    · exact ((differentiableAt_const (1 : ℝ)).add Real.differentiableAt_sin).div_const 3
    · exact (differentiableAt_const (1 : ℝ)).sub
        (((differentiableAt_const (1 : ℝ)).add Real.differentiableAt_sin).div_const 3)
  have hnz : ∀ t ω a, π t (0 : ℝ) ω a ≠ 0 := by
    intro t ω a
    fin_cases a <;> norm_num [π]
  have hsum : ∀ t ω, ∀ᶠ θ' in nhds (0 : ℝ), ∑ a : Fin 2, π t θ' ω a = 1 := by
    intro t ω
    refine Filter.Eventually.of_forall fun θ' ↦ ?_
    simp [π, Fin.sum_univ_two]
  have hcond : ∀ t a,
      (MeasureTheory.condExp (ℱ t) μ (fun ω ↦ if act t ω = a then (1 : ℝ) else 0)) =ᵐ[μ]
        fun ω ↦ π t (0 : ℝ) ω a := by
    intro t a
    dsimp only [ℱ]
    rw [MeasureTheory.condExp_bot]
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [MeasureTheory.integral_add_measure
        ((MeasureTheory.integrableOn_univ.mp (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((MeasureTheory.integrableOn_univ.mp (by simp)).smul_measure ENNReal.ofReal_ne_top),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    fin_cases a <;> norm_num [act, π]
  let c0 : ℝ :=
    (boltBoundWith true true exInst (rootState exInst) - passFloor (rootState exInst)) *
      rewardScale exInst 1
  have hrPass : ∀ t, @MeasureTheory.StronglyMeasurable (Fin 2) ℝ _ (ℱ t)
      (fun ω ↦ (boltBoundWith true true exInst (state t ω) - passFloor (state t ω)) *
        rewardScale exInst 1) := by
    intro t
    change @MeasureTheory.StronglyMeasurable (Fin 2) ℝ _ (ℱ t) (fun _ : Fin 2 ↦ c0)
    exact MeasureTheory.stronglyMeasurable_const
  let g : Fin 1 → Fin 2 → (ℝ →L[ℝ] ℝ) := fun t a ↦
    fderiv ℝ (fun θ' ↦ Real.log (π t θ' 0 a)) 0
  have hscore_sm : ∀ t a, @MeasureTheory.StronglyMeasurable (Fin 2) (ℝ →L[ℝ] ℝ) _ (ℱ t)
      (fun ω ↦ fderiv ℝ (fun θ' ↦ Real.log (π t θ' ω a)) 0) := by
    intro t a
    change @MeasureTheory.StronglyMeasurable (Fin 2) (ℝ →L[ℝ] ℝ) _ (ℱ t) (fun _ : Fin 2 ↦ g t a)
    exact MeasureTheory.stronglyMeasurable_const
  refine ⟨μ, inferInstance, ℱ, fun _ ↦ bot_le, state, passFloor, π, 0, act, adv,
    hdiff, hnz, hsum, ?_⟩
  exact bcb_bolt_unbiased_policy_gradient true true 1 exInst μ 1 ℱ (fun _ ↦ bot_le)
    state passFloor π 0 act adv
    hrPass
    (fun _ ↦ measurable_id)
    hdiff hnz hsum
    hscore_sm
    (fun _ _ ↦ hint_all _ _)
    hcond
    (fun _ ↦ hint_all _ _)
    (fun _ ↦ hint_all _ _)
    (fun _ ↦ hint_all _ _)

/-! ### Remark 1 / Remark S2: Parametric fleet-bottleneck necessity family -/

/-- Parametric `K`-job, `2K`-machine, 2-cell, single-vehicle family (`Remark 1` / `Remark S2`):
each job `i` has two unit-time operations on dedicated machines `i` (cell `0`) and `K + i`
(cell `1`) with inter-cell travel time `\tau > 0`. -/
def fleetInst (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 < τ) : JobShopInstance where
  numJobs := K
  numJobs_pos := hK
  numOps := fun _ ↦ 2
  numOps_pos := fun _ ↦ by decide
  numMachines := 2 * K
  numCells := 2
  cell := fun m ↦ if m.val < K then 0 else 1
  elig := fun i j ↦
    if j.val = 0 then {⟨i.val, by omega⟩} else {⟨K + i.val, by omega⟩}
  elig_nonempty := fun i j ↦ by
    split_ifs <;> exact Finset.singleton_nonempty _
  proc := fun _ _ _ ↦ 1
  proc_pos := fun _ _ _ _ ↦ by norm_num
  lag := fun _ _ ↦ 0
  lag_nonneg := fun _ _ ↦ le_rfl
  tau := fun a b ↦ if a = b then 0 else τ
  tau_nonneg := fun a b ↦ by
    split_ifs
    · exact le_rfl
    · exact hτ.le
  tau_self := fun a ↦ by simp
  tauEmpty := fun a b ↦ if a = b then 0 else τ
  tauEmpty_nonneg := fun a b ↦ by
    split_ifs
    · exact le_rfl
    · exact hτ.le
  numVehicles := 1
  vehInitCell := fun _ ↦ 0

lemma fleetInst_isTypePure (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 < τ) :
    IsTypePure (fleetInst K hK τ hτ) := by
  rw [isTypePure_def]
  have hmch : (fleetInst K hK τ hτ).numMachines = K + K := by dsimp [fleetInst]; omega
  refine ⟨?_, ?_⟩
  · intro i j m₁ hm₁ m₂ hm₂
    have hi_lt : i.val < K := i.isLt
    rcases j with ⟨_ | _ | k, hj⟩
    · have he : (fleetInst K hK τ hτ).elig i ⟨0, hj⟩ = {⟨i.val, by omega⟩} := rfl
      rw [he, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂; rfl
    · have he : (fleetInst K hK τ hτ).elig i ⟨1, hj⟩ = {⟨K + i.val, by omega⟩} := rfl
      rw [he, Finset.mem_singleton] at hm₁ hm₂
      subst hm₁ hm₂; rfl
    · dsimp [fleetInst] at hj; omega
  · intro i₁ j₁ i₂ j₂ m hm₁ hm₂
    have hi1_lt : i₁.val < K := i₁.isLt
    have hi2_lt : i₂.val < K := i₂.isLt
    rcases j₁ with ⟨_ | _ | k₁, hj₁⟩ <;> rcases j₂ with ⟨_ | _ | k₂, hj₂⟩
    · have he1 : (fleetInst K hK τ hτ).elig i₁ ⟨0, hj₁⟩ = {⟨i₁.val, by omega⟩} := rfl
      have he2 : (fleetInst K hK τ hτ).elig i₂ ⟨0, hj₂⟩ = {⟨i₂.val, by omega⟩} := rfl
      rw [he1, Finset.mem_singleton] at hm₁
      rw [he2, Finset.mem_singleton] at hm₂
      have hi : i₁ = i₂ := Fin.ext (by
        have h := congrArg Fin.val (hm₁.symm.trans hm₂); simpa using h)
      subst hi; rfl
    · have he1 : (fleetInst K hK τ hτ).elig i₁ ⟨0, hj₁⟩ = {⟨i₁.val, by omega⟩} := rfl
      have he2 : (fleetInst K hK τ hτ).elig i₂ ⟨1, hj₂⟩ = {⟨K + i₂.val, by omega⟩} := rfl
      rw [he1, Finset.mem_singleton] at hm₁
      rw [he2, Finset.mem_singleton] at hm₂
      have h := congrArg Fin.val (hm₁.symm.trans hm₂); simp at h; omega
    · dsimp [fleetInst] at hj₂; omega
    · have he1 : (fleetInst K hK τ hτ).elig i₁ ⟨1, hj₁⟩ = {⟨K + i₁.val, by omega⟩} := rfl
      have he2 : (fleetInst K hK τ hτ).elig i₂ ⟨0, hj₂⟩ = {⟨i₂.val, by omega⟩} := rfl
      rw [he1, Finset.mem_singleton] at hm₁
      rw [he2, Finset.mem_singleton] at hm₂
      have h := congrArg Fin.val (hm₁.symm.trans hm₂); simp at h; omega
    · have he1 : (fleetInst K hK τ hτ).elig i₁ ⟨1, hj₁⟩ = {⟨K + i₁.val, by omega⟩} := rfl
      have he2 : (fleetInst K hK τ hτ).elig i₂ ⟨1, hj₂⟩ = {⟨K + i₂.val, by omega⟩} := rfl
      rw [he1, Finset.mem_singleton] at hm₁
      rw [he2, Finset.mem_singleton] at hm₂
      have hi : i₁ = i₂ := Fin.ext (by
        have h := congrArg Fin.val (hm₁.symm.trans hm₂); simp at h; omega)
      subst hi; rfl
    · dsimp [fleetInst] at hj₂; omega
    · dsimp [fleetInst] at hj₁; omega
    · dsimp [fleetInst] at hj₁; omega
    · dsimp [fleetInst] at hj₁; omega

/-- **Remark 1 / Remark S2**: On `fleetInst K hK τ hτ`, `B_chain(s_0) = 2 + \tau` and
`B_mch(s_0) = 1` remain `O(1)` in `K`, whereas `B_veh(s_0) = K \tau \le C_max(\pi)` grows
linearly in `K` and strictly dominates `\max(B_chain(s_0), B_mch(s_0))` whenever `K \ge 3` and
`\tau \ge 2`. -/
theorem fleet_bottleneck_gap (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 < τ) :
    let inst := fleetInst K hK τ hτ
    IsTypePure inst ∧
    bChain inst (rootState inst) = 2 + τ ∧
    bMch inst (rootState inst) = 1 ∧
    bVeh inst (rootState inst) = (K : ℝ) * τ ∧
    ∀ π ∈ DisjunctiveClass inst (rootState inst),
      (K : ℝ) * τ ≤ makespan inst π := by
  intro inst
  have hmch_eq : inst.numMachines = K + K := by dsimp [inst, fleetInst]; omega
  have hlt1 : ∀ x : Fin K, x.val < inst.numMachines := fun x ↦ by
    change x.val < 2 * K; have := x.isLt; omega
  have hlt2 : ∀ x : Fin K, K + x.val < inst.numMachines := fun x ↦ by
    change K + x.val < 2 * K; have := x.isLt; omega
  have hminProc : ∀ o : OpId inst, minProc inst o = 1 := by
    intro o
    rw [minProc_def]
    dsimp [inst, fleetInst]
    split_ifs <;> simp
  have hminTravel : ∀ o : OpId inst,
      minTravel inst o = if o.idx.val = 0 then 0 else τ := by
    intro o
    rcases o with ⟨i, ⟨j, hj⟩⟩
    have hi_lt : i.val < K := i.isLt
    cases j with
    | zero => simp [minTravel_zero]
    | succ k =>
      have hk0 : k = 0 := by dsimp [inst, fleetInst] at hj; omega
      subst hk0
      rw [minTravel_def, predOp?_succ]
      have h0 : inst.elig i ⟨0, by dsimp [inst, fleetInst]; omega⟩ =
          {⟨i.val, hlt1 i⟩} := rfl
      have h1 : inst.elig i ⟨1, hj⟩ =
          {⟨K + i.val, hlt2 i⟩} := rfl
      simp only [h0, h1, Finset.singleton_product_singleton, Finset.inf'_singleton,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hc0 : inst.cell ⟨i.val, hlt1 i⟩ =
          (⟨0, by dsimp [inst, fleetInst]; decide⟩ : Fin inst.numCells) := by
        ext; dsimp [inst, fleetInst]; rw [ite_eq_left hi_lt]; rfl
      have hc1 : inst.cell ⟨K + i.val, hlt2 i⟩ =
          (⟨1, by dsimp [inst, fleetInst]; decide⟩ : Fin inst.numCells) := by
        ext; simp [inst, fleetInst]
      rw [hc0, hc1]
      have hne : (⟨0, by dsimp [inst, fleetInst]; decide⟩ : Fin inst.numCells) ≠
          ⟨1, by dsimp [inst, fleetInst]; decide⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      dsimp [inst, fleetInst]
  have hchain : bChain inst (rootState inst) = 2 + τ := by
    rw [bChain_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro o _
      rcases o with ⟨i, ⟨j, hj⟩⟩
      cases j with
      | zero =>
        rw [chainFloor_uncommitted_zero inst (rootState inst) i hj (rootState_opStatus _ _),
          hminProc]
        linarith
      | succ k =>
        have hk0 : k = 0 := by dsimp [inst, fleetInst] at hj; omega
        subst hk0
        rw [chainFloor_uncommitted_succ inst (rootState inst) i 0 hj (rootState_opStatus _ _),
          chainFloor_uncommitted_zero inst (rootState inst) i (Nat.lt_of_succ_lt hj)
            (rootState_opStatus _ _),
          hminProc, hminProc, hminTravel]
        have hlag0 : inst.lag i ⟨0, Nat.lt_of_succ_lt hj⟩ = 0 := rfl
        rw [hlag0]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        linarith
    · let o1 : OpId inst := ⟨⟨0, hK⟩, ⟨1, by dsimp [inst, fleetInst]; omega⟩⟩
      have hle := chainFloor_le_bChain inst (rootState inst) o1
      rw [chainFloor_uncommitted_succ inst (rootState inst) ⟨0, hK⟩ 0 _ (rootState_opStatus _ _),
        chainFloor_uncommitted_zero inst (rootState inst) ⟨0, hK⟩ _ (rootState_opStatus _ _),
        hminProc, hminProc, hminTravel] at hle
      have hlag0 : inst.lag ⟨0, hK⟩ ⟨0, by dsimp [inst, fleetInst]; omega⟩ = 0 := rfl
      rw [hlag0] at hle
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hle
      rw [bChain_def] at hle
      linarith
  have hmch : bMch inst (rootState inst) = 1 := by
    rw [bMch_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro g hg
      rw [eligGroups_def, Finset.mem_image] at hg
      obtain ⟨o, _, rfl⟩ := hg
      have hcard : (inst.elig o.job o.idx).card = 1 := by
        dsimp [inst, fleetInst]; split_ifs <;> simp
      have hgb : groupBusy inst (rootState inst) (inst.elig o.job o.idx) = 0 := by
        simp [groupBusy_def]
      have hsub :
          (let _ := Classical.propDecidable
          (Finset.univ : Finset (OpId inst)).filter
            (fun q ↦ (rootState inst).opStatus q = .uncommitted ∧
              inst.elig q.job q.idx = inst.elig o.job o.idx)) ⊆ {o} := by
        let _ := Classical.propDecidable
        intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_singleton]
        have heq := hq.2.2
        rcases q with ⟨qi, ⟨qj, hqj_lt⟩⟩
        rcases o with ⟨oi, ⟨oj, hoj_lt⟩⟩
        have hqi_lt : qi.val < K := qi.isLt
        have hoi_lt : oi.val < K := oi.isLt
        dsimp [inst, fleetInst] at hqj_lt hoj_lt
        cases qj with
        | zero =>
          cases oj with
          | zero =>
            have h0q : inst.elig qi ⟨0, hqj_lt⟩ = {⟨qi.val, hlt1 qi⟩} := rfl
            have h0o : inst.elig oi ⟨0, hoj_lt⟩ = {⟨oi.val, hlt1 oi⟩} := rfl
            rw [h0q, h0o, Finset.singleton_inj] at heq
            have h : qi.val = oi.val := congrArg (Fin.val : Fin inst.numMachines → ℕ) heq
            have hqi : qi = oi := Fin.ext h
            subst hqi; rfl
          | succ oj' =>
            have h0q : inst.elig qi ⟨0, hqj_lt⟩ = {⟨qi.val, hlt1 qi⟩} := rfl
            have h1o : inst.elig oi ⟨oj' + 1, hoj_lt⟩ = {⟨K + oi.val, hlt2 oi⟩} := rfl
            rw [h0q, h1o, Finset.singleton_inj] at heq
            have h : qi.val = K + oi.val := congrArg (Fin.val : Fin inst.numMachines → ℕ) heq
            exact absurd h (Nat.lt_of_lt_of_le hqi_lt (Nat.le_add_right K oi.val)).ne
        | succ qj' =>
          cases oj with
          | zero =>
            have h1q : inst.elig qi ⟨qj' + 1, hqj_lt⟩ = {⟨K + qi.val, hlt2 qi⟩} := rfl
            have h0o : inst.elig oi ⟨0, hoj_lt⟩ = {⟨oi.val, hlt1 oi⟩} := rfl
            rw [h1q, h0o, Finset.singleton_inj] at heq
            have h : K + qi.val = oi.val := congrArg (Fin.val : Fin inst.numMachines → ℕ) heq
            exact absurd h (Nat.lt_of_lt_of_le hoi_lt (Nat.le_add_right K qi.val)).ne.symm
          | succ oj' =>
            cases qj' with
            | succ k =>
              change k + 1 + 1 < 2 at hqj_lt
              exact absurd hqj_lt (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
            | zero =>
              cases oj' with
              | succ k =>
                change k + 1 + 1 < 2 at hoj_lt
                exact absurd hoj_lt (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
              | zero =>
                have h1q : inst.elig qi ⟨1, hqj_lt⟩ = {⟨K + qi.val, hlt2 qi⟩} := rfl
                have h1o : inst.elig oi ⟨1, hoj_lt⟩ = {⟨K + oi.val, hlt2 oi⟩} := rfl
                rw [h1q, h1o, Finset.singleton_inj] at heq
                have h : K + qi.val = K + oi.val :=
                  congrArg (Fin.val : Fin inst.numMachines → ℕ) heq
                have hqi : qi = oi := Fin.ext (Nat.add_left_cancel h)
                subst hqi; rfl
      have hgw : groupWork inst (rootState inst) (inst.elig o.job o.idx) ≤ 1 := by
        rw [groupWork_def]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun q _ _ ↦ (minProc_pos inst q).le)).trans ?_
        simp [hminProc]
      rw [hgb, hcard]
      norm_num
      linarith
    · let o0 : OpId inst := ⟨⟨0, hK⟩, ⟨0, by dsimp [inst, fleetInst]; omega⟩⟩
      have hg0 : inst.elig o0.job o0.idx ∈ eligGroups inst := mem_eligGroups_of_op inst o0
      have hcard : (inst.elig o0.job o0.idx).card = 1 := rfl
      have hgb : groupBusy inst (rootState inst) (inst.elig o0.job o0.idx) = 0 := by
        simp [groupBusy_def]
      have hmem0 :
          o0 ∈ (let _ := Classical.propDecidable
            (Finset.univ : Finset (OpId inst)).filter
              (fun q ↦ (rootState inst).opStatus q = .uncommitted ∧
                inst.elig q.job q.idx = inst.elig o0.job o0.idx)) := by
        let _ := Classical.propDecidable
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ o0, rootState_opStatus inst o0, rfl⟩
      have hgw : (1 : ℝ) ≤ groupWork inst (rootState inst) (inst.elig o0.job o0.idx) := by
        rw [groupWork_def]
        have hle := Finset.single_le_sum (fun q _ ↦ (minProc_pos inst q).le) hmem0
        rwa [hminProc] at hle
      have hle_b := group_le_bMch inst (rootState inst) hg0
      rw [hgb, hcard] at hle_b
      norm_num at hle_b
      rw [bMch_def] at hle_b
      linarith
  have hw : pendingTransportWork inst (rootState inst) = (K : ℝ) * τ := by
    rw [pendingTransportWork_def]
    have h1 : (∑ o : OpId inst, opPendingTransport inst (rootState inst) o) =
        ∑ p : Σ i : Fin inst.numJobs, Fin (inst.numOps i),
          opPendingTransport inst (rootState inst) ⟨p.1, p.2⟩ :=
      Finset.sum_equiv (opIdEquivSigma inst)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ ↦ by simp)
        (fun o _ ↦ congrArg (opPendingTransport inst (rootState inst))
          (((opIdEquivSigma inst).symm_apply_apply o).symm.trans
            (opIdEquivSigma_symm_apply inst ((opIdEquivSigma inst) o))))
    rw [h1, ← Finset.univ_sigma_univ,
      ← Finset.sum_sigma' (f := fun i j ↦ opPendingTransport inst (rootState inst) ⟨i, j⟩)]
    have hjob : ∀ i : Fin inst.numJobs,
        (∑ j : Fin (inst.numOps i), opPendingTransport inst (rootState inst) ⟨i, j⟩) = τ := by
      intro i
      change (∑ j : Fin 2, opPendingTransport inst (rootState inst) ⟨i, j⟩) = τ
      rw [Fin.sum_univ_two]
      simp [opPendingTransport_uncommitted, hminTravel]
    simp_rw [hjob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hveh : bVeh inst (rootState inst) = (K : ℝ) * τ := by
    have hv : 0 < inst.numVehicles ∧ 0 < pendingTransportWork inst (rootState inst) := by
      rw [hw]
      exact ⟨Nat.zero_lt_one, mul_pos (Nat.cast_pos.mpr hK) hτ⟩
    have : Nonempty (Fin inst.numVehicles) := Fin.pos_iff_nonempty.mp hv.1
    rw [bVeh_def, dite_eq_left hv]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (rootState inst).vehFree = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, hv.1⟩)).trans (by simp [rootState_vehFree])
      · rw [Finset.le_inf'_iff]; intro v _; simp [rootState_vehFree]
    rw [hinf, hw, zero_add]
    simp [inst, fleetInst]
  refine ⟨fleetInst_isTypePure K hK τ hτ, hchain, hmch, hveh, ?_⟩
  intro π hπ
  have hb := boltBoundWith_root_le_makespan false true (fun h ↦ absurd h (by decide)) hπ
  rw [boltBoundWith_def, hveh] at hb
  have hv1 : (true ∧ 0 < inst.numVehicles) := ⟨rfl, Nat.zero_lt_one⟩
  simp only [hv1] at hb
  exact (le_max_right _ _).trans ((le_max_right _ _).trans hb)

/-! ### Remark S1: Non-monotonicity of head `B_veh` under non-minimal vehicle dispatch -/

/-- **Remark S1**: Dispatching a vehicle other than `\arg\min_v f_v` can strictly decrease the head
fleet bound `B_veh^head(s)` (`2 < 4`), whereas `bVehAggRaw(s)` remains nondecreasing (`5 \le 5`). -/
theorem bVeh_nonmonotone_witness :
    ∃ (inst : JobShopInstance) (s s' : ScheduleState inst),
      IsReachable inst s ∧ Step inst s s' ∧
      bVeh inst s' < bVeh inst s ∧
      bVehAggRaw inst s ≤ bVehAggRaw inst s' := by
  let inst : JobShopInstance := {
    numJobs := 2
    numJobs_pos := by decide
    numOps := fun _ ↦ 2
    numOps_pos := fun _ ↦ by decide
    numMachines := 2
    numCells := 2
    cell := fun m ↦ m
    elig := fun _ j ↦ if j.val = 0 then {0} else {1}
    elig_nonempty := fun _ j ↦ by split_ifs <;> exact Finset.singleton_nonempty _
    proc := fun _ _ _ ↦ 2
    proc_pos := fun _ _ _ _ ↦ by norm_num
    lag := fun _ _ ↦ 0
    lag_nonneg := fun _ _ ↦ le_rfl
    tau := fun a b ↦ if a = b then 0 else 4
    tau_nonneg := fun a b ↦ by split_ifs <;> norm_num
    tau_self := fun _ ↦ by simp
    tauEmpty := fun a b ↦ if a = b then 0 else 2
    tauEmpty_nonneg := fun a b ↦ by split_ifs <;> norm_num
    numVehicles := 2
    vehInitCell := fun v ↦ if v.val = 0 then 1 else 0
  }
  let o00 : OpId inst := ⟨0, 0⟩
  let o01 : OpId inst := ⟨0, 1⟩
  let o10 : OpId inst := ⟨1, 0⟩
  let o11 : OpId inst := ⟨1, 1⟩
  have h00_01 : o00 ≠ o01 := by
    intro h; have := congrArg (fun x ↦ x.idx.val) h; simp [inst, o00, o01] at this
  have h00_10 : o00 ≠ o10 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o00, o10] at this
  have h00_11 : o00 ≠ o11 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o00, o11] at this
  have h01_10 : o01 ≠ o10 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o01, o10] at this
  have h01_11 : o01 ≠ o11 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o01, o11] at this
  have h10_11 : o10 ≠ o11 := by
    intro h; have := congrArg (fun x ↦ x.idx.val) h; simp [inst, o10, o11] at this
  let s1 := commitSameCellState inst (rootState inst) o00 0
  have hstep01 : Step inst (rootState inst) s1 :=
    Step.commitZero (rootState inst) 0 (by decide) 0 (by simp [inst])
      (rootState_opStatus inst o00)
      ((not_isMchReserved_iff inst _ 0).mpr fun q ↦
        isInTransitOn_uncommitted inst _ 0 q (rootState_opStatus _ _))
  have hs1_00 : s1.opStatus o00 = .realized 0 0 2 := by
    simp [s1, commitSameCellState_opStatus, inst, o00]
  have hs1_01 : s1.opStatus o01 = .uncommitted := by
    simp [s1, commitSameCellState_opStatus, h00_01.symm]
  let s2 := commitInTransitState inst s1 o01 1 (inst.cell 0)
  have hs1_m1 : ¬ IsMchReserved inst s1 1 := by
    rw [not_isMchReserved_iff]
    intro q
    by_cases hq : q = o00
    · subst hq; exact isInTransitOn_realized inst s1 1 0 o00 0 2 hs1_00
    · exact isInTransitOn_uncommitted inst s1 1 q
        (by simp [s1, commitSameCellState_opStatus, hq])
  have hstep12 : Step inst s1 s2 :=
    Step.commitSuccInTransit s1 0 0 (by decide) 1 0 0 2 (by simp [inst]) hs1_01 hs1_m1 hs1_00
      (by decide)
  have hs2_10 : s2.opStatus o10 = .uncommitted := by
    simp [s2, s1, commitInTransitState_opStatus, commitSameCellState_opStatus,
      h01_10.symm, h00_10.symm]
  let s3 := commitSameCellState inst s2 o10 0
  have hs2_m0 : ¬ IsMchReserved inst s2 0 := by
    rw [not_isMchReserved_iff]
    intro q
    by_cases hq1 : q = o01
    · subst hq1
      have hit := commitInTransitState_opStatus inst s1 o01 1 (inst.cell 0) o01
      simp only [↓reduceIte] at hit
      rw [isInTransitOn_inTransitUnserved inst s2 0 1 o01 _ _ _ hit]
      decide
    · by_cases hq0 : q = o00
      · subst hq0
        have hr : s2.opStatus o00 = .realized 0 0 2 := by
          simp [s2, commitInTransitState_opStatus, h00_01, hs1_00]
        exact isInTransitOn_realized inst s2 0 0 o00 0 2 hr
      · exact isInTransitOn_uncommitted inst s2 0 q
          (by simp [s2, s1, commitInTransitState_opStatus, commitSameCellState_opStatus, hq1, hq0])
  have hstep23 : Step inst s2 s3 :=
    Step.commitZero s2 1 (by decide) 0 (by simp [inst]) hs2_10 hs2_m0
  have hs3_o01 : s3.opStatus o01 = .inTransitUnserved 1 0 2 8 := by
    simp only [s3, s2, s1, commitSameCellState_opStatus, h01_10, ↓reduceIte,
      commitInTransitState_opStatus, OpStatus.inTransitUnserved.injEq, true_and]
    norm_num [inst, o00, o01]
  let s4 := serveTransportState inst s3 o01 1 0 2 8 1
  have hstep34 : Step inst s3 s4 :=
    Step.serveTransport s3 o01 1 0 2 8 1 hs3_o01
  have hr3 : IsReachable inst s3 :=
    (((isReachable_root inst).step hstep01).step hstep12).step hstep23
  have hmt11 : minTravel inst o11 = 4 := by
    rw [minTravel_def]
    have hp : predOp? inst o11 = some o10 := predOp?_succ inst 1 0 (by decide)
    rw [hp]
    simp [inst, o10, o11]
  have hW3 : pendingTransportWork inst s3 = 8 := by
    rw [pendingTransportWork_def]
    have h1 : (∑ o : OpId inst, opPendingTransport inst s3 o) =
        ∑ p : Σ i : Fin inst.numJobs, Fin (inst.numOps i),
          opPendingTransport inst s3 ⟨p.1, p.2⟩ :=
      Finset.sum_equiv (opIdEquivSigma inst)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ ↦ by simp)
        (fun o _ ↦ congrArg (opPendingTransport inst s3)
          (((opIdEquivSigma inst).symm_apply_apply o).symm.trans
            (opIdEquivSigma_symm_apply inst ((opIdEquivSigma inst) o))))
    rw [h1, ← Finset.univ_sigma_univ,
      ← Finset.sum_sigma' (f := fun i j ↦ opPendingTransport inst s3 ⟨i, j⟩)]
    change (∑ i : Fin 2, ∑ j : Fin 2, opPendingTransport inst s3 ⟨i, j⟩) = 8
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs3_00 : s3.opStatus o00 = .realized 0 0 2 := by
      simp [s3, s2, s1, commitSameCellState_opStatus, commitInTransitState_opStatus,
        h00_10, h00_01, inst, o00]
    have hs3_10 : s3.opStatus o10 = .realized 0 2 4 := by
      simp only [s3, commitSameCellState_opStatus, ↓reduceIte, OpStatus.realized.injEq, true_and]
      have hb : s2.mchBusy 0 = 2 := by
        simp [s2, s1, commitInTransitState_mchBusy, commitSameCellState_mchBusy, inst, o00]
      have hj : s2.jobReady 1 = 0 := by
        simp [s2, s1, commitInTransitState_jobReady, commitSameCellState_jobReady, inst, o00]
      rw [hb, hj]; norm_num [inst, o10]
    have hs3_11 : s3.opStatus o11 = .uncommitted := by
      simp [s3, s2, s1, commitSameCellState_opStatus, commitInTransitState_opStatus,
        h10_11.symm, h01_11.symm, h00_11.symm]
    change opPendingTransport inst s3 o00 + opPendingTransport inst s3 o01 +
      (opPendingTransport inst s3 o10 + opPendingTransport inst s3 o11) = 8
    rw [opPendingTransport_realized inst s3 o00 0 0 2 hs3_00,
      opPendingTransport_inTransitUnserved inst s3 o01 1 0 2 8 hs3_o01,
      opPendingTransport_realized inst s3 o10 0 2 4 hs3_10,
      opPendingTransport_uncommitted inst s3 o11 hs3_11, hmt11]
    norm_num [inst]
  have hW4 : pendingTransportWork inst s4 = 4 := by
    rw [pendingTransportWork_def]
    have h1 : (∑ o : OpId inst, opPendingTransport inst s4 o) =
        ∑ p : Σ i : Fin inst.numJobs, Fin (inst.numOps i),
          opPendingTransport inst s4 ⟨p.1, p.2⟩ :=
      Finset.sum_equiv (opIdEquivSigma inst)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ ↦ by simp)
        (fun o _ ↦ congrArg (opPendingTransport inst s4)
          (((opIdEquivSigma inst).symm_apply_apply o).symm.trans
            (opIdEquivSigma_symm_apply inst ((opIdEquivSigma inst) o))))
    rw [h1, ← Finset.univ_sigma_univ,
      ← Finset.sum_sigma' (f := fun i j ↦ opPendingTransport inst s4 ⟨i, j⟩)]
    change (∑ i : Fin 2, ∑ j : Fin 2, opPendingTransport inst s4 ⟨i, j⟩) = 4
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs4_00 : s4.opStatus o00 = .realized 0 0 2 := by
      simp [s4, serveTransportState_opStatus, h00_01, s3, s2, s1, commitSameCellState_opStatus,
        commitInTransitState_opStatus, h00_10, inst, o00]
    have hs4_01 : ∃ v z e d ar c,
        s4.opStatus o01 = .inTransitServed 1 0 2 8 v z e d ar c := by
      refine ⟨1, s3.vehCell 1, max (s3.vehFree 1) 2,
        max (s3.vehFree 1) 2 + inst.tauEmpty (s3.vehCell 1) 0,
        max (s3.vehFree 1) 2 + inst.tauEmpty (s3.vehCell 1) 0 + inst.tau 0 (inst.cell 1),
        max (s3.vehFree 1) 2 + inst.tauEmpty (s3.vehCell 1) 0 + inst.tau 0 (inst.cell 1) +
          inst.proc o01.job o01.idx 1, ?_⟩
      simp [s4, serveTransportState_opStatus]
    obtain ⟨v', z', e', d', ar', c', hs4_01'⟩ := hs4_01
    have hs4_10 : s4.opStatus o10 = .realized 0 2 4 := by
      simp only [s4, serveTransportState_opStatus, h01_10.symm, ↓reduceIte,
        s3, commitSameCellState_opStatus, OpStatus.realized.injEq, true_and]
      have hb : s2.mchBusy 0 = 2 := by
        simp [s2, s1, commitInTransitState_mchBusy, commitSameCellState_mchBusy, inst, o00]
      have hj : s2.jobReady 1 = 0 := by
        simp [s2, s1, commitInTransitState_jobReady, commitSameCellState_jobReady, inst, o00]
      rw [hb, hj]; norm_num [inst, o10]
    have hs4_11 : s4.opStatus o11 = .uncommitted := by
      simp [s4, serveTransportState_opStatus, h01_11.symm, s3, s2, s1, commitSameCellState_opStatus,
        commitInTransitState_opStatus, h10_11.symm, h00_11.symm]
    change opPendingTransport inst s4 o00 + opPendingTransport inst s4 o01 +
      (opPendingTransport inst s4 o10 + opPendingTransport inst s4 o11) = 4
    rw [opPendingTransport_realized inst s4 o00 0 0 2 hs4_00,
      opPendingTransport_inTransitServed inst s4 o01 1 0 2 8 v' z' e' d' ar' c' hs4_01',
      opPendingTransport_realized inst s4 o10 0 2 4 hs4_10,
      opPendingTransport_uncommitted inst s4 o11 hs4_11, hmt11]
    norm_num [inst]
  have hvf3_0 : s3.vehFree 0 = 0 := by
    simp [s3, s2, s1, commitSameCellState_vehFree, commitInTransitState_vehFree]
  have hvf3_1 : s3.vehFree 1 = 0 := by
    simp [s3, s2, s1, commitSameCellState_vehFree, commitInTransitState_vehFree]
  have hvf4_0 : s4.vehFree 0 = 0 := by
    simp [s4, serveTransportState_vehFree, hvf3_0]
  have hvf4_1 : s4.vehFree 1 = 6 := by
    have hvc : s3.vehCell 1 = 0 := by
      simp [s3, s2, s1, commitSameCellState_vehCell, commitInTransitState_vehCell, inst]
    simp [s4, serveTransportState_vehFree, hvf3_1, hvc, inst]
    norm_num
  have hbv3 : bVeh inst s3 = 4 := by
    have hv : 0 < inst.numVehicles ∧ 0 < pendingTransportWork inst s3 := by
      rw [hW3]; exact ⟨by decide, by norm_num⟩
    have : Nonempty (Fin inst.numVehicles) := Fin.pos_iff_nonempty.mp hv.1
    rw [bVeh_def, dite_eq_left hv]
    have hinf : Finset.univ.inf' Finset.univ_nonempty s3.vehFree = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (le_of_eq hvf3_0)
      · rw [Finset.le_inf'_iff]; intro v _; fin_cases v <;> simp [hvf3_0, hvf3_1]
    rw [hinf, hW3]; norm_num [inst]
  have hbv4 : bVeh inst s4 = 2 := by
    have hv : 0 < inst.numVehicles ∧ 0 < pendingTransportWork inst s4 := by
      rw [hW4]; exact ⟨by decide, by norm_num⟩
    have : Nonempty (Fin inst.numVehicles) := Fin.pos_iff_nonempty.mp hv.1
    rw [bVeh_def, dite_eq_left hv]
    have hinf : Finset.univ.inf' Finset.univ_nonempty s4.vehFree = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (le_of_eq hvf4_0)
      · rw [Finset.le_inf'_iff]; intro v _; fin_cases v <;> simp [hvf4_0, hvf4_1]
    rw [hinf, hW4]; norm_num [inst]
  have hagg : bVehAggRaw inst s3 ≤ bVehAggRaw inst s4 := by
    rw [bVehAggRaw_def, bVehAggRaw_def]
    simp only [inst, Nat.ofNat_pos, ↓reduceIte, Fin.sum_univ_two, hvf3_0, hvf3_1, hW3,
      hvf4_0, hvf4_1, hW4]
    norm_num
  exact ⟨inst, s3, s4, hr3, hstep34, by linarith, hagg⟩

/-! ### Remark S3: Mid-episode non-admissibility over `\mathcal{F}(s)` -/

/-- **Remark S3**: Admissibility of `B(s)` holds over all constructive completions `\mathcal{C}(s)`
(Theorem 1(a)), but need not hold over the relaxed CP-SAT disjunctive space `\mathcal{F}(s)` at a
mid-episode state `s`: `\mathcal{F}(s)` only enforces machine non-overlap for operation execution,
so an inter-cell transport leg may overlap an already-realized operation on the destination
machine (`C_max(\pi) = 105 < 115 \le B(s)`). -/
theorem mid_episode_nonadmissible_over_disjunctive :
    ∃ (inst : JobShopInstance) (s : ScheduleState inst) (π : Schedule inst),
      IsReachable inst s ∧
      π ∈ DisjunctiveClass inst s ∧
      makespan inst π < boltBound inst s := by
  let inst : JobShopInstance := {
    numJobs := 2
    numJobs_pos := by decide
    numOps := fun i ↦ if i.val = 0 then 1 else 2
    numOps_pos := fun i ↦ by split_ifs <;> decide
    numMachines := 2
    numCells := 2
    cell := fun m ↦ m
    elig := fun i j ↦
      if i.val = 0 then {1} else (if j.val = 0 then {0} else {1})
    elig_nonempty := fun i j ↦ by
      by_cases hi : i.val = 0
      · simp [hi]
      · by_cases hj : j.val = 0 <;> simp [hi, hj]
    proc := fun i j _ ↦
      if i.val = 0 then 100 else (if j.val = 0 then 1 else 5)
    proc_pos := fun i j _ _ ↦ by
      by_cases hi : i.val = 0
      · simp [hi]
      · by_cases hj : j.val = 0 <;> simp [hi, hj]
    lag := fun _ _ ↦ 0
    lag_nonneg := fun _ _ ↦ le_rfl
    tau := fun a b ↦ if a = b then 0 else 10
    tau_nonneg := fun a b ↦ by split_ifs <;> norm_num
    tau_self := fun _ ↦ by simp
    tauEmpty := fun _ _ ↦ 0
    tauEmpty_nonneg := fun _ _ ↦ le_rfl
    numVehicles := 1
    vehInitCell := fun _ ↦ 0
  }
  let o00 : OpId inst := ⟨0, ⟨0, by simp [inst]⟩⟩
  let o10 : OpId inst := ⟨1, ⟨0, by simp [inst]⟩⟩
  let o11 : OpId inst := ⟨1, ⟨1, by simp [inst]⟩⟩
  have h01 : o00 ≠ o10 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o00, o10] at this
  have h02 : o00 ≠ o11 := by
    intro h; have := congrArg (fun x ↦ x.job.val) h; simp [inst, o00, o11] at this
  have h12 : o10 ≠ o11 := by
    intro h; have := congrArg (fun x ↦ x.idx.val) h; simp [o10, o11] at this
  let s1 := commitSameCellState inst (rootState inst) o00 1
  have hstep01 : Step inst (rootState inst) s1 :=
    Step.commitZero (rootState inst) 0 (by simp [inst]) 1 (by simp [inst])
      (rootState_opStatus inst o00)
      ((not_isMchReserved_iff inst _ 1).mpr fun q ↦
        isInTransitOn_uncommitted inst _ 1 q (rootState_opStatus _ _))
  have hs1_00 : s1.opStatus o00 = .realized 1 0 100 := by
    simp [s1, commitSameCellState_opStatus, inst, o00]
  have hs1_o10 : s1.opStatus o10 = .uncommitted := by
    simp [s1, commitSameCellState_opStatus, h01.symm]
  have hs1_m0 : ¬ IsMchReserved inst s1 0 := by
    rw [not_isMchReserved_iff]
    intro q
    by_cases hq : q = o00
    · subst hq; exact isInTransitOn_realized inst s1 0 1 o00 0 100 hs1_00
    · exact isInTransitOn_uncommitted inst s1 0 q
        (by simp [s1, commitSameCellState_opStatus, hq])
  let s2 := commitSameCellState inst s1 o10 0
  have hstep12 : Step inst s1 s2 :=
    Step.commitZero s1 1 (by simp [inst]) 0 (by simp [inst]) hs1_o10 hs1_m0
  have hs2_o10 : s2.opStatus o10 = .realized 0 0 1 := by
    simp [s2, commitSameCellState_opStatus, s1, commitSameCellState_jobReady,
      commitSameCellState_mchBusy, inst, o00, o10]
  have hs2_o11 : s2.opStatus o11 = .uncommitted := by
    simp [s2, s1, commitSameCellState_opStatus, h12.symm, h02.symm]
  have hs2_m1 : ¬ IsMchReserved inst s2 1 := by
    rw [not_isMchReserved_iff]
    intro q
    by_cases hq1 : q = o10
    · subst hq1; exact isInTransitOn_realized inst s2 1 0 o10 0 1 hs2_o10
    · by_cases hq0 : q = o00
      · subst hq0
        have hr : s2.opStatus o00 = .realized 1 0 100 := by
          simp [s2, commitSameCellState_opStatus, hq1, hs1_00]
        exact isInTransitOn_realized inst s2 1 1 o00 0 100 hr
      · exact isInTransitOn_uncommitted inst s2 1 q
          (by simp [s2, s1, commitSameCellState_opStatus, hq1, hq0])
  let s3 := commitInTransitState inst s2 o11 1 (inst.cell 0)
  have hstep23 : Step inst s2 s3 :=
    Step.commitSuccInTransit s2 1 0 (by simp [inst]) 1 0 0 1 (by simp [inst]) hs2_o11 hs2_m1
      hs2_o10 (by decide)
  have hr3 : IsReachable inst s3 :=
    (((isReachable_root inst).step hstep01).step hstep12).step hstep23
  have hs3_o00 : s3.opStatus o00 = .realized 1 0 100 := by
    simp [s3, commitInTransitState_opStatus, h02, s2, commitSameCellState_opStatus, h01, hs1_00]
  have hs3_o10 : s3.opStatus o10 = .realized 0 0 1 := by
    simp [s3, commitInTransitState_opStatus, h12, hs2_o10]
  have hs3_o11 : s3.opStatus o11 = .inTransitUnserved 1 0 100 115 := by
    have hb2 : s2.mchBusy 1 = 100 := by
      simp [s2, s1, commitSameCellState_mchBusy, inst, o00]
    have hj2 : s2.jobReady 1 = 1 := by
      simp [s2, commitSameCellState_jobReady, s1, commitSameCellState_jobReady,
        commitSameCellState_mchBusy, inst, o00, o10]
    simp only [s3, commitInTransitState_opStatus, ↓reduceIte,
      OpStatus.inTransitUnserved.injEq, true_and]
    rw [hb2, hj2]
    norm_num [inst, o11]
  have hB_ge : 115 ≤ boltBound inst s3 := by
    have hc : chainFloor inst s3 o11 = 115 :=
      chainFloor_inTransitUnserved inst s3 o11 1 0 100 115 hs3_o11
    rw [boltBound_def, boltBoundWith_def]
    linarith [hc ▸ chainFloor_le_bChain inst s3 o11,
      le_max_left (bChain inst s3)
        (max (if true then bMch inst s3 else 0)
             (if true ∧ 0 < inst.numVehicles then bVeh inst s3 else 0))]
  let π : Schedule inst := {
    machine := fun o ↦ if o = o10 then 0 else 1
    start := fun o ↦ if o = o11 then 100 else 0
    vehSeq := fun _ ↦ [o11]
    emptyStart := fun _ ↦ 90
    depart := fun _ ↦ 90
  }
  have ho_cases : ∀ o : OpId inst, o = o00 ∨ o = o10 ∨ o = o11 := by
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp [inst] at hi
    interval_cases i
    · dsimp [inst] at hj
      interval_cases j
      left; ext <;> rfl
    · dsimp [inst] at hj
      interval_cases j
      · right; left; ext <;> rfl
      · right; right; ext <;> rfl
  have hp00 : predOp? inst o00 = none := predOp?_zero inst _ _
  have hp10 : predOp? inst o10 = none := predOp?_zero inst _ _
  have hp11 : predOp? inst o11 = some o10 := predOp?_succ inst _ 0 _
  have hm00 : π.machine o00 = 1 := by simp [π, h01]
  have hm10 : π.machine o10 = 0 := by simp [π]
  have hm11 : π.machine o11 = 1 := by simp [π, h12.symm]
  have hs00 : π.start o00 = 0 := by simp [π, h02]
  have hs10 : π.start o10 = 0 := by simp [π, h12]
  have hs11 : π.start o11 = 100 := by simp [π]
  have hπ : π ∈ DisjunctiveClass inst s3 := by
    rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro o
      rcases ho_cases o with rfl | rfl | rfl
      · rw [hm00]; simp [inst, o00]
      · rw [hm10]; simp [inst, o10]
      · rw [hm11]; simp [inst, o11]
    · intro o
      dsimp [π]; split_ifs <;> norm_num
    · intro o₁ o₂ hne hm
      rcases ho_cases o₁ with rfl | rfl | rfl <;>
        rcases ho_cases o₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [hm00, hm10] at hm; simp at hm
      · left; rw [completion_def, hm00, hs00, hs11]; simp [inst, o00]
      · rw [hm10, hm00] at hm; simp at hm
      · exact absurd rfl hne
      · rw [hm10, hm11] at hm; simp at hm
      · right; rw [completion_def, hm00, hs00, hs11]; simp [inst, o00]
      · rw [hm11, hm10] at hm; simp at hm
      · exact absurd rfl hne
    · intro o p hp
      rcases ho_cases o with rfl | rfl | rfl
      · rw [hp00] at hp; simp at hp
      · rw [hp10] at hp; simp at hp
      · rw [hp11, Option.some.injEq] at hp; subst hp
        rw [hm10, hm11]
        have hc : inst.cell 0 ≠ inst.cell 1 := by decide
        refine ⟨fun h ↦ absurd h hc, fun _ ↦ ?_⟩
        refine ⟨?_, ?_⟩
        · rw [completion_def, hm10, hs10]; dsimp [π, inst, o10]; norm_num
        · rw [arrival_def, pickupCell_def, hp11]
          dsimp [π]
          simp [h12.symm, inst]
          norm_num
    · intro v; simp [π]
    · intro v₁ v₂ hne; fin_cases v₁; fin_cases v₂; exact absurd rfl hne
    · intro o
      rcases ho_cases o with rfl | rfl | rfl
      · simp [π, h02, needsTransport_def, hp00]
      · simp [π, h12, needsTransport_def, hp10]
      · simp [π, h12.symm, needsTransport_def, hp11, inst]
    · intro v
      simp [π, isVehSeqValid_cons, isVehSeqValid_nil, arrival_def, pickupCell_def,
        hp11, inst, h12.symm]
    · intro o m st comp ho
      rcases ho_cases o with rfl | rfl | rfl
      · rw [hs3_o00, OpStatus.realized.injEq] at ho
        rcases ho with ⟨rfl, rfl, rfl⟩
        exact ⟨hm00, hs00⟩
      · rw [hs3_o10, OpStatus.realized.injEq] at ho
        rcases ho with ⟨rfl, rfl, rfl⟩
        exact ⟨hm10, hs10⟩
      · rw [hs3_o11] at ho; simp at ho
    · intro o m a rel cHat ho
      rcases ho_cases o with rfl | rfl | rfl
      · rw [hs3_o00] at ho; simp at ho
      · rw [hs3_o10] at ho; simp at ho
      · rw [hs3_o11, OpStatus.inTransitUnserved.injEq] at ho
        rcases ho with ⟨rfl, rfl, rfl, rfl⟩
        exact hm11
    · intro o m a rel cHat v z emptySt dep arr comp ho
      rcases ho_cases o with rfl | rfl | rfl
      · rw [hs3_o00] at ho; simp at ho
      · rw [hs3_o10] at ho; simp at ho
      · rw [hs3_o11] at ho; simp at ho
    · intro v o ho _
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hvf : s3.vehFree 0 = 0 := by
        simp [s3, s2, s1, commitInTransitState_vehFree, commitSameCellState_vehFree]
      rw [hvf]
      dsimp [π]; norm_num
  have hlast0 : lastOpOfJob inst ⟨0, by decide⟩ = o00 := by
    rw [lastOpOfJob_def]; ext <;> rfl
  have hlast1 : lastOpOfJob inst ⟨1, by decide⟩ = o11 := by
    rw [lastOpOfJob_def]; ext <;> rfl
  have hc0 : completion inst π o00 = 100 := by
    rw [completion_def, hm00, hs00]; simp [inst, o00]
  have hc1 : completion inst π o11 = 105 := by
    rw [completion_def, hm11, hs11]; simp [inst, o11]; norm_num
  have hmakespan : makespan inst π = 105 := by
    apply le_antisymm
    · rw [makespan_def, Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · rw [hlast0, hc0]; norm_num
      · rw [hlast1, hc1]
    · have hle := completion_last_le_makespan inst π ⟨1, by decide⟩
      rwa [hlast1, hc1] at hle
  exact ⟨inst, s3, π, hr3, hπ, by linarith⟩

end Papers.arxiv_2610_22433
