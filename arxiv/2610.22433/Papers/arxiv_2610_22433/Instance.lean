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

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# FJSP-TL-T Problem Instances, Transport Tasks, and Delay-Semantics Taxonomy

Core mathematical definitions for deterministic flexible job-shop scheduling with machine-free
time lags and resource-coupled homogeneous fleet transport (`FJSP-TL-T`), together with static
processing/travel envelopes, type-pure eligibility groups, transport tasks, and the three-class
delay-semantics taxonomy.

## Main declarations

- `Papers.arxiv_2610_22433.JobShopInstance`, `Papers.arxiv_2610_22433.OpId`,
  `Papers.arxiv_2610_22433.predOp?`, `Papers.arxiv_2610_22433.lastOpOfJob`.
- `Papers.arxiv_2610_22433.minProc`, `Papers.arxiv_2610_22433.maxProc`,
  `Papers.arxiv_2610_22433.globalMinProc`, `Papers.arxiv_2610_22433.globalMaxProc`,
  `Papers.arxiv_2610_22433.rewardScale`.
- `Papers.arxiv_2610_22433.minTravel`, `Papers.arxiv_2610_22433.IsMandatoryMove`,
  `Papers.arxiv_2610_22433.IsTypePure`, `Papers.arxiv_2610_22433.eligGroups`.
- `Papers.arxiv_2610_22433.TransportTask`, `Papers.arxiv_2610_22433.DelayClass`.

## Source correspondence

- `problem.tex`, `theory.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Problem instances and operation indexing -/

/-- A deterministic flexible job-shop scheduling instance with machine-free post-operation time
lags and resource-coupled homogeneous vehicle transport (`FJSP-TL-T`). -/
@[ext]
structure JobShopInstance where
  /-- Number of jobs in the instance. -/
  numJobs : ℕ
  /-- Positivity of the job count. -/
  numJobs_pos : 0 < numJobs
  /-- Number of operations in each job's linear precedence chain. -/
  numOps : Fin numJobs → ℕ
  /-- Every job has at least one operation. -/
  numOps_pos : ∀ i, 0 < numOps i
  /-- Number of machines in the shop. -/
  numMachines : ℕ
  /-- Number of spatial cells (zones) in the shop layout. -/
  numCells : ℕ
  /-- Layout cell of each machine. -/
  cell : Fin numMachines → Fin numCells
  /-- Nonempty subset of machines eligible to process each operation. -/
  elig : (i : Fin numJobs) → Fin (numOps i) → Finset (Fin numMachines)
  /-- Every operation has at least one eligible machine. -/
  elig_nonempty : ∀ i j, (elig i j).Nonempty
  /-- Processing time of operation `(i, j)` on machine `m`. -/
  proc : (i : Fin numJobs) → Fin (numOps i) → Fin numMachines → ℝ
  /-- Processing times on eligible machines are strictly positive. -/
  proc_pos : ∀ i j m, m ∈ elig i j → 0 < proc i j m
  /-- Machine-free post-operation time lag after `(i, j)`. -/
  lag : (i : Fin numJobs) → Fin (numOps i) → ℝ
  /-- Machine-free lags are nonnegative. -/
  lag_nonneg : ∀ i j, 0 ≤ lag i j
  /-- Loaded vehicle travel time from cell `a` to cell `b`. -/
  tau : Fin numCells → Fin numCells → ℝ
  /-- Loaded travel times are nonnegative. -/
  tau_nonneg : ∀ a b, 0 ≤ tau a b
  /-- Intrazone loaded travel time vanishes. -/
  tau_self : ∀ a, tau a a = 0
  /-- Empty vehicle repositioning time from cell `a` to cell `b`. -/
  tauEmpty : Fin numCells → Fin numCells → ℝ
  /-- Empty repositioning times are nonnegative. -/
  tauEmpty_nonneg : ∀ a b, 0 ≤ tauEmpty a b
  /-- Number of vehicles in the homogeneous fleet. -/
  numVehicles : ℕ
  /-- Initial layout cell of each vehicle at time zero. -/
  vehInitCell : Fin numVehicles → Fin numCells

/-- An operation identifier `(job, idx)` within a `JobShopInstance`. -/
@[ext]
structure OpId (inst : JobShopInstance) where
  /-- Job index. -/
  job : Fin inst.numJobs
  /-- Position within the job's operation sequence. -/
  idx : Fin (inst.numOps job)
  deriving DecidableEq

/-- Equivalence between `OpId inst` and the dependent pair `Σ i, Fin (inst.numOps i)`. -/
def opIdEquivSigma (inst : JobShopInstance) :
    OpId inst ≃ Σ i : Fin inst.numJobs, Fin (inst.numOps i) where
  toFun o := ⟨o.job, o.idx⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma opIdEquivSigma_apply (inst : JobShopInstance) (o : OpId inst) :
    opIdEquivSigma inst o = ⟨o.job, o.idx⟩ := by rfl

@[simp]
lemma opIdEquivSigma_symm_apply (inst : JobShopInstance)
    (p : Σ i : Fin inst.numJobs, Fin (inst.numOps i)) :
    (opIdEquivSigma inst).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Finite type instance for `OpId inst`. -/
instance instFintypeOpId (inst : JobShopInstance) : Fintype (OpId inst) :=
  Fintype.ofEquiv _ (opIdEquivSigma inst).symm

/-- Nonemptiness of the finite set of all jobs. -/
lemma jobUniv_nonempty (inst : JobShopInstance) :
    (Finset.univ : Finset (Fin inst.numJobs)).Nonempty :=
  ⟨⟨0, inst.numJobs_pos⟩, Finset.mem_univ _⟩

/-- Nonemptiness of the finite set of all operations. -/
lemma opIdUniv_nonempty (inst : JobShopInstance) :
    (Finset.univ : Finset (OpId inst)).Nonempty :=
  ⟨⟨⟨0, inst.numJobs_pos⟩, ⟨0, inst.numOps_pos ⟨0, inst.numJobs_pos⟩⟩⟩, Finset.mem_univ _⟩

/-- Final operation `O_{i, n_i - 1}` of job `i`. -/
def lastOpOfJob (inst : JobShopInstance) (i : Fin inst.numJobs) : OpId inst :=
  ⟨i, ⟨inst.numOps i - 1, Nat.sub_lt (inst.numOps_pos i) zero_lt_one⟩⟩

lemma lastOpOfJob_def (inst : JobShopInstance) (i : Fin inst.numJobs) :
    lastOpOfJob inst i = ⟨i, ⟨inst.numOps i - 1, Nat.sub_lt (inst.numOps_pos i) zero_lt_one⟩⟩ :=
  by rfl

/-- Immediate job-chain predecessor of operation `o`, or `none` for the first operation. -/
def predOp? (inst : JobShopInstance) (o : OpId inst) : Option (OpId inst) :=
  match o with
  | ⟨_, ⟨0, _⟩⟩ => none
  | ⟨i, ⟨j + 1, h⟩⟩ => some ⟨i, ⟨j, Nat.lt_of_succ_lt h⟩⟩

@[simp]
lemma predOp?_zero (inst : JobShopInstance) (i : Fin inst.numJobs) (h : 0 < inst.numOps i) :
    predOp? inst ⟨i, ⟨0, h⟩⟩ = none := by rfl

@[simp]
lemma predOp?_succ (inst : JobShopInstance) (i : Fin inst.numJobs) (j : ℕ)
    (h : j + 1 < inst.numOps i) :
    predOp? inst ⟨i, ⟨j + 1, h⟩⟩ = some ⟨i, ⟨j, Nat.lt_of_succ_lt h⟩⟩ := by rfl

lemma predOp?_eq_some_iff (inst : JobShopInstance) {o p : OpId inst} :
    predOp? inst o = some p ↔
      ∃ (h : p.idx.val + 1 < inst.numOps p.job),
        o = ⟨p.job, ⟨p.idx.val + 1, h⟩⟩ := by
  rcases o with ⟨i, ⟨j, hj⟩⟩
  cases j with
  | zero =>
    constructor
    · intro h
      simp at h
    · rintro ⟨h, hEq⟩
      have hidx := congrArg (fun x : OpId inst ↦ x.idx.val) hEq
      simp at hidx
  | succ k =>
    simp only [predOp?_succ, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hj, rfl⟩
    · rintro ⟨h, hEq⟩
      rcases p with ⟨pi, ⟨pj, hpj⟩⟩
      have hi : i = pi := congrArg OpId.job hEq
      have hidx : k + 1 = pj + 1 := congrArg (fun x ↦ x.idx.val) hEq
      subst hi
      have hkp : k = pj := by omega
      subst hkp
      rfl

/-! ### Static processing envelopes, reward scale, and travel envelopes -/

/-- Minimum eligible processing time `p_min(o)` of operation `o`. -/
def minProc (inst : JobShopInstance) (o : OpId inst) : ℝ :=
  (inst.elig o.job o.idx).inf' (inst.elig_nonempty o.job o.idx) (inst.proc o.job o.idx)

lemma minProc_def (inst : JobShopInstance) (o : OpId inst) :
    minProc inst o =
      (inst.elig o.job o.idx).inf' (inst.elig_nonempty o.job o.idx) (inst.proc o.job o.idx) := by
  rfl

/-- Maximum eligible processing time `p_max(o)` of operation `o`. -/
def maxProc (inst : JobShopInstance) (o : OpId inst) : ℝ :=
  (inst.elig o.job o.idx).sup' (inst.elig_nonempty o.job o.idx) (inst.proc o.job o.idx)

lemma maxProc_def (inst : JobShopInstance) (o : OpId inst) :
    maxProc inst o =
      (inst.elig o.job o.idx).sup' (inst.elig_nonempty o.job o.idx) (inst.proc o.job o.idx) := by
  rfl

lemma minProc_le (inst : JobShopInstance) (o : OpId inst) {m : Fin inst.numMachines}
    (hm : m ∈ inst.elig o.job o.idx) :
    minProc inst o ≤ inst.proc o.job o.idx m :=
  Finset.inf'_le _ hm

lemma minProc_pos (inst : JobShopInstance) (o : OpId inst) :
    0 < minProc inst o := by
  rw [minProc_def, Finset.lt_inf'_iff]
  intro m hm
  exact inst.proc_pos o.job o.idx m hm

lemma le_maxProc (inst : JobShopInstance) (o : OpId inst) {m : Fin inst.numMachines}
    (hm : m ∈ inst.elig o.job o.idx) :
    inst.proc o.job o.idx m ≤ maxProc inst o :=
  Finset.le_sup' _ hm

lemma minProc_le_maxProc (inst : JobShopInstance) (o : OpId inst) :
    minProc inst o ≤ maxProc inst o := by
  obtain ⟨m, hm⟩ := inst.elig_nonempty o.job o.idx
  exact (minProc_le inst o hm).trans (le_maxProc inst o hm)

/-- Global minimum eligible processing time `\underline{p}` across all operations. -/
def globalMinProc (inst : JobShopInstance) : ℝ :=
  (Finset.univ : Finset (OpId inst)).inf' (opIdUniv_nonempty inst) (minProc inst)

lemma globalMinProc_def (inst : JobShopInstance) :
    globalMinProc inst =
      (Finset.univ : Finset (OpId inst)).inf' (opIdUniv_nonempty inst) (minProc inst) := by
  rfl

/-- Global maximum eligible processing time `\overline{p}` across all operations. -/
def globalMaxProc (inst : JobShopInstance) : ℝ :=
  (Finset.univ : Finset (OpId inst)).sup' (opIdUniv_nonempty inst) (maxProc inst)

lemma globalMaxProc_def (inst : JobShopInstance) :
    globalMaxProc inst =
      (Finset.univ : Finset (OpId inst)).sup' (opIdUniv_nonempty inst) (maxProc inst) := by
  rfl

lemma globalMinProc_le_globalMaxProc (inst : JobShopInstance) :
    globalMinProc inst ≤ globalMaxProc inst := by
  obtain ⟨o, ho⟩ := opIdUniv_nonempty inst
  exact (Finset.inf'_le (minProc inst) ho).trans
    ((minProc_le_maxProc inst o).trans (Finset.le_sup' (maxProc inst) ho))

/-- Instance-fixed positive reward scale
`\kappa = 1 / (\overline{p} - \underline{p} + \varepsilon)`. -/
noncomputable def rewardScale (inst : JobShopInstance) (ε : ℝ) : ℝ :=
  1 / (globalMaxProc inst - globalMinProc inst + ε)

lemma rewardScale_def (inst : JobShopInstance) (ε : ℝ) :
    rewardScale inst ε = 1 / (globalMaxProc inst - globalMinProc inst + ε) := by rfl

lemma rewardScale_pos (inst : JobShopInstance) {ε : ℝ} (hε : 0 < ε) :
    0 < rewardScale inst ε := by
  rw [rewardScale_def]
  have hle := globalMinProc_le_globalMaxProc inst
  exact one_div_pos.mpr (by linarith)

/-- Static minimal loaded-travel envelope `δ_min(o)` between eligible cells of `pred o` and `o`
(`0` for the first operation of a job). -/
def minTravel (inst : JobShopInstance) (o : OpId inst) : ℝ :=
  match predOp? inst o with
  | none => 0
  | some p =>
    ((inst.elig p.job p.idx) ×ˢ (inst.elig o.job o.idx)).inf'
      ((inst.elig_nonempty p.job p.idx).product (inst.elig_nonempty o.job o.idx))
      (fun mm ↦ inst.tau (inst.cell mm.1) (inst.cell mm.2))

lemma minTravel_def (inst : JobShopInstance) (o : OpId inst) :
    minTravel inst o =
      match predOp? inst o with
      | none => 0
      | some p =>
        ((inst.elig p.job p.idx) ×ˢ (inst.elig o.job o.idx)).inf'
          ((inst.elig_nonempty p.job p.idx).product (inst.elig_nonempty o.job o.idx))
          (fun mm ↦ inst.tau (inst.cell mm.1) (inst.cell mm.2)) := by
  rfl

@[simp]
lemma minTravel_zero (inst : JobShopInstance) (i : Fin inst.numJobs) (h : 0 < inst.numOps i) :
    minTravel inst ⟨i, ⟨0, h⟩⟩ = 0 := by rfl

lemma minTravel_nonneg (inst : JobShopInstance) (o : OpId inst) :
    0 ≤ minTravel inst o := by
  rw [minTravel_def]
  cases h : predOp? inst o with
  | none => exact le_rfl
  | some p =>
    rw [Finset.le_inf'_iff]
    intro mm _
    exact inst.tau_nonneg _ _

lemma minTravel_le (inst : JobShopInstance) {o p : OpId inst}
    (hp : predOp? inst o = some p) {m₁ m₂ : Fin inst.numMachines}
    (hm₁ : m₁ ∈ inst.elig p.job p.idx) (hm₂ : m₂ ∈ inst.elig o.job o.idx) :
    minTravel inst o ≤ inst.tau (inst.cell m₁) (inst.cell m₂) := by
  rw [minTravel_def, hp]
  exact Finset.inf'_le
    (f := fun mm : Fin inst.numMachines × Fin inst.numMachines ↦
      inst.tau (inst.cell mm.1) (inst.cell mm.2))
    (Finset.mem_product.mpr ⟨hm₁, hm₂⟩ : (m₁, m₂) ∈ inst.elig p.job p.idx ×ˢ inst.elig o.job o.idx)

lemma minTravel_eq_zero_of_same_cell (inst : JobShopInstance) {o p : OpId inst}
    (hp : predOp? inst o = some p) {m₁ m₂ : Fin inst.numMachines}
    (hm₁ : m₁ ∈ inst.elig p.job p.idx) (hm₂ : m₂ ∈ inst.elig o.job o.idx)
    (hcell : inst.cell m₁ = inst.cell m₂) :
    minTravel inst o = 0 := by
  have h1 : 0 ≤ minTravel inst o := minTravel_nonneg inst o
  have h2 : minTravel inst o ≤ inst.tau (inst.cell m₁) (inst.cell m₂) :=
    minTravel_le inst hp hm₁ hm₂
  rw [hcell, inst.tau_self] at h2
  linarith

/-- A transition into operation `o` is mandatory when its static minimal travel envelope is
strictly positive. -/
def IsMandatoryMove (inst : JobShopInstance) (o : OpId inst) : Prop :=
  0 < minTravel inst o

lemma isMandatoryMove_def (inst : JobShopInstance) (o : OpId inst) :
    IsMandatoryMove inst o = (0 < minTravel inst o) := by rfl

@[simp, grind =]
lemma isMandatoryMove_iff (inst : JobShopInstance) (o : OpId inst) :
    IsMandatoryMove inst o ↔ 0 < minTravel inst o := by rfl

lemma cell_ne_of_isMandatoryMove (inst : JobShopInstance) {o p : OpId inst}
    (hmand : IsMandatoryMove inst o) (hp : predOp? inst o = some p)
    {m₁ m₂ : Fin inst.numMachines}
    (hm₁ : m₁ ∈ inst.elig p.job p.idx) (hm₂ : m₂ ∈ inst.elig o.job o.idx) :
    inst.cell m₁ ≠ inst.cell m₂ := by
  intro hcell
  have hz := minTravel_eq_zero_of_same_cell inst hp hm₁ hm₂ hcell
  rw [isMandatoryMove_iff, hz] at hmand
  exact lt_irrefl 0 hmand

lemma exists_pred_of_isMandatoryMove (inst : JobShopInstance) {o : OpId inst}
    (hmand : IsMandatoryMove inst o) :
    ∃ p : OpId inst, predOp? inst o = some p := by
  rw [isMandatoryMove_iff, minTravel_def] at hmand
  cases hp : predOp? inst o with
  | none =>
    rw [hp] at hmand
    exact absurd hmand (lt_irrefl 0)
  | some p => exact ⟨p, rfl⟩

/-! ### Type-pure eligibility groups -/

/-- Type-pure machine eligibility: all machines eligible for an operation share one layout cell,
and any machine eligible for two operations induces identical eligibility sets. -/
def IsTypePure (inst : JobShopInstance) : Prop :=
  (∀ i j, ∀ m₁ ∈ inst.elig i j, ∀ m₂ ∈ inst.elig i j, inst.cell m₁ = inst.cell m₂) ∧
  (∀ i₁ j₁ i₂ j₂ m, m ∈ inst.elig i₁ j₁ → m ∈ inst.elig i₂ j₂ →
    inst.elig i₁ j₁ = inst.elig i₂ j₂)

lemma isTypePure_def (inst : JobShopInstance) :
    IsTypePure inst =
      ((∀ i j, ∀ m₁ ∈ inst.elig i j, ∀ m₂ ∈ inst.elig i j, inst.cell m₁ = inst.cell m₂) ∧
      (∀ i₁ j₁ i₂ j₂ m, m ∈ inst.elig i₁ j₁ → m ∈ inst.elig i₂ j₂ →
        inst.elig i₁ j₁ = inst.elig i₂ j₂)) := by rfl

@[simp, grind =]
lemma isTypePure_iff (inst : JobShopInstance) :
    IsTypePure inst ↔
      (∀ i j, ∀ m₁ ∈ inst.elig i j, ∀ m₂ ∈ inst.elig i j, inst.cell m₁ = inst.cell m₂) ∧
      (∀ i₁ j₁ i₂ j₂ m, m ∈ inst.elig i₁ j₁ → m ∈ inst.elig i₂ j₂ →
        inst.elig i₁ j₁ = inst.elig i₂ j₂) := by rfl

/-- Distinct eligibility groups of interchangeable parallel machines in the instance. -/
def eligGroups (inst : JobShopInstance) : Finset (Finset (Fin inst.numMachines)) :=
  Finset.univ.image (fun o : OpId inst ↦ inst.elig o.job o.idx)

lemma eligGroups_def (inst : JobShopInstance) :
    eligGroups inst = Finset.univ.image (fun o : OpId inst ↦ inst.elig o.job o.idx) := by rfl

lemma eligGroups_nonempty (inst : JobShopInstance) :
    (eligGroups inst).Nonempty :=
  (opIdUniv_nonempty inst).image _

lemma mem_eligGroups_of_op (inst : JobShopInstance) (o : OpId inst) :
    inst.elig o.job o.idx ∈ eligGroups inst :=
  Finset.mem_image.mpr ⟨o, Finset.mem_univ o, rfl⟩

lemma mem_eligGroups_nonempty (inst : JobShopInstance)
    {g : Finset (Fin inst.numMachines)} (hg : g ∈ eligGroups inst) :
    g.Nonempty := by
  rw [eligGroups_def, Finset.mem_image] at hg
  obtain ⟨o, _, rfl⟩ := hg
  exact inst.elig_nonempty o.job o.idx

lemma elig_eq_of_mem_eligGroups (inst : JobShopInstance) (hpure : IsTypePure inst)
    {g : Finset (Fin inst.numMachines)} (hg : g ∈ eligGroups inst)
    (o : OpId inst) {m : Fin inst.numMachines} (hm : m ∈ inst.elig o.job o.idx)
    (hmg : m ∈ g) :
    inst.elig o.job o.idx = g := by
  rw [eligGroups_def, Finset.mem_image] at hg
  obtain ⟨o₀, _, rfl⟩ := hg
  exact hpure.2 o.job o.idx o₀.job o₀.idx m hm hmg

lemma eligGroups_disjoint (inst : JobShopInstance) (hpure : IsTypePure inst)
    {g₁ g₂ : Finset (Fin inst.numMachines)} (hg₁ : g₁ ∈ eligGroups inst)
    (hg₂ : g₂ ∈ eligGroups inst) (hne : g₁ ≠ g₂) :
    Disjoint g₁ g₂ := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [eligGroups_def, Finset.mem_image] at hg₁ hg₂
  obtain ⟨o₁, _, rfl⟩ := hg₁
  obtain ⟨o₂, _, rfl⟩ := hg₂
  exact hne (hpure.2 o₁.job o₁.idx o₂.job o₂.idx m hm₁ hm₂)

/-! ### Transport tasks and the delay-semantics taxonomy -/

/-- A transport task `\rho = (i, a, b)` induced by an inter-cell job transition
`O_{i, j} \to O_{i, j+1}` between distinct cells `a ≠ b`. -/
@[ext]
structure TransportTask (inst : JobShopInstance) where
  /-- Operation receiving the transported job. -/
  op : OpId inst
  /-- Preceding operation in the job chain. -/
  predOp : OpId inst
  /-- Witness that `predOp` immediately precedes `op`. -/
  isPred : predOp? inst op = some predOp
  /-- Origin cell `a = loc(\mu_{i, j})`. -/
  originCell : Fin inst.numCells
  /-- Destination cell `b = loc(\mu_{i, j+1})`. -/
  destCell : Fin inst.numCells
  /-- Inter-cell requirement `a ≠ b`. -/
  cells_ne : originCell ≠ destCell
  /-- Time `C_{i, j} + \ell_{i, j}` when the job becomes ready for transport. -/
  jobReadyTime : ℝ
  /-- Release time `\max(\mathrm{jr}(i), b_m)` when the destination machine is committed. -/
  releaseTime : ℝ
  /-- The task is not released before the job is ready. -/
  jobReady_le_release : jobReadyTime ≤ releaseTime

/-- Loaded travel duration `\tau(a, b)` of a transport task. -/
def TransportTask.loadedDuration {inst : JobShopInstance} (ρ : TransportTask inst) : ℝ :=
  inst.tau ρ.originCell ρ.destCell

lemma TransportTask.loadedDuration_def {inst : JobShopInstance} (ρ : TransportTask inst) :
    ρ.loadedDuration = inst.tau ρ.originCell ρ.destCell := by rfl

lemma TransportTask.loadedDuration_nonneg {inst : JobShopInstance} (ρ : TransportTask inst) :
    0 ≤ ρ.loadedDuration :=
  inst.tau_nonneg ρ.originCell ρ.destCell

/-- Departure time `\max(w, \mathrm{release}(\rho))` of a vehicle free from `w`. -/
def TransportTask.emptyStartTime {inst : JobShopInstance} (ρ : TransportTask inst) (w : ℝ) : ℝ :=
  max w ρ.releaseTime

/-- Arrival time `\max(w, \mathrm{release}(\rho)) + \tau_e(z, a) + \tau(a, b)` at the
destination cell for a vehicle idle at cell `z` and free from `w`. -/
def TransportTask.arrivalTime {inst : JobShopInstance} (ρ : TransportTask inst)
    (z : Fin inst.numCells) (w : ℝ) : ℝ :=
  ρ.emptyStartTime w + inst.tauEmpty z ρ.originCell + ρ.loadedDuration

lemma TransportTask.arrivalTime_def {inst : JobShopInstance} (ρ : TransportTask inst)
    (z : Fin inst.numCells) (w : ℝ) :
    ρ.arrivalTime z w = max w ρ.releaseTime + inst.tauEmpty z ρ.originCell +
      inst.tau ρ.originCell ρ.destCell := by rfl

lemma TransportTask.release_add_loaded_le_arrivalTime {inst : JobShopInstance}
    (ρ : TransportTask inst) (z : Fin inst.numCells) (w : ℝ) :
    ρ.releaseTime + ρ.loadedDuration ≤ ρ.arrivalTime z w := by
  rw [TransportTask.arrivalTime_def, TransportTask.loadedDuration_def]
  have h1 : ρ.releaseTime ≤ max w ρ.releaseTime := le_max_right w ρ.releaseTime
  have h2 : 0 ≤ inst.tauEmpty z ρ.originCell := inst.tauEmpty_nonneg z ρ.originCell
  linarith

/-- Resource blocked during a mandatory scheduling delay. -/
inductive DelayBlockedResource where
  /-- Blocks only the job while releasing its prior machine immediately. -/
  | jobOnly
  /-- Blocks the machine without seizing a third transport resource. -/
  | machineOnly
  /-- Blocks the job and seizes a third fleet resource across the move. -/
  | jobAndThirdResource
  deriving DecidableEq

/-- Determinant of a mandatory delay's effective duration. -/
inductive DelayDurationSource where
  /-- Fixed directly by the problem instance. -/
  | instanceFixed
  /-- Fixed by the instance as a function of committed machine choices. -/
  | instanceAndChoices
  /-- Determined dynamically by the schedule of a shared third resource. -/
  | scheduleDetermined
  deriving DecidableEq

/-- Three-class taxonomy of mandatory scheduling delays. -/
inductive DelayClass where
  /-- Machine-free wait (post-operation curing, ponding, or drying lag `\ell_{ij}`). -/
  | machineFree
  /-- Machine-side wait (e.g., sequence-dependent machine setup). -/
  | machineSide
  /-- Resource-coupled wait (inter-cell vehicle transport in FJSP-TL-T). -/
  | resourceCoupled
  deriving DecidableEq

/-- Resource blocked by each delay-semantics class. -/
def DelayClass.blocks : DelayClass → DelayBlockedResource
  | .machineFree => .jobOnly
  | .machineSide => .machineOnly
  | .resourceCoupled => .jobAndThirdResource

/-- Duration determinant of each delay-semantics class. -/
def DelayClass.durationSource : DelayClass → DelayDurationSource
  | .machineFree => .instanceFixed
  | .machineSide => .instanceAndChoices
  | .resourceCoupled => .scheduleDetermined

@[simp]
lemma DelayClass.blocks_machineFree :
    DelayClass.machineFree.blocks = .jobOnly := by rfl

@[simp]
lemma DelayClass.blocks_machineSide :
    DelayClass.machineSide.blocks = .machineOnly := by rfl

@[simp]
lemma DelayClass.blocks_resourceCoupled :
    DelayClass.resourceCoupled.blocks = .jobAndThirdResource := by rfl

@[simp]
lemma DelayClass.durationSource_machineFree :
    DelayClass.machineFree.durationSource = .instanceFixed := by rfl

@[simp]
lemma DelayClass.durationSource_machineSide :
    DelayClass.machineSide.durationSource = .instanceAndChoices := by rfl

@[simp]
lemma DelayClass.durationSource_resourceCoupled :
    DelayClass.resourceCoupled.durationSource = .scheduleDetermined := by rfl

end Papers.arxiv_2610_22433
