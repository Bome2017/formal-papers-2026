module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_29690.PrefixAndRuntime
public import PaperLib.Optimization.Scheduling.CapacityWorkload
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MILP Formulation, Soundness, Strengthening Cuts, and Big-M Completeness

Formalization of the non-permutation flow shop mixed-integer linear programming (MILP) model with
secondary worker-group resources, prefix fixing, fencing constraints, and valid relaxation cuts
from Sections 3.1, 4.1, and Appendix B (`\label{app:milp}`, Equations `\eqref{eq:selection}`--
`\eqref{eq:cuts}`) of Roderich Wallrath, *Transformer-Based Flow Shop Scheduling Using
MILP-Generated Training Data* (`arXiv:2608.29690v1`).

- **Variables & MILP predicates**: `eligOps`, `prefixJobs`, `prefixMachineOps`, `FlowShopMILPVars`,
  `IsFlowShopMILPCore`, `SatisfiesStrengtheningCuts`, `IsPrefixFencedMILP`,
  `IsFlowShopMILPFeasible`, `selectedJobs`, `startTime`, `assignedOps`.
- **Main theorems**: `IsFlowShopMILPCore.validSchedule`, `validCuts_of_isFlowShopMILPCore`,
  `exists_isFlowShopMILPFeasible_of_validSchedule`, and `milp_fin3_nonvacuity_witness`.
- **Source erratum**: in Appendix B (`\eqref{eq:collapse}`), $C_{jm} \le H s_j \;\forall j, k$ has
  a machine-index typo ($m$ instead of $k$), formalized consistently as `v.C j k`.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. MILP decision variables, core constraints, strengthening cuts, and prefix fencing -/

section MILPDefinitions

/-- Set of pool operations `(j, k)` eligible for worker group `w` (`w ∈ elig j`), corresponding
to $\mathcal{O}_w = \{(j, k) : j \in \mathcal{P},\, k \in \mathcal{M},\, w \in W_j\}$. -/
def eligOps {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W)) (w : Fin W) :
    Finset (Fin N_pool × Fin M) :=
  Finset.univ.filter (fun o ↦ w ∈ elig o.1)

lemma eligOps_def {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W)) (w : Fin W) :
    eligOps (M := M) elig w =
      (Finset.univ : Finset (Fin N_pool × Fin M)).filter (fun o ↦ w ∈ elig o.1) := rfl

@[simp, grind =]
lemma mem_eligOps {N_pool M W : ℕ} {elig : Fin N_pool → Finset (Fin W)} {w : Fin W}
    {o : Fin N_pool × Fin M} : o ∈ eligOps elig w ↔ w ∈ elig o.1 := by simp [eligOps]

/-- Finset of pool jobs appearing in an operation-token prefix `xs`. -/
def prefixJobs {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) : Finset (Fin N_pool) :=
  (xs.map Prod.fst).toFinset

lemma prefixJobs_def {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    prefixJobs xs = (xs.map Prod.fst).toFinset := rfl

@[simp, grind =]
lemma mem_prefixJobs {N_pool M W : ℕ} {xs : List (OpToken N_pool M W)} {j : Fin N_pool} :
    j ∈ prefixJobs xs ↔ ∃ tok ∈ xs, tok.1 = j := by simp [prefixJobs]

/-- Finset of `(job, machine)` operations fixed by an operation-token prefix `xs`. -/
def prefixMachineOps {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    Finset (Fin N_pool × Fin M) :=
  (xs.map (fun tok ↦ (tok.1, tok.2.1))).toFinset

lemma prefixMachineOps_def {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    prefixMachineOps xs = (xs.map (fun tok ↦ (tok.1, tok.2.1))).toFinset := rfl

@[simp, grind =]
lemma mem_prefixMachineOps {N_pool M W : ℕ} {xs : List (OpToken N_pool M W)}
    {o : Fin N_pool × Fin M} :
    o ∈ prefixMachineOps xs ↔ ∃ tok ∈ xs, tok.1 = o.1 ∧ tok.2.1 = o.2 := by
  simp [prefixMachineOps, Prod.ext_iff]

/-- Decision-variable assignment for the non-permutation flow shop MILP with secondary resources
(Appendix B). -/
structure FlowShopMILPVars (N_pool M W : ℕ) where
  /-- Binary job-selection variable `s j ∈ {0, 1}` indicating whether pool job `j` is selected. -/
  s : Fin N_pool → ℝ
  /-- Nonnegative completion time `C j k ≥ 0` of job `j` on machine `k`. -/
  C : Fin N_pool → Fin M → ℝ
  /-- Binary machine-precedence indicator `y i j k ∈ {0, 1}` (`1` if `i` precedes `j` on `k`). -/
  y : Fin N_pool → Fin N_pool → Fin M → ℝ
  /-- Binary worker-group assignment `a j k w ∈ {0, 1}` (`1` if `(j, k)` uses group `w`). -/
  a : Fin N_pool → Fin M → Fin W → ℝ
  /-- Binary operation non-overlap precedence `δ o q ∈ {0, 1}` (`1` if `o` finishes before `q`). -/
  δ : (Fin N_pool × Fin M) → (Fin N_pool × Fin M) → ℝ
  /-- Nonnegative makespan `Cmax ≥ 0`. -/
  Cmax : ℝ

/-- Core MILP feasibility predicate encoding variable domains and Equations `\eqref{eq:selection}`
through `\eqref{eq:makespan}` in Appendix B. -/
structure IsFlowShopMILPCore {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (N : ℕ) (J_pre : Finset (Fin N_pool))
    (H : ℝ) (v : FlowShopMILPVars N_pool M W) : Prop where
  /-- Binary integrality of job-selection variables `v.s j`. -/
  s_binary : ∀ j : Fin N_pool, Optimization.IsBinary (v.s j)
  /-- Binary integrality of machine-precedence variables `v.y i j k`. -/
  y_binary : ∀ (i j : Fin N_pool) (k : Fin M), Optimization.IsBinary (v.y i j k)
  /-- Binary integrality of worker-assignment variables `v.a j k w`. -/
  a_binary : ∀ (j : Fin N_pool) (k : Fin M) (w : Fin W), Optimization.IsBinary (v.a j k w)
  /-- Binary integrality of cross-machine non-overlap variables `v.δ o q`. -/
  δ_binary : ∀ o q : Fin N_pool × Fin M, Optimization.IsBinary (v.δ o q)
  /-- Nonnegativity of operation completion times `v.C j k`. -/
  C_nonneg : ∀ (j : Fin N_pool) (k : Fin M), 0 ≤ v.C j k
  /-- Nonnegativity of makespan `v.Cmax`. -/
  Cmax_nonneg : 0 ≤ v.Cmax
  /-- Eq. `\eqref{eq:selection}`: exactly `N` pool jobs are selected. -/
  sum_s : ∑ j : Fin N_pool, v.s j = (N : ℝ)
  /-- Eq. `\eqref{eq:selection}`: every prefix job `j ∈ J_pre` is selected. -/
  s_pre : ∀ j ∈ J_pre, v.s j = 1
  /-- Eq. `\eqref{eq:flow}` (first machine): `p j 0 * s j ≤ C j 0`. -/
  flow_zero : ∀ (j : Fin N_pool) (hM : 0 < M), p j ⟨0, hM⟩ * v.s j ≤ v.C j ⟨0, hM⟩
  /-- Eq. `\eqref{eq:flow}` (subsequent machines): `C j k + p j (k + 1) - H * (1 - s j) ≤
  C j (k + 1)`. -/
  flow_succ : ∀ (j : Fin N_pool) (k : ℕ) (hk : k + 1 < M),
    v.C j ⟨k, Nat.lt_of_succ_lt hk⟩ + p j ⟨k + 1, hk⟩ - H * (1 - v.s j) ≤ v.C j ⟨k + 1, hk⟩
  /-- Eq. `\eqref{eq:collapse}`: unselected jobs collapse to `v.C j k ≤ H * v.s j`. -/
  collapse : ∀ (j : Fin N_pool) (k : Fin M), v.C j k ≤ H * v.s j
  /-- Eq. `\eqref{eq:disjunctive}`: big-M machine precedence between distinct jobs `i ≠ j`. -/
  disjunctive : ∀ (i j : Fin N_pool) (k : Fin M),
    i ≠ j → v.C i k ≤ v.C j k - p j k + H * (1 - v.y i j k)
  /-- Eq. `\eqref{eq:eitheror}`: either `i` precedes `j` or `j` precedes `i` on `k` when
  selected. -/
  eitheror : ∀ (i j : Fin N_pool) (k : Fin M),
    i < j → v.s i + v.s j - 1 ≤ v.y i j k + v.y j i k
  /-- Eq. `\eqref{eq:assign}`: eligible worker-group assignments for `(j, k)` sum to `v.s j`. -/
  assign_sum : ∀ (j : Fin N_pool) (k : Fin M), ∑ w ∈ elig j, v.a j k w = v.s j
  /-- Eq. `\eqref{eq:assign}`: ineligible worker groups receive zero assignment. -/
  assign_out : ∀ (j : Fin N_pool) (k : Fin M) (w : Fin W), w ∉ elig j → v.a j k w = 0
  /-- Eq. `\eqref{eq:deltalink}`: big-M non-overlap linking for distinct operations `o ≠ q`. -/
  deltalink : ∀ o q : Fin N_pool × Fin M,
    o ≠ q → v.C o.1 o.2 ≤ v.C q.1 q.2 - p q.1 q.2 + H * (1 - v.δ o q)
  /-- Eq. `\eqref{eq:capacity}`: `(cap w + 1)`-subset separation cut for worker group `w`. -/
  capacity : ∀ (w : Fin W) (Q : Finset (Fin N_pool × Fin M)),
    Q ⊆ eligOps elig w → Q.card = cap w + 1 →
    (∑ o ∈ Q, ∑ q ∈ Q.erase o, (v.δ o q + v.δ q o)) ≥ (∑ o ∈ Q, v.a o.1 o.2 w) - (cap w : ℝ)
  /-- Eq. `\eqref{eq:makespan}`: makespan bounds the last-machine completion time of every job. -/
  makespan : ∀ (j : Fin N_pool) (hM : 0 < M),
    v.C j ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ ≤ v.Cmax

/-- Strengthening valid inequalities (Eq. `\eqref{eq:cuts}`) bounding `v.Cmax` below by the
total processing load on each machine `k` and the capacity-normalized load on each worker group
`w`. -/
def SatisfiesStrengtheningCuts {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (v : FlowShopMILPVars N_pool M W) : Prop :=
  (∀ k : Fin M, ∑ j : Fin N_pool, p j k * v.s j ≤ v.Cmax) ∧
    (∀ w : Fin W,
      (1 / (cap w : ℝ)) * ∑ o ∈ eligOps elig w, p o.1 o.2 * v.a o.1 o.2 w ≤ v.Cmax)

lemma satisfiesStrengtheningCuts_def {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (v : FlowShopMILPVars N_pool M W) :
    SatisfiesStrengtheningCuts elig cap p v =
      ((∀ k : Fin M, ∑ j : Fin N_pool, p j k * v.s j ≤ v.Cmax) ∧
        (∀ w : Fin W,
          (1 / (cap w : ℝ)) * ∑ o ∈ eligOps elig w, p o.1 o.2 * v.a o.1 o.2 w ≤ v.Cmax)) := rfl

@[simp, grind =]
lemma satisfiesStrengtheningCuts_iff {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {cap : Fin W → ℕ}
    {p : Fin N_pool → Fin M → ℝ} {v : FlowShopMILPVars N_pool M W} :
    SatisfiesStrengtheningCuts elig cap p v ↔
      (∀ k : Fin M, ∑ j : Fin N_pool, p j k * v.s j ≤ v.Cmax) ∧
        (∀ w : Fin W,
          (1 / (cap w : ℝ)) * ∑ o ∈ eligOps elig w, p o.1 o.2 * v.a o.1 o.2 w ≤ v.Cmax) :=
  Iff.rfl

/-- Prefix-enforcement and fencing constraints (Section 4.1 and Appendix B): fixing prefix
worker assignments `a`, prefix machine precedences `y`, and non-interleaving fencing between
prefix operations `(i, k)` and non-prefix operations `(j, k)` on each machine `k`. -/
structure IsPrefixFencedMILP {N_pool M W : ℕ} (xs : List (OpToken N_pool M W))
    (p : Fin N_pool → Fin M → ℝ) (H : ℝ) (v : FlowShopMILPVars N_pool M W) : Prop where
  /-- Prefix worker-group assignment fixing `v.a tok.1 tok.2.1 tok.2.2 = 1` for `tok ∈ xs`. -/
  prefix_assign : ∀ tok ∈ xs, v.a tok.1 tok.2.1 tok.2.2 = 1
  /-- Prefix machine-precedence fixing `v.y i₁ i₂ k = 1` for prefix positions `r₁ < r₂` on `k`. -/
  prefix_prec : ∀ (r₁ r₂ : Fin xs.length), r₁ < r₂ →
    (xs[r₁.val]).2.1 = (xs[r₂.val]).2.1 →
    v.y (xs[r₁.val]).1 (xs[r₂.val]).1 (xs[r₁.val]).2.1 = 1
  /-- Fencing constraint preventing non-prefix selected operations `(j, k)` from starting before
  prefix operations `(i, k)` complete on machine `k`. -/
  fencing : ∀ (i j : Fin N_pool) (k : Fin M),
    (i, k) ∈ prefixMachineOps xs → (j, k) ∉ prefixMachineOps xs →
    v.C i k ≤ v.C j k - p j k + H * (1 - v.s j)

/-- Full MILP feasibility combining core constraints `\eqref{eq:selection}`--`\eqref{eq:makespan}`
with the valid strengthening cuts `\eqref{eq:cuts}`. -/
def IsFlowShopMILPFeasible {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (N : ℕ) (J_pre : Finset (Fin N_pool))
    (H : ℝ) (v : FlowShopMILPVars N_pool M W) : Prop :=
  IsFlowShopMILPCore elig cap p N J_pre H v ∧ SatisfiesStrengtheningCuts elig cap p v

lemma isFlowShopMILPFeasible_def {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (N : ℕ) (J_pre : Finset (Fin N_pool))
    (H : ℝ) (v : FlowShopMILPVars N_pool M W) :
    IsFlowShopMILPFeasible elig cap p N J_pre H v =
      (IsFlowShopMILPCore elig cap p N J_pre H v ∧ SatisfiesStrengtheningCuts elig cap p v) := rfl

@[simp, grind =]
lemma isFlowShopMILPFeasible_iff {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {cap : Fin W → ℕ}
    {p : Fin N_pool → Fin M → ℝ} {N : ℕ} {J_pre : Finset (Fin N_pool)}
    {H : ℝ} {v : FlowShopMILPVars N_pool M W} :
    IsFlowShopMILPFeasible elig cap p N J_pre H v ↔
      IsFlowShopMILPCore elig cap p N J_pre H v ∧ SatisfiesStrengtheningCuts elig cap p v := Iff.rfl

/-- Finset of selected pool jobs `{j : Fin N_pool | v.s j = 1}`. -/
noncomputable def selectedJobs {N_pool M W : ℕ} (v : FlowShopMILPVars N_pool M W) :
    Finset (Fin N_pool) := by
  classical exact Finset.univ.filter (fun j ↦ v.s j = 1)

lemma selectedJobs_def {N_pool M W : ℕ} (v : FlowShopMILPVars N_pool M W) :
    selectedJobs v = by classical exact Finset.univ.filter (fun j ↦ v.s j = 1) := rfl

@[simp, grind =]
lemma mem_selectedJobs {N_pool M W : ℕ} {v : FlowShopMILPVars N_pool M W} {j : Fin N_pool} :
    j ∈ selectedJobs v ↔ v.s j = 1 := by classical simp [selectedJobs]

/-- Reconstructed operation start time `S j k = v.C j k - p j k`. -/
def startTime {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (v : FlowShopMILPVars N_pool M W) (j : Fin N_pool) (k : Fin M) : ℝ :=
  v.C j k - p j k

lemma startTime_def {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (v : FlowShopMILPVars N_pool M W) (j : Fin N_pool) (k : Fin M) :
    startTime p v j k = v.C j k - p j k := rfl

/-- Finset of eligible operations `(j, k)` assigned to worker group `w` (`v.a j k w = 1`). -/
noncomputable def assignedOps {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (v : FlowShopMILPVars N_pool M W) (w : Fin W) : Finset (Fin N_pool × Fin M) := by
  classical exact (eligOps elig w).filter (fun o ↦ v.a o.1 o.2 w = 1)

lemma assignedOps_def {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (v : FlowShopMILPVars N_pool M W) (w : Fin W) :
    assignedOps elig v w = by
      classical exact (eligOps elig w).filter (fun o ↦ v.a o.1 o.2 w = 1) := rfl

@[simp, grind =]
lemma mem_assignedOps {N_pool M W : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {v : FlowShopMILPVars N_pool M W} {w : Fin W} {o : Fin N_pool × Fin M} :
    o ∈ assignedOps elig v w ↔ w ∈ elig o.1 ∧ v.a o.1 o.2 w = 1 := by
  classical simp [assignedOps]

end MILPDefinitions

/-! ### 2. Soundness of the MILP core formulation -/

section Soundness

variable {N_pool M W : ℕ} {elig : Fin N_pool → Finset (Fin W)} {cap : Fin W → ℕ}
  {p : Fin N_pool → Fin M → ℝ} {N : ℕ} {J_pre : Finset (Fin N_pool)}
  {H : ℝ} {v : FlowShopMILPVars N_pool M W}

private lemma s_eq_ite_mem_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) (j : Fin N_pool) :
    v.s j = if j ∈ selectedJobs v then 1 else 0 := by
  split_ifs with hj
  · exact mem_selectedJobs.mp hj
  · exact (hv.s_binary j).eq_zero_of_ne_one (fun h1 ↦ hj (mem_selectedJobs.mpr h1))

private lemma completion_eq_zero_of_notMem_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) {j : Fin N_pool}
    (hj : j ∉ selectedJobs v) (k : Fin M) : v.C j k = 0 := by
  have hs0 := (hv.s_binary j).eq_zero_of_ne_one (fun h1 ↦ hj (mem_selectedJobs.mpr h1))
  have hcol := hv.collapse j k
  rw [hs0, mul_zero] at hcol
  exact le_antisymm hcol (hv.C_nonneg j k)

private lemma startTime_nonneg_of_mem_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) {j : Fin N_pool}
    (hj : j ∈ selectedJobs v) (k : Fin M) : 0 ≤ startTime p v j k := by
  have hs1 : v.s j = 1 := mem_selectedJobs.mp hj
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have h0 := hv.flow_zero j hm
    rw [hs1, mul_one] at h0; rw [startTime_def]; linarith
  | succ m =>
    have hsucc := hv.flow_succ j m hm
    rw [hs1, sub_self, mul_zero, sub_zero] at hsucc
    have hC0 := hv.C_nonneg j ⟨m, Nat.lt_of_succ_lt hm⟩
    rw [startTime_def]; linarith

private lemma completion_le_startTime_of_lt
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) (hp : ∀ j k, 0 < p j k)
    {j : Fin N_pool} (hj : j ∈ selectedJobs v) {k₁ k₂ : Fin M} (hk : k₁ < k₂) :
    v.C j k₁ ≤ startTime p v j k₂ := by
  have hs1 : v.s j = 1 := mem_selectedJobs.mp hj
  have hstep : ∀ (m : ℕ) (hm : m + 1 < M),
      v.C j ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ startTime p v j ⟨m + 1, hm⟩ := fun m hm ↦ by
    have hsucc := hv.flow_succ j m hm
    rw [hs1, sub_self, mul_zero, sub_zero] at hsucc
    rw [startTime_def]; linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  induction d generalizing k₂ with
  | zero =>
    have hk2_lt : k₁.val + 1 < M := by have := k₂.isLt; omega
    have hk2 : k₂ = ⟨k₁.val + 1, hk2_lt⟩ := Fin.ext (by omega)
    rw [hk2]; exact hstep k₁.val hk2_lt
  | succ d ih =>
    have hkm_lt : k₁.val + 1 + d < M := by have := k₂.isLt; omega
    have hk2_lt : k₁.val + 1 + d + 1 < M := by have := k₂.isLt; omega
    let km : Fin M := ⟨k₁.val + 1 + d, hkm_lt⟩
    have h1 := ih (k₂ := km) (Fin.lt_def.mpr (by dsimp [km]; omega)) rfl
    have h2 : startTime p v j km ≤ v.C j km := by rw [startTime_def]; linarith [hp j km]
    have h3 := hstep (k₁.val + 1 + d) hk2_lt
    have hk2 : k₂ = ⟨k₁.val + 1 + d + 1, hk2_lt⟩ := Fin.ext (by omega)
    rw [hk2]; exact h1.trans (h2.trans h3)

private lemma machine_disjoint_of_lt_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v)
    {i j : Fin N_pool} (hi : i ∈ selectedJobs v) (hj : j ∈ selectedJobs v)
    (hij : i < j) (k : Fin M) :
    Disjoint (Scheduling.execInterval (startTime p v i k) (p i k))
      (Scheduling.execInterval (startTime p v j k) (p j k)) := by
  have heo := hv.eitheror i j k hij
  rw [mem_selectedJobs.mp hi, mem_selectedJobs.mp hj] at heo
  rcases hv.y_binary i j k with hy1 | hy1
  · rcases hv.y_binary j i k with hy2 | hy2
    · exfalso; rw [hy1, hy2] at heo; norm_num at heo
    · have hdisj := hv.disjunctive j i k (ne_of_gt hij)
      rw [hy2, sub_self, mul_zero, add_zero] at hdisj
      refine (Scheduling.disjoint_execInterval_of_le ?_).symm
      rw [startTime_def, startTime_def]; linarith
  · have hdisj := hv.disjunctive i j k (ne_of_lt hij)
    rw [hy1, sub_self, mul_zero, add_zero] at hdisj
    refine Scheduling.disjoint_execInterval_of_le ?_
    rw [startTime_def, startTime_def]; linarith

private lemma existsUnique_assignedWorker_of_mem_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v)
    {j : Fin N_pool} (hj : j ∈ selectedJobs v) (k : Fin M) :
    ∃! w : Fin W, w ∈ elig j ∧ v.a j k w = 1 := by
  have hsum : ∑ w ∈ elig j, v.a j k w = 1 := by rw [hv.assign_sum j k, mem_selectedJobs.mp hj]
  have hex : ∃ w ∈ elig j, v.a j k w = 1 := by
    by_contra hno; push Not at hno
    have hzero := Finset.sum_eq_zero fun w hw ↦ (hv.a_binary j k w).eq_zero_of_ne_one (hno w hw)
    linarith
  obtain ⟨w₀, hw₀, ha₀⟩ := hex
  refine ⟨w₀, ⟨hw₀, ha₀⟩, fun w ⟨hw, ha⟩ ↦ ?_⟩
  by_contra hne
  have hsub : ({w, w₀} : Finset (Fin W)) ⊆ elig j :=
    Finset.insert_subset_iff.mpr ⟨hw, Finset.singleton_subset_iff.mpr hw₀⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ (hv.a_binary j k u).nonneg
  rw [Finset.sum_pair hne, ha, ha₀, hsum] at hle; linarith

private lemma assignedOps_respectsCapacity
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) (w : Fin W) :
    Scheduling.RespectsCapacity (assignedOps elig v w)
      (fun o ↦ startTime p v o.1 o.2) (fun o ↦ p o.1 o.2) (cap w) := by
  refine Scheduling.respectsCapacity_of_forall_card_succ fun Q hQA hQcard ↦ ?_
  have hsum_a : ∑ o ∈ Q, v.a o.1 o.2 w = (cap w : ℝ) + 1 := by
    have h1 : ∀ o ∈ Q, v.a o.1 o.2 w = 1 := fun o ho ↦ (mem_assignedOps.mp (hQA ho)).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hQcard]; push_cast; ring
  have hcap_ineq := hv.capacity w Q (hQA.trans (Finset.filter_subset _ _)) hQcard
  rw [hsum_a] at hcap_ineq
  have hex_pair : ∃ o ∈ Q, ∃ q ∈ Q.erase o, v.δ o q + v.δ q o ≠ 0 := by
    by_contra hno; push Not at hno
    have hzero : ∑ o ∈ Q, ∑ q ∈ Q.erase o, (v.δ o q + v.δ q o) = 0 :=
      Finset.sum_eq_zero fun o ho ↦ Finset.sum_eq_zero fun q hq ↦ hno o ho q hq
    linarith
  obtain ⟨o, hoQ, q, hqEr, hne0⟩ := hex_pair
  obtain ⟨hoq, hqQ⟩ := Finset.mem_erase.mp hqEr
  rcases hv.δ_binary o q with hδ1 | hδ1
  · rcases hv.δ_binary q o with hδ2 | hδ2
    · exact absurd (by rw [hδ1, hδ2, add_zero]) hne0
    · have hlink := hv.deltalink q o hoq
      rw [hδ2, sub_self, mul_zero, add_zero] at hlink
      refine ⟨q, hqQ, o, hoQ, hoq, ?_⟩; rw [startTime_def, startTime_def]; linarith
  · have hlink := hv.deltalink o q hoq.symm
    rw [hδ1, sub_self, mul_zero, add_zero] at hlink
    refine ⟨o, hoQ, q, hqQ, hoq.symm, ?_⟩; rw [startTime_def, startTime_def]; linarith

/-- **MILP Soundness Theorem**: every feasible solution `v` of `IsFlowShopMILPCore` under strictly
positive processing times induces a valid `N`-job non-permutation flow shop schedule extending
`J_pre` with non-overlapping machine intervals, unique eligible worker assignments, cumulative
worker capacity compliance `Scheduling.RespectsCapacity`, and completion times bounded by `v.Cmax`.
-/
theorem IsFlowShopMILPCore.validSchedule
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v)
    (hp : ∀ j k, 0 < p j k) (_hcap : ∀ w, 0 < cap w) :
    ((selectedJobs v).card = N ∧ J_pre ⊆ selectedJobs v) ∧
      ((∀ j ∈ selectedJobs v, ∀ k : Fin M, 0 ≤ startTime p v j k) ∧
        (∀ j ∉ selectedJobs v, ∀ k : Fin M, v.C j k = 0)) ∧
      (∀ j ∈ selectedJobs v, ∀ (k₁ k₂ : Fin M), k₁ < k₂ → v.C j k₁ ≤ startTime p v j k₂) ∧
      (∀ i ∈ selectedJobs v, ∀ j ∈ selectedJobs v, i ≠ j → ∀ k : Fin M,
        Disjoint (Scheduling.execInterval (startTime p v i k) (p i k))
          (Scheduling.execInterval (startTime p v j k) (p j k))) ∧
      (∀ j ∈ selectedJobs v, ∀ k : Fin M, ∃! w : Fin W, w ∈ elig j ∧ v.a j k w = 1) ∧
      (∀ w : Fin W, Scheduling.RespectsCapacity (assignedOps elig v w)
        (fun o ↦ startTime p v o.1 o.2) (fun o ↦ p o.1 o.2) (cap w)) ∧
      (∀ j ∈ selectedJobs v, ∀ (hM : 0 < M),
        v.C j ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ ≤ v.Cmax) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : ∑ j : Fin N_pool, v.s j = ((selectedJobs v).card : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ s_eq_ite_mem_selectedJobs hv j,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_injective (hsum.symm.trans hv.sum_s)
  · exact fun j hj ↦ mem_selectedJobs.mpr (hv.s_pre j hj)
  · exact fun j hj k ↦ startTime_nonneg_of_mem_selectedJobs hv hj k
  · exact fun j hj k ↦ completion_eq_zero_of_notMem_selectedJobs hv hj k
  · exact fun j hj k₁ k₂ hk ↦ completion_le_startTime_of_lt hv hp hj hk
  · intro i hi j hj hij k
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact machine_disjoint_of_lt_selectedJobs hv hi hj hlt k
    · exact absurd rfl hij
    · exact (machine_disjoint_of_lt_selectedJobs hv hj hi hgt k).symm
  · exact fun j hj k ↦ existsUnique_assignedWorker_of_mem_selectedJobs hv hj k
  · exact fun w ↦ assignedOps_respectsCapacity hv w
  · exact fun j _ hM ↦ hv.makespan j hM

end Soundness

/-! ### 3. Validity of the strengthening cuts (Equation `\eqref{eq:cuts}`) -/

section StrengtheningCuts

variable {N_pool M W : ℕ} {elig : Fin N_pool → Finset (Fin W)} {cap : Fin W → ℕ}
  {p : Fin N_pool → Fin M → ℝ} {N : ℕ} {J_pre : Finset (Fin N_pool)}
  {H : ℝ} {v : FlowShopMILPVars N_pool M W}

private lemma completion_le_Cmax_of_mem_selectedJobs
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) (hp : ∀ j k, 0 < p j k)
    {j : Fin N_pool} (hj : j ∈ selectedJobs v) (k : Fin M) : v.C j k ≤ v.Cmax := by
  have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
  let kLast : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hlt | heq
  · have h1 := completion_le_startTime_of_lt hv hp hj
      (Fin.lt_def.mpr (show k.val < kLast.val from hlt))
    have h2 : startTime p v j kLast ≤ v.C j kLast := by rw [startTime_def]; linarith [hp j kLast]
    exact h1.trans (h2.trans (hv.makespan j hM))
  · have hkeq : k = kLast := Fin.ext heq
    rw [hkeq]; exact hv.makespan j hM

private lemma mem_selectedJobs_of_mem_assignedOps
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v) {w : Fin W}
    {o : Fin N_pool × Fin M} (ho : o ∈ assignedOps elig v w) : o.1 ∈ selectedJobs v := by
  obtain ⟨hw, ha1⟩ := mem_assignedOps.mp ho
  rw [mem_selectedJobs]
  by_contra hne
  have hs0 := (hv.s_binary o.1).eq_zero_of_ne_one hne
  have hsum : ∑ u ∈ elig o.1, v.a o.1 o.2 u = 0 := by rw [hv.assign_sum o.1 o.2, hs0]
  have hle := Finset.single_le_sum (fun u _ ↦ (hv.a_binary o.1 o.2 u).nonneg) hw
  linarith

/-- **Validity of Strengthening Cuts (`\eqref{eq:cuts}`)**: every solution `v` of
`IsFlowShopMILPCore` under `0 < p j k` and `0 < cap w` automatically satisfies both the
per-machine workload cuts and the per-worker-group capacity-normalized workload cuts. -/
theorem validCuts_of_isFlowShopMILPCore
    (hv : IsFlowShopMILPCore elig cap p N J_pre H v)
    (hp : ∀ j k, 0 < p j k) (hcap : ∀ w, 0 < cap w) :
    SatisfiesStrengtheningCuts elig cap p v := by
  obtain ⟨_, ⟨hstart, _⟩, _, hmach, _, hwork, _⟩ := hv.validSchedule hp hcap
  refine ⟨fun k ↦ ?_, fun w ↦ ?_⟩
  · have hsum_eq : ∑ j : Fin N_pool, p j k * v.s j = ∑ j ∈ selectedJobs v, p j k := by
      have hterm : ∀ j : Fin N_pool,
          p j k * v.s j = if j ∈ selectedJobs v then p j k else 0 := fun j ↦ by
        rw [s_eq_ite_mem_selectedJobs hv j]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq]
    have hcap1 := Scheduling.respectsCapacity_one_iff_disjoint.mpr
      fun i hi j hj hij ↦ hmach i hi j hj hij k
    have hfin1 : ∀ j ∈ selectedJobs v, startTime p v j k + p j k ≤ v.Cmax := fun j hj ↦ by
      rw [startTime_def, sub_add_cancel]; exact completion_le_Cmax_of_mem_selectedJobs hv hp hj k
    simpa using Scheduling.sum_procTime_le_capacity_mul_makespan hv.Cmax_nonneg
      (fun j hj ↦ hstart j hj k) (fun j _ ↦ (hp j k).le) hfin1 hcap1
  · have hsum_eq :
        ∑ o ∈ eligOps elig w, p o.1 o.2 * v.a o.1 o.2 w =
          ∑ o ∈ assignedOps elig v w, p o.1 o.2 := by
      have hterm : ∀ o ∈ eligOps elig w,
          p o.1 o.2 * v.a o.1 o.2 w = if o ∈ assignedOps elig v w then p o.1 o.2 else 0 := by
        intro o ho
        by_cases ha : v.a o.1 o.2 w = 1
        · have hoa : o ∈ assignedOps elig v w := mem_assignedOps.mpr ⟨mem_eligOps.mp ho, ha⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hoa h), ha, mul_one]
        · have ha0 := (hv.a_binary o.1 o.2 w).eq_zero_of_ne_one ha
          have hoa : o ∉ assignedOps elig v w := fun hmem ↦ ha (mem_assignedOps.mp hmem).2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hoa), ha0, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, assignedOps_def,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [hsum_eq, one_div_mul_eq_div]
    refine Scheduling.div_capacity_le_makespan (hcap w) hv.Cmax_nonneg
      (fun o ho ↦ hstart o.1 (mem_selectedJobs_of_mem_assignedOps hv ho) o.2)
      (fun o _ ↦ (hp o.1 o.2).le) (fun o ho ↦ ?_) (hwork w)
    rw [startTime_def, sub_add_cancel]
    exact completion_le_Cmax_of_mem_selectedJobs hv hp
      (mem_selectedJobs_of_mem_assignedOps hv ho) o.2

end StrengtheningCuts

/-! ### 4. Big-M completeness of the MILP formulation -/

section Completeness

private lemma bigM_order_le {α : Type*} [DecidableEq α] {S : Finset α}
    {a b : α} {Sa Sb pa pb Cmax H : ℝ} (cond : Prop) [Decidable cond]
    (hcond : cond → Sa + pa ≤ Sb) (hpa : 0 < pa) (hpb : 0 < pb)
    (hSa_nonneg : a ∈ S → 0 ≤ Sa) (hSb_nonneg : b ∈ S → 0 ≤ Sb)
    (hSa_off : a ∉ S → Sa = 0) (hSb_off : b ∉ S → Sb = 0)
    (hfin_a : a ∈ S → Sa + pa ≤ Cmax) (hCmax : 0 ≤ Cmax) (hHp_b : Cmax + pb ≤ H) :
    (if a ∈ S then Sa + pa else 0) ≤
      (if b ∈ S then Sb + pb else 0) - pb + H * (1 - if cond then 1 else 0) := by
  by_cases ha : a ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    by_cases hb : b ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      split_ifs with hord
      · linarith [hcond hord]
      · have := hfin_a ha; have := hSb_nonneg hb; linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      split_ifs with hord
      · exfalso; have := hSb_off hb; have := hSa_nonneg ha; linarith [hcond hord]
      · have := hfin_a ha; linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    by_cases hb : b ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      split_ifs with hord <;> linarith [hSb_nonneg hb]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      split_ifs with hord
      · exfalso; have := hSa_off ha; have := hSb_off hb; linarith [hcond hord]
      · linarith

/-- **Big-M Completeness Theorem**: any valid `N`-job non-permutation flow shop schedule
`(S, S_op, w_op, Cmax)` extending `prefixJobs xs` with horizon `Cmax + p j k ≤ H` and prefix-fencing
consistency lifts to an explicit binary MILP solution `v : FlowShopMILPVars N_pool M W` satisfying
`IsFlowShopMILPFeasible` and `IsPrefixFencedMILP` with `v.Cmax = Cmax`. -/
theorem exists_isFlowShopMILPFeasible_of_validSchedule {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (cap : Fin W → ℕ)
    (p : Fin N_pool → Fin M → ℝ) (N : ℕ) (xs : List (OpToken N_pool M W))
    (H Cmax : ℝ) (S : Finset (Fin N_pool))
    (S_op : Fin N_pool → Fin M → ℝ) (w_op : Fin N_pool → Fin M → Fin W)
    (hp : ∀ j k, 0 < p j k) (hcap : ∀ w, 0 < cap w)
    (hS_card : S.card = N) (hS_pre : prefixJobs xs ⊆ S)
    (hS_start_nonneg : ∀ j ∈ S, ∀ k : Fin M, 0 ≤ S_op j k)
    (hS_off : ∀ j ∉ S, ∀ k : Fin M, S_op j k = 0)
    (hw_elig : ∀ j ∈ S, ∀ k : Fin M, w_op j k ∈ elig j)
    (hCmax_nonneg : 0 ≤ Cmax) (hH : Cmax ≤ H) (hHp : ∀ j k, Cmax + p j k ≤ H)
    (hflow : ∀ j ∈ S, ∀ (k₁ k₂ : Fin M), k₁ < k₂ → S_op j k₁ + p j k₁ ≤ S_op j k₂)
    (hmach : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : Fin M,
      Disjoint (Scheduling.execInterval (S_op i k) (p i k))
        (Scheduling.execInterval (S_op j k) (p j k)))
    (hwork : ∀ w : Fin W, Scheduling.RespectsCapacity
      (Finset.univ.filter (fun o : Fin N_pool × Fin M ↦ o.1 ∈ S ∧ w_op o.1 o.2 = w))
      (fun o ↦ S_op o.1 o.2) (fun o ↦ p o.1 o.2) (cap w))
    (hfin : ∀ j ∈ S, ∀ k : Fin M, S_op j k + p j k ≤ Cmax)
    (hpre_w : ∀ tok ∈ xs, w_op tok.1 tok.2.1 = tok.2.2)
    (hpre_ord : ∀ (r₁ r₂ : Fin xs.length), r₁ < r₂ →
      (xs[r₁.val]).2.1 = (xs[r₂.val]).2.1 →
      S_op (xs[r₁.val]).1 (xs[r₁.val]).2.1 + p (xs[r₁.val]).1 (xs[r₁.val]).2.1 ≤
        S_op (xs[r₂.val]).1 (xs[r₁.val]).2.1)
    (hfence : ∀ (i j : Fin N_pool) (k : Fin M),
      (i, k) ∈ prefixMachineOps xs → (j, k) ∉ prefixMachineOps xs → j ∈ S →
      S_op i k + p i k ≤ S_op j k) :
    ∃ v : FlowShopMILPVars N_pool M W,
      v.Cmax = Cmax ∧
        IsFlowShopMILPFeasible elig cap p N (prefixJobs xs) H v ∧
        IsPrefixFencedMILP xs p H v := by
  classical
  let v : FlowShopMILPVars N_pool M W :=
    { s := fun j ↦ if j ∈ S then 1 else 0
      C := fun j k ↦ if j ∈ S then S_op j k + p j k else 0
      y := fun i j k ↦ if i ≠ j ∧ S_op i k + p i k ≤ S_op j k then 1 else 0
      a := fun j k w ↦ if j ∈ S ∧ w_op j k = w then 1 else 0
      δ := fun o q ↦ if o ≠ q ∧ S_op o.1 o.2 + p o.1 o.2 ≤ S_op q.1 q.2 then 1 else 0
      Cmax := Cmax }
  have hC_le_Cmax : ∀ j k, v.C j k ≤ Cmax := fun j k ↦ by
    dsimp [v]; split_ifs with hj
    · exact hfin j hj k
    · exact hCmax_nonneg
  have hcore : IsFlowShopMILPCore elig cap p N (prefixJobs xs) H v := by
    refine
      { s_binary := fun j ↦ Optimization.isBinary_ite (j ∈ S)
        y_binary := fun i j k ↦ Optimization.isBinary_ite (i ≠ j ∧ S_op i k + p i k ≤ S_op j k)
        a_binary := fun j k w ↦ Optimization.isBinary_ite (j ∈ S ∧ w_op j k = w)
        δ_binary := fun o q ↦
          Optimization.isBinary_ite (o ≠ q ∧ S_op o.1 o.2 + p o.1 o.2 ≤ S_op q.1 q.2)
        C_nonneg := fun j k ↦ by
          dsimp [v]; split_ifs with hj
          · linarith [hS_start_nonneg j hj k, hp j k]
          · exact le_rfl
        Cmax_nonneg := hCmax_nonneg
        sum_s := by
          dsimp [v]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]
        s_pre := fun j hj ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (hS_pre hj) h)
        flow_zero := fun j hM ↦ by
          dsimp [v]; split_ifs with hj
          · linarith [hS_start_nonneg j hj ⟨0, hM⟩]
          · simp
        flow_succ := fun j k hk ↦ by
          dsimp [v]; split_ifs with hj
          · have hfl := hflow j hj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
            linarith
          · have hHp' := hHp j ⟨k + 1, hk⟩; linarith
        collapse := fun j k ↦ by
          dsimp [v]; split_ifs with hj
          · exact (hfin j hj k).trans (by linarith)
          · simp
        disjunctive := fun i j k _ ↦ bigM_order_le (i ≠ j ∧ S_op i k + p i k ≤ S_op j k)
          And.right (hp i k) (hp j k) (hS_start_nonneg i · k) (hS_start_nonneg j · k)
          (hS_off i · k) (hS_off j · k) (hfin i · k) hCmax_nonneg (hHp j k)
        eitheror := fun i j k hij ↦ by
          dsimp [v]
          have hy_nonneg : ∀ (a b : Fin N_pool),
              (0 : ℝ) ≤ if a ≠ b ∧ S_op a k + p a k ≤ S_op b k then 1 else 0 := fun a b ↦ by
            split_ifs <;> norm_num
          by_cases hi : i ∈ S
          · by_cases hj : j ∈ S
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
              rcases (Scheduling.disjoint_execInterval_iff (hp i k) (hp j k)).mp
                  (hmach i hi j hj (ne_of_lt hij) k) with h12 | h21
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ne_of_lt hij, h12⟩ h)]
                linarith [hy_nonneg j i]
              · rw [add_comm (if i ≠ j ∧ S_op i k + p i k ≤ S_op j k then 1 else 0),
                  ite_eq_left_iff.mpr (fun h ↦ absurd ⟨(ne_of_lt hij).symm, h21⟩ h)]
                linarith [hy_nonneg i j]
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
              linarith [hy_nonneg i j, hy_nonneg j i]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
            have hsj : (if j ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            linarith [hy_nonneg i j, hy_nonneg j i]
        assign_sum := fun j k ↦ by
          dsimp [v]; split_ifs with hj
          · have hterm : ∀ w ∈ elig j,
                (if j ∈ S ∧ w_op j k = w then (1 : ℝ) else 0) =
                  if w_op j k = w then 1 else 0 := fun w _ ↦ by
              by_cases hw : w_op j k = w <;> simp [hj, hw]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
              Finset.filter_eq (elig j) (w_op j k),
              ite_eq_left_iff.mpr (fun h ↦ absurd (hw_elig j hj k) h), Finset.sum_singleton]
          · simp [hj]
        assign_out := fun j k w hw ↦ by
          dsimp [v]; split_ifs with hjw
          · exact absurd (hjw.2 ▸ hw_elig j hjw.1 k) hw
          · rfl
        deltalink := fun o q _ ↦ bigM_order_le (o ≠ q ∧ S_op o.1 o.2 + p o.1 o.2 ≤ S_op q.1 q.2)
          And.right (hp o.1 o.2) (hp q.1 q.2) (hS_start_nonneg o.1 · o.2)
          (hS_start_nonneg q.1 · q.2) (hS_off o.1 · o.2) (hS_off q.1 · q.2)
          (hfin o.1 · o.2) hCmax_nonneg (hHp q.1 q.2)
        capacity := fun w Q _ hQcard ↦ by
          let Aw : Finset (Fin N_pool × Fin M) :=
            Finset.univ.filter (fun o : Fin N_pool × Fin M ↦ o.1 ∈ S ∧ w_op o.1 o.2 = w)
          have hsum_a : ∑ o ∈ Q, v.a o.1 o.2 w = ((Q ∩ Aw).card : ℝ) := by
            have hterm : ∀ o ∈ Q, v.a o.1 o.2 w = if o ∈ Aw then 1 else 0 := fun o _ ↦ by
              dsimp [v, Aw]; by_cases hmem : o.1 ∈ S ∧ w_op o.1 o.2 = w <;> simp [hmem]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          have hpair_nonneg : ∀ (a b : Fin N_pool × Fin M), 0 ≤ v.δ a b + v.δ b a := fun a b ↦ by
            dsimp [v]; split_ifs <;> norm_num
          have hlhs_nonneg : 0 ≤ ∑ o ∈ Q, ∑ q ∈ Q.erase o, (v.δ o q + v.δ q o) :=
            Finset.sum_nonneg fun o _ ↦ Finset.sum_nonneg fun q _ ↦ hpair_nonneg o q
          by_cases hsub : Q ⊆ Aw
          · obtain ⟨o₀, ho₀, q₀, hq₀, hoq₀, hle⟩ :=
              (Scheduling.respectsCapacity_iff_forall_card_succ
                (fun o _ ↦ hp o.1 o.2)).mp (hwork w) Q hsub hQcard
            have hδ1 : v.δ o₀ q₀ = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hoq₀, hle⟩ h)
            have hδ2_nonneg : 0 ≤ v.δ q₀ o₀ := by dsimp [v]; split_ifs <;> norm_num
            have hinner : v.δ o₀ q₀ + v.δ q₀ o₀ ≤ ∑ q ∈ Q.erase o₀, (v.δ o₀ q + v.δ q o₀) :=
              Finset.single_le_sum (f := fun q ↦ v.δ o₀ q + v.δ q o₀)
                (fun q _ ↦ hpair_nonneg o₀ q) (Finset.mem_erase.mpr ⟨hoq₀.symm, hq₀⟩)
            have houter : (∑ q ∈ Q.erase o₀, (v.δ o₀ q + v.δ q o₀)) ≤
                ∑ o ∈ Q, ∑ q ∈ Q.erase o, (v.δ o q + v.δ q o) :=
              Finset.single_le_sum (f := fun o ↦ ∑ q ∈ Q.erase o, (v.δ o q + v.δ q o))
                (fun o _ ↦ Finset.sum_nonneg fun q _ ↦ hpair_nonneg o q) ho₀
            have hcard_inter : (Q ∩ Aw).card = cap w + 1 := by
              rw [Finset.inter_eq_left.mpr hsub, hQcard]
            rw [hsum_a, hcard_inter]; push_cast; linarith
          · have hlt : (Q ∩ Aw).card < Q.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun heq ↦ hsub (heq ▸ Finset.inter_subset_right)⟩)
            have hle_cap : ((Q ∩ Aw).card : ℝ) ≤ (cap w : ℝ) := by
              exact_mod_cast Nat.le_of_lt_succ (hQcard ▸ hlt)
            rw [hsum_a]; linarith
        makespan := fun j hM ↦ hC_le_Cmax j ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ }
  refine ⟨v, rfl, ⟨hcore, validCuts_of_isFlowShopMILPCore hcore hp hcap⟩, ?_⟩
  refine
    { prefix_assign := fun tok htok ↦ by
        have hjS : tok.1 ∈ S := hS_pre (mem_prefixJobs.mpr ⟨tok, htok, rfl⟩)
        exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hjS, hpre_w tok htok⟩ h)
      prefix_prec := fun r₁ r₂ hr hmach_eq ↦ by
        have hord := hpre_ord r₁ r₂ hr hmach_eq
        have hne : (xs[r₁.val]).1 ≠ (xs[r₂.val]).1 := by
          intro heq; have hp_pos := hp (xs[r₁.val]).1 (xs[r₁.val]).2.1
          rw [heq] at hord hp_pos; linarith
        exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hne, hord⟩ h)
      fencing := fun i j k hi hj ↦ by
        obtain ⟨tok, htok, rfl, hk_eq⟩ := mem_prefixMachineOps.mp hi; subst hk_eq
        have hiS : tok.1 ∈ S := hS_pre (mem_prefixJobs.mpr ⟨tok, htok, rfl⟩)
        dsimp [v]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiS h)]
        split_ifs with hjS
        · have hf := hfence tok.1 j tok.2.1 hi hj hjS; linarith
        · have hfin_i := hfin tok.1 hiS tok.2.1; have hHp_j := hHp j tok.2.1; linarith }

end Completeness

/-! ### 5. Concrete non-vacuity witness (Section 3.1, Figure 1) -/

section Witness

/-- Concrete non-vacuity witness on the Section 3.1 (`Figure 1`) flow shop architecture with
`N_pool = 3`, `N = 3` jobs, `M = 3` machines, `W = 2` worker groups of capacities `cap = ![1, 1]`,
and job-worker eligibilities `W₀ = W₁ = {0, 1}`, `W₂ = {0}`, demonstrating joint satisfiability of
`IsFlowShopMILPFeasible` and `IsPrefixFencedMILP` with non-empty prefix `[(0, 0, 0)]` and
non-permutation routing (`0 → 2 → 1` on machine `0`, `0 → 1 → 2` on machines `1` and `2`). -/
theorem milp_fin3_nonvacuity_witness :
    let elig : Fin 3 → Finset (Fin 2) := ![({0, 1} : Finset (Fin 2)), {0, 1}, {0}]
    let cap : Fin 2 → ℕ := ![1, 1]
    let p : Fin 3 → Fin 3 → ℝ := ![![2, 2, 1], ![2, 1, 2], ![1, 2, 1]]
    let xs : List (OpToken 3 3 2) := [((0 : Fin 3), (0 : Fin 3), (0 : Fin 2))]
    ∃ v : FlowShopMILPVars 3 3 2,
      v.Cmax = 9 ∧
        IsFlowShopMILPFeasible elig cap p 3 (prefixJobs xs) 12 v ∧
        IsPrefixFencedMILP xs p 12 v := by
  dsimp only
  let elig : Fin 3 → Finset (Fin 2) := ![({0, 1} : Finset (Fin 2)), {0, 1}, {0}]
  let cap : Fin 2 → ℕ := ![1, 1]
  let p : Fin 3 → Fin 3 → ℝ := ![![2, 2, 1], ![2, 1, 2], ![1, 2, 1]]
  let xs : List (OpToken 3 3 2) := [((0 : Fin 3), (0 : Fin 3), (0 : Fin 2))]
  let S_op : Fin 3 → Fin 3 → ℝ := ![![0, 2, 4], ![3, 5, 6], ![2, 6, 8]]
  let w_op : Fin 3 → Fin 3 → Fin 2 := ![![0, 1, 1], ![0, 0, 1], ![0, 0, 0]]
  refine exists_isFlowShopMILPFeasible_of_validSchedule elig cap p 3 xs 12 9
    Finset.univ S_op w_op ?_ ?_ (by simp) (Finset.subset_univ _) ?_
    (fun _ h ↦ (h (Finset.mem_univ _)).elim) ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j k; fin_cases j <;> fin_cases k <;> norm_num [p]
  · intro w; fin_cases w <;> norm_num [cap]
  · intro j _ k; fin_cases j <;> fin_cases k <;> norm_num [S_op]
  · intro j _ k; fin_cases j <;> fin_cases k <;> decide
  · intro j k; fin_cases j <;> fin_cases k <;> norm_num [p]
  · intro j _ k₁ k₂ hk
    fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp at hk <;> norm_num [S_op, p]
  · intro i _ j _ hij k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk] at hij ⊢
    all_goals first
      | exact absurd rfl hij
      | · apply Scheduling.disjoint_execInterval_of_le
          simp only [S_op, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num
      | · apply Disjoint.symm; apply Scheduling.disjoint_execInterval_of_le
          simp only [S_op, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]; norm_num
  · intro w
    fin_cases w <;>
      (refine Scheduling.respectsCapacity_one_iff_disjoint.mpr fun o ho q hq hoq ↦ ?_
       rcases o with ⟨i₁, k₁⟩; rcases q with ⟨i₂, k₂⟩
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho hq
       fin_cases i₁ <;> fin_cases k₁ <;> fin_cases i₂ <;> fin_cases k₂ <;>
         dsimp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk] at ho hq hoq ⊢ <;>
         simp [w_op] at ho hq
       all_goals first
         | contradiction
         | · apply Scheduling.disjoint_execInterval_of_le
             simp only [S_op, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_two]; norm_num
         | · apply Disjoint.symm; apply Scheduling.disjoint_execInterval_of_le
             simp only [S_op, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_two]; norm_num)
  · intro j _ k; fin_cases j <;> fin_cases k <;> norm_num [S_op, p]
  · intro tok htok; simp only [xs, List.mem_singleton] at htok; subst htok; rfl
  · intro r₁ r₂ hr; fin_cases r₁; fin_cases r₂; exact absurd hr (lt_irrefl _)
  · intro i j k hi hj _
    simp only [prefixMachineOps, xs, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, Prod.mk.injEq] at hi hj
    obtain ⟨rfl, rfl⟩ := hi
    fin_cases j
    · exact absurd ⟨rfl, rfl⟩ hj
    · norm_num [S_op, p]
    · norm_num [S_op, p]

end Witness

end Papers.arxiv_2608_29690
