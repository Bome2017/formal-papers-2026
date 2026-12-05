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

public import Papers.arxiv_2610_22433.Dynamics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Multi-Bottleneck Lower Bounds, Rewards, Action Prices, and Root Refinements

Formalizes the three bottleneck relaxations (`bChain`, `bMch`, `bVeh` / `bVehAgg`), their
composite `boltBoundWith` / `boltBound`, bound-difference rewards `stepReward`, action prices
`actionPrice`, the root gap certificate `relativeGap`, the Supplement Section XIV root
refinement `rootRefinedVehBound`, and the energetic interval capacity helper lemmas.

## Main declarations

- `Papers.arxiv_2610_22433.sum_sub_le_of_pairwiseDisjoint_Ico`: half-open interval packing bound.
- `Papers.arxiv_2610_22433.chainFloor`, `Papers.arxiv_2610_22433.bChain`.
- `Papers.arxiv_2610_22433.groupBusy`, `Papers.arxiv_2610_22433.groupWork`,
  `Papers.arxiv_2610_22433.bMch`.
- `Papers.arxiv_2610_22433.opPendingTransport`, `Papers.arxiv_2610_22433.pendingTransportWork`,
  `Papers.arxiv_2610_22433.bVeh`, `Papers.arxiv_2610_22433.bVehAggRaw`,
  `Papers.arxiv_2610_22433.bVehAgg`.
- `Papers.arxiv_2610_22433.boltBoundWith`, `Papers.arxiv_2610_22433.boltBound`,
  `Papers.arxiv_2610_22433.stepReward`, `Papers.arxiv_2610_22433.actionPrice`,
  `Papers.arxiv_2610_22433.relativeGap`, `Papers.arxiv_2610_22433.rootRefinedVehBound`.

## Source correspondence

- `theory.tex`,
  `method.tex`,
  `supplementary.pdf` (Section XI Remark S1, Section XIV).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Energetic interval capacity bounds -/

private lemma sum_sub_le_of_pairwiseDisjoint_Ico_pos {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ)
    (hlt : ∀ i ∈ s, a i < b i)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (a i) (b i)))
    (r C : ℝ) (hrC : r ≤ C) (hsub : ∀ i ∈ s, r ≤ a i ∧ b i ≤ C) :
    ∑ i ∈ s, (b i - a i) ≤ C - r := by
  classical
  induction s using Finset.strongInduction generalizing r with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image a hs
      have hlt₀ : a i₀ < b i₀ := hlt i₀ hi₀
      have hsub₀ : r ≤ a i₀ ∧ b i₀ ≤ C := hsub i₀ hi₀
      have hnext : ∀ j ∈ s.erase i₀, b i₀ ≤ a j := by
        intro j hj
        have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
        have hj_ne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
        have haj : a i₀ ≤ a j := hmin j hj_mem
        have hltj : a j < b j := hlt j hj_mem
        by_contra hlt_ji
        push Not at hlt_ji
        have hmem₁ : a j ∈ Set.Ico (a i₀) (b i₀) := ⟨haj, hlt_ji⟩
        have hmem₂ : a j ∈ Set.Ico (a j) (b j) := ⟨le_rfl, hltj⟩
        have hdj : Disjoint (Set.Ico (a i₀) (b i₀)) (Set.Ico (a j) (b j)) :=
          hdisj hi₀ hj_mem hj_ne
        exact Set.disjoint_left.mp hdj hmem₁ hmem₂
      have ih_val := ih (s.erase i₀) (Finset.erase_ssubset hi₀)
        (fun j hj ↦ hlt j (Finset.mem_of_mem_erase hj))
        (hdisj.subset (Finset.erase_subset i₀ s))
        (b i₀) hsub₀.2
        (fun j hj ↦ ⟨hnext j hj, (hsub j (Finset.mem_of_mem_erase hj)).2⟩)
      rw [← Finset.add_sum_erase s (fun i ↦ b i - a i) hi₀]
      linarith [hsub₀.1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      linarith

/-- For any finite family of pairwise disjoint half-open intervals `[a i, b i) ⊆ [r, C)` in `ℝ`
with `a i ≤ b i` and `r ≤ C`, the sum of lengths `∑ i ∈ s, (b i - a i)` is at most `C - r`. -/
theorem sum_sub_le_of_pairwiseDisjoint_Ico {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ)
    (hle : ∀ i ∈ s, a i ≤ b i)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (a i) (b i)))
    (r C : ℝ) (hrC : r ≤ C) (hsub : ∀ i ∈ s, r ≤ a i ∧ b i ≤ C) :
    ∑ i ∈ s, (b i - a i) ≤ C - r := by
  classical
  let sPos := s.filter (fun i ↦ a i < b i)
  have hsum : ∑ i ∈ s, (b i - a i) = ∑ i ∈ sPos, (b i - a i) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ a i < b i)]
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ a i < b i), (b i - a i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      have h1 : a i ≤ b i := hle i hi.1
      have h2 : b i ≤ a i := not_lt.mp hi.2
      linarith
    rw [hzero, add_zero]
  rw [hsum]
  refine sum_sub_le_of_pairwiseDisjoint_Ico_pos sPos a b ?_ ?_ r C hrC ?_
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · exact hdisj.subset (Finset.filter_subset _ s)
  · intro i hi
    exact hsub i (Finset.mem_filter.mp hi).1

/-- Variant of `sum_sub_le_of_pairwiseDisjoint_Ico` where `r ≤ C` follows from nonemptiness of
`s`. -/
theorem sum_sub_le_of_pairwiseDisjoint_Ico' {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ)
    (hle : ∀ i ∈ s, a i ≤ b i)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ico (a i) (b i)))
    (r C : ℝ) (hsub : ∀ i ∈ s, r ≤ a i ∧ b i ≤ C) :
    ∑ i ∈ s, (b i - a i) ≤ C - r := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hrC : r ≤ C := (hsub i₀ hi₀).1.trans ((hle i₀ hi₀).trans (hsub i₀ hi₀).2)
  exact sum_sub_le_of_pairwiseDisjoint_Ico s a b hle hdisj r C hrC hsub

/-- Disjointness of two half-open intervals `[a₁, b₁)` and `[a₂, b₂)` whenever `b₁ ≤ a₂` or
`b₂ ≤ a₁`. -/
lemma disjoint_Ico_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases h with h12 | h21
  · linarith [hx₁.2, hx₂.1]
  · linarith [hx₂.2, hx₁.1]

/-! ### Chain relaxation (`c(o)` and `B_chain`) -/

/-- Index-recursive chain floor `c(O_{i, j})` along job `i`. -/
def chainFloorAux (inst : JobShopInstance) (s : ScheduleState inst)
    (i : Fin inst.numJobs) : (j : ℕ) → j < inst.numOps i → ℝ
  | 0, hj =>
    let o : OpId inst := ⟨i, ⟨0, hj⟩⟩
    match s.opStatus o with
    | .realized _ _ comp => comp
    | .inTransitUnserved _ _ _ cHat => cHat
    | .inTransitServed _ _ _ cHat _ _ _ _ _ _ => cHat
    | .uncommitted => minProc inst o
  | j + 1, hj =>
    let o : OpId inst := ⟨i, ⟨j + 1, hj⟩⟩
    match s.opStatus o with
    | .realized _ _ comp => comp
    | .inTransitUnserved _ _ _ cHat => cHat
    | .inTransitServed _ _ _ cHat _ _ _ _ _ _ => cHat
    | .uncommitted =>
      let p : OpId inst := ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩
      chainFloorAux inst s i j (Nat.lt_of_succ_lt hj) +
        inst.lag p.job p.idx + minTravel inst o + minProc inst o

/-- Dynamic travel-aware chain floor `c(o)` at partial state `s`. -/
def chainFloor (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) : ℝ :=
  chainFloorAux inst s o.job o.idx.val o.idx.isLt

lemma chainFloor_def (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) :
    chainFloor inst s o = chainFloorAux inst s o.job o.idx.val o.idx.isLt := by rfl

lemma chainFloor_realized (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst)
    (m : Fin inst.numMachines) (st comp : ℝ) (h : s.opStatus o = .realized m st comp) :
    chainFloor inst s o = comp := by
  rcases o with ⟨i, ⟨j, hj⟩⟩
  cases j with
  | zero => simp [chainFloor, chainFloorAux, h]
  | succ k => simp [chainFloor, chainFloorAux, h]

lemma chainFloor_inTransitUnserved (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (rel cHat : ℝ)
    (h : s.opStatus o = .inTransitUnserved m a rel cHat) :
    chainFloor inst s o = cHat := by
  rcases o with ⟨i, ⟨j, hj⟩⟩
  cases j with
  | zero => simp [chainFloor, chainFloorAux, h]
  | succ k => simp [chainFloor, chainFloorAux, h]

lemma chainFloor_inTransitServed (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (rel cHat : ℝ)
    (v : Fin inst.numVehicles) (z : Fin inst.numCells) (e d ar comp : ℝ)
    (h : s.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) :
    chainFloor inst s o = cHat := by
  rcases o with ⟨i, ⟨j, hj⟩⟩
  cases j with
  | zero => simp [chainFloor, chainFloorAux, h]
  | succ k => simp [chainFloor, chainFloorAux, h]

@[simp]
lemma chainFloor_uncommitted_zero (inst : JobShopInstance) (s : ScheduleState inst)
    (i : Fin inst.numJobs) (h0 : 0 < inst.numOps i)
    (h : s.opStatus ⟨i, ⟨0, h0⟩⟩ = .uncommitted) :
    chainFloor inst s ⟨i, ⟨0, h0⟩⟩ = minProc inst ⟨i, ⟨0, h0⟩⟩ := by
  simp [chainFloor, chainFloorAux, h]

@[simp]
lemma chainFloor_uncommitted_succ (inst : JobShopInstance) (s : ScheduleState inst)
    (i : Fin inst.numJobs) (j : ℕ) (hj : j + 1 < inst.numOps i)
    (h : s.opStatus ⟨i, ⟨j + 1, hj⟩⟩ = .uncommitted) :
    chainFloor inst s ⟨i, ⟨j + 1, hj⟩⟩ =
      chainFloor inst s ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ +
        inst.lag i ⟨j, Nat.lt_of_succ_lt hj⟩ +
        minTravel inst ⟨i, ⟨j + 1, hj⟩⟩ +
        minProc inst ⟨i, ⟨j + 1, hj⟩⟩ := by
  simp [chainFloor, chainFloorAux, h]

lemma chainFloor_root_pos (inst : JobShopInstance) (o : OpId inst) :
    0 < chainFloor inst (rootState inst) o := by
  rcases o with ⟨i, ⟨j, hj⟩⟩
  induction j with
  | zero =>
    rw [chainFloor_uncommitted_zero inst (rootState inst) i hj (rootState_opStatus _ _)]
    exact minProc_pos inst ⟨i, ⟨0, hj⟩⟩
  | succ k ih =>
    rw [chainFloor_uncommitted_succ inst (rootState inst) i k hj (rootState_opStatus _ _)]
    have hprev := ih (Nat.lt_of_succ_lt hj)
    have hlag := inst.lag_nonneg i ⟨k, Nat.lt_of_succ_lt hj⟩
    have htr := minTravel_nonneg inst ⟨i, ⟨k + 1, hj⟩⟩
    have hp := minProc_pos inst ⟨i, ⟨k + 1, hj⟩⟩
    linarith

/-- Chain bottleneck relaxation `B_chain(s) = \max_o c(o)`. -/
def bChain (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  Finset.univ.sup' (opIdUniv_nonempty inst) (chainFloor inst s)

lemma bChain_def (inst : JobShopInstance) (s : ScheduleState inst) :
    bChain inst s = Finset.univ.sup' (opIdUniv_nonempty inst) (chainFloor inst s) := by rfl

lemma chainFloor_le_bChain (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) :
    chainFloor inst s o ≤ bChain inst s :=
  Finset.le_sup' (chainFloor inst s) (Finset.mem_univ o)

lemma bChain_root_pos (inst : JobShopInstance) : 0 < bChain inst (rootState inst) := by
  obtain ⟨o, _⟩ := opIdUniv_nonempty inst
  exact (chainFloor_root_pos inst o).trans_le (chainFloor_le_bChain inst (rootState inst) o)

/-! ### Machine-capacity relaxation (`B_mch`) -/

/-- Total committed busy time `busy(g) = \sum_{m \in g} b_m` of machine eligibility group `g`. -/
def groupBusy (inst : JobShopInstance) (s : ScheduleState inst)
    (g : Finset (Fin inst.numMachines)) : ℝ :=
  ∑ m ∈ g, s.mchBusy m

lemma groupBusy_def (inst : JobShopInstance) (s : ScheduleState inst)
    (g : Finset (Fin inst.numMachines)) :
    groupBusy inst s g = ∑ m ∈ g, s.mchBusy m := by rfl

/-- Uncommitted minimal processing workload `W_g` assigned to machine eligibility group `g`. -/
noncomputable def groupWork (inst : JobShopInstance) (s : ScheduleState inst)
    (g : Finset (Fin inst.numMachines)) : ℝ :=
  let _ := Classical.propDecidable
  ∑ o ∈ (Finset.univ : Finset (OpId inst)).filter
      (fun o ↦ s.opStatus o = .uncommitted ∧ inst.elig o.job o.idx = g),
    minProc inst o

lemma groupWork_def (inst : JobShopInstance) (s : ScheduleState inst)
    (g : Finset (Fin inst.numMachines)) :
    groupWork inst s g =
      let _ := Classical.propDecidable
      ∑ o ∈ (Finset.univ : Finset (OpId inst)).filter
          (fun o ↦ s.opStatus o = .uncommitted ∧ inst.elig o.job o.idx = g),
        minProc inst o := by rfl

lemma groupWork_eq_zero_of_terminal (inst : JobShopInstance) {sT : ScheduleState inst}
    (hterm : IsTerminal inst sT) (g : Finset (Fin inst.numMachines)) :
    groupWork inst sT g = 0 := by
  rw [isTerminal_iff] at hterm
  rw [groupWork_def]
  let _ := Classical.propDecidable
  apply Finset.sum_eq_zero
  intro o ho
  rw [Finset.mem_filter] at ho
  obtain ⟨m, st, comp, hreal⟩ := hterm o
  rw [hreal] at ho
  exact absurd ho.2.1 (by simp)

/-- Machine-capacity bottleneck relaxation
`B_mch(s) = \max_{g \in \mathrm{eligGroups}} (\mathrm{busy}(g) + W_g) / |g|`. -/
noncomputable def bMch (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  (eligGroups inst).sup' (eligGroups_nonempty inst)
    (fun g ↦ (groupBusy inst s g + groupWork inst s g) / (g.card : ℝ))

lemma bMch_def (inst : JobShopInstance) (s : ScheduleState inst) :
    bMch inst s = (eligGroups inst).sup' (eligGroups_nonempty inst)
      (fun g ↦ (groupBusy inst s g + groupWork inst s g) / (g.card : ℝ)) := by rfl

lemma group_le_bMch (inst : JobShopInstance) (s : ScheduleState inst)
    {g : Finset (Fin inst.numMachines)} (hg : g ∈ eligGroups inst) :
    (groupBusy inst s g + groupWork inst s g) / (g.card : ℝ) ≤ bMch inst s :=
  Finset.le_sup' (fun g' ↦ (groupBusy inst s g' + groupWork inst s g') / (g'.card : ℝ)) hg

/-! ### Fleet-capacity relaxation (`B_veh` head and aggregate forms) -/

/-- Pending minimal loaded transport duration contributed by operation `o` at state `s`:
exact loaded time `\tau(a, \mathrm{cell}(m))` for unserved in-transit tasks, minimal travel
envelope `\delta_{\min}(o)` for uncommitted mandatory moves, and `0` otherwise. -/
noncomputable def opPendingTransport (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) : ℝ :=
  match s.opStatus o with
  | .inTransitUnserved m a _ _ => inst.tau a (inst.cell m)
  | .uncommitted => if 0 < minTravel inst o then minTravel inst o else 0
  | _ => 0

lemma opPendingTransport_def (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) :
    opPendingTransport inst s o =
      match s.opStatus o with
      | .inTransitUnserved m a _ _ => inst.tau a (inst.cell m)
      | .uncommitted => if 0 < minTravel inst o then minTravel inst o else 0
      | _ => 0 := by rfl

@[simp]
lemma opPendingTransport_uncommitted (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (h : s.opStatus o = .uncommitted) :
    opPendingTransport inst s o = minTravel inst o := by
  rw [opPendingTransport_def, h]
  split_ifs with hpos
  · rfl
  · have hnn := minTravel_nonneg inst o
    linarith

lemma opPendingTransport_inTransitUnserved (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (rel cHat : ℝ)
    (h : s.opStatus o = .inTransitUnserved m a rel cHat) :
    opPendingTransport inst s o = inst.tau a (inst.cell m) := by
  rw [opPendingTransport_def, h]

lemma opPendingTransport_inTransitServed (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (rel cHat : ℝ)
    (v : Fin inst.numVehicles) (z : Fin inst.numCells) (e d ar comp : ℝ)
    (h : s.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) :
    opPendingTransport inst s o = 0 := by
  rw [opPendingTransport_def, h]

lemma opPendingTransport_realized (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (st comp : ℝ)
    (h : s.opStatus o = .realized m st comp) :
    opPendingTransport inst s o = 0 := by
  rw [opPendingTransport_def, h]

lemma opPendingTransport_nonneg (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) : 0 ≤ opPendingTransport inst s o := by
  rw [opPendingTransport_def]
  cases s.opStatus o with
  | uncommitted =>
    split_ifs with hpos
    · exact hpos.le
    · exact le_rfl
  | inTransitUnserved m a _ _ => exact inst.tau_nonneg a (inst.cell m)
  | inTransitServed => exact le_rfl
  | realized => exact le_rfl

/-- Total pending minimal loaded transport work `W_tr(s)` across all operations. -/
noncomputable def pendingTransportWork (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  ∑ o : OpId inst, opPendingTransport inst s o

lemma pendingTransportWork_def (inst : JobShopInstance) (s : ScheduleState inst) :
    pendingTransportWork inst s = ∑ o : OpId inst, opPendingTransport inst s o := by rfl

lemma pendingTransportWork_nonneg (inst : JobShopInstance) (s : ScheduleState inst) :
    0 ≤ pendingTransportWork inst s :=
  Finset.sum_nonneg (fun o _ ↦ opPendingTransport_nonneg inst s o)

lemma pendingTransportWork_terminal (inst : JobShopInstance) {sT : ScheduleState inst}
    (hterm : IsTerminal inst sT) :
    pendingTransportWork inst sT = 0 := by
  rw [isTerminal_iff] at hterm
  rw [pendingTransportWork_def]
  apply Finset.sum_eq_zero
  intro o _
  obtain ⟨m, st, comp, hreal⟩ := hterm o
  exact opPendingTransport_realized inst sT o m st comp hreal

/-- Head fleet-capacity relaxation `B_veh^head(s) = \min_v f_v + W_tr(s) / |V|`, taken as `0`
when `|V| = 0` or `W_tr(s) ≤ 0`. -/
noncomputable def bVeh (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  if h : 0 < inst.numVehicles ∧ 0 < pendingTransportWork inst s then
    (Finset.univ.inf' ⟨⟨0, h.1⟩, Finset.mem_univ _⟩ s.vehFree) +
      pendingTransportWork inst s / (inst.numVehicles : ℝ)
  else 0

lemma bVeh_def (inst : JobShopInstance) (s : ScheduleState inst) :
    bVeh inst s =
      if h : 0 < inst.numVehicles ∧ 0 < pendingTransportWork inst s then
        (Finset.univ.inf' ⟨⟨0, h.1⟩, Finset.mem_univ _⟩ s.vehFree) +
          pendingTransportWork inst s / (inst.numVehicles : ℝ)
      else 0 := by rfl

@[simp]
lemma bVeh_eq_zero_of_le (inst : JobShopInstance) (s : ScheduleState inst)
    (h : pendingTransportWork inst s ≤ 0) : bVeh inst s = 0 := by
  rw [bVeh_def, dite_eq_right_iff]
  intro hc
  linarith [hc.2]

lemma bVeh_terminal (inst : JobShopInstance) {sT : ScheduleState inst}
    (hterm : IsTerminal inst sT) : bVeh inst sT = 0 :=
  bVeh_eq_zero_of_le inst sT (le_of_eq (pendingTransportWork_terminal inst hterm))

/-- Unmasked aggregate fleet-capacity quantity `(\sum_v f_v + W_tr(s)) / |V|` (equal to `0` when
`|V| = 0`), monotone along every constructive transition (Remark S1). -/
noncomputable def bVehAggRaw (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  if 0 < inst.numVehicles then
    ((∑ v : Fin inst.numVehicles, s.vehFree v) + pendingTransportWork inst s) /
      (inst.numVehicles : ℝ)
  else 0

lemma bVehAggRaw_def (inst : JobShopInstance) (s : ScheduleState inst) :
    bVehAggRaw inst s =
      if 0 < inst.numVehicles then
        ((∑ v : Fin inst.numVehicles, s.vehFree v) + pendingTransportWork inst s) /
          (inst.numVehicles : ℝ)
      else 0 := by rfl

/-- Aggregate fleet-capacity relaxation `B_veh^agg(s) = (\sum_v f_v + W_tr(s)) / |V|`, taken as
`0` when `|V| = 0` or `W_tr(s) ≤ 0`. -/
noncomputable def bVehAgg (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  if 0 < pendingTransportWork inst s then bVehAggRaw inst s else 0

lemma bVehAgg_def (inst : JobShopInstance) (s : ScheduleState inst) :
    bVehAgg inst s = if 0 < pendingTransportWork inst s then bVehAggRaw inst s else 0 := by rfl

lemma bVehAgg_terminal (inst : JobShopInstance) {sT : ScheduleState inst}
    (hterm : IsTerminal inst sT) : bVehAgg inst sT = 0 := by
  rw [bVehAgg_def, pendingTransportWork_terminal inst hterm, ite_eq_right_iff]
  intro h
  exact absurd h (lt_irrefl 0)

lemma bVeh_le_bVehAgg (inst : JobShopInstance) (s : ScheduleState inst) :
    bVeh inst s ≤ bVehAgg inst s := by
  rw [bVeh_def, bVehAgg_def, bVehAggRaw_def]
  by_cases hV : 0 < inst.numVehicles
  · by_cases hW : 0 < pendingTransportWork inst s
    · rw [dite_eq_left ⟨hV, hW⟩, ite_eq_left hW, ite_eq_left hV]
      have hmin :
          (inst.numVehicles : ℝ) *
            Finset.univ.inf' ⟨⟨0, hV⟩, Finset.mem_univ _⟩ s.vehFree ≤
            ∑ v : Fin inst.numVehicles, s.vehFree v := by
        have hsum :
            ∑ _v : Fin inst.numVehicles,
              Finset.univ.inf' ⟨⟨0, hV⟩, Finset.mem_univ _⟩ s.vehFree ≤
              ∑ v : Fin inst.numVehicles, s.vehFree v := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact Finset.inf'_le s.vehFree (Finset.mem_univ v)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
      have hVpos : (0 : ℝ) < (inst.numVehicles : ℝ) := Nat.cast_pos.mpr hV
      rw [le_div_iff₀ hVpos, add_mul, div_mul_cancel₀ _ hVpos.ne']
      linarith
    · rw [dite_eq_right (fun h ↦ hW h.2), ite_eq_right hW]
  · rw [dite_eq_right (fun h ↦ hV h.1)]
    split_ifs <;> exact le_rfl

lemma bVehAgg_le_bVehAggRaw (inst : JobShopInstance) (s : ScheduleState inst)
    (hf : ∀ v, 0 ≤ s.vehFree v) :
    bVehAgg inst s ≤ bVehAggRaw inst s := by
  rw [bVehAgg_def]
  split_ifs with hw
  · exact le_rfl
  · rw [bVehAggRaw_def]
    split_ifs with hv
    · exact div_nonneg (add_nonneg (Finset.sum_nonneg fun v _ ↦ hf v)
        (pendingTransportWork_nonneg inst s)) (Nat.cast_nonneg _)
    · exact le_rfl

/-! ### Composite bound, rewards, action prices, gap certificate, and root refinement -/

/-- Parameterized multi-bottleneck lower bound
`B(s) = \max(B_chain(s), \chi_m B_mch(s), \chi_v \mathbf{1}_{|V| > 0} B_veh(s))`. -/
noncomputable def boltBoundWith (χm χv : Bool) (inst : JobShopInstance)
    (s : ScheduleState inst) : ℝ :=
  max (bChain inst s)
    (max (if χm then bMch inst s else 0)
         (if χv ∧ 0 < inst.numVehicles then bVeh inst s else 0))

lemma boltBoundWith_def (χm χv : Bool) (inst : JobShopInstance) (s : ScheduleState inst) :
    boltBoundWith χm χv inst s =
      max (bChain inst s)
        (max (if χm then bMch inst s else 0)
             (if χv ∧ 0 < inst.numVehicles then bVeh inst s else 0)) := by rfl

/-- Headline BOLT composite bound (`\chi_m = \chi_v = 1`):
`B(s) = \max(B_chain(s), B_mch(s), B_veh(s))`. -/
noncomputable def boltBound (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  boltBoundWith true true inst s

lemma boltBound_def (inst : JobShopInstance) (s : ScheduleState inst) :
    boltBound inst s = boltBoundWith true true inst s := by rfl

lemma boltBound_eq_max_three (inst : JobShopInstance) (s : ScheduleState inst) :
    boltBound inst s = max (bChain inst s) (max (bMch inst s) (bVeh inst s)) := by
  rw [boltBound_def, boltBoundWith_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  by_cases hv : 0 < inst.numVehicles
  · simp [hv]
  · simp only [hv, and_false, ↓reduceIte]
    have hbv : bVeh inst s = 0 := by
      rw [bVeh_def, dite_eq_right_iff]
      exact fun h ↦ absurd h.1 hv
    rw [hbv]

lemma bChain_le_boltBoundWith (χm χv : Bool) (inst : JobShopInstance) (s : ScheduleState inst) :
    bChain inst s ≤ boltBoundWith χm χv inst s :=
  le_max_left _ _

lemma bMch_le_boltBound (inst : JobShopInstance) (s : ScheduleState inst) :
    bMch inst s ≤ boltBound inst s := by
  rw [boltBound_eq_max_three]
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma bVeh_le_boltBoundWith (χm : Bool) (inst : JobShopInstance) (s : ScheduleState inst) :
    bVeh inst s ≤ boltBoundWith χm true inst s := by
  rw [boltBoundWith_def]
  by_cases hv : 0 < inst.numVehicles
  · simp only [true_and, hv, ↓reduceIte]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [bVeh_def, dite_eq_right_iff.mpr (fun h ↦ absurd h.1 hv)]
    simp only [hv, and_false, ↓reduceIte]
    exact (le_max_right _ _).trans (le_max_right _ _)

lemma boltBoundWith_root_pos (χm χv : Bool) (inst : JobShopInstance) :
    0 < boltBoundWith χm χv inst (rootState inst) :=
  (bChain_root_pos inst).trans_le (bChain_le_boltBoundWith χm χv inst (rootState inst))

/-- Scaled bound-difference transition reward `r_t = (B(s_t) - B(s_{t+1})) \kappa`. -/
def stepReward {inst : JobShopInstance} (B : ScheduleState inst → ℝ) (κ : ℝ)
    (s s' : ScheduleState inst) : ℝ :=
  (B s - B s') * κ

lemma stepReward_def {inst : JobShopInstance} (B : ScheduleState inst → ℝ) (κ : ℝ)
    (s s' : ScheduleState inst) :
    stepReward B κ s s' = (B s - B s') * κ := by rfl

/-- Certified candidate action price `\Delta(s, a) = \max(B(s \cdot a) - B(s), 0)`. -/
noncomputable def actionPrice {inst : JobShopInstance} (B : ScheduleState inst → ℝ)
    (s : ScheduleState inst) (a : Action inst) : ℝ :=
  max (B (applyAction inst s a) - B s) 0

/-- BOLT action price `\Delta(s, a) = \max(B(s \cdot a) - B(s), 0)` using `boltBoundWith`. -/
noncomputable def boltActionPrice (χm χv : Bool) (inst : JobShopInstance)
    (s : ScheduleState inst) (a : Action inst) : ℝ :=
  max (boltBoundWith χm χv inst (applyAction inst s a) - boltBoundWith χm χv inst s) 0

lemma boltActionPrice_def (χm χv : Bool) (inst : JobShopInstance)
    (s : ScheduleState inst) (a : Action inst) :
    boltActionPrice χm χv inst s a =
      max (boltBoundWith χm χv inst (applyAction inst s a) - boltBoundWith χm χv inst s) 0 := by
  rfl

lemma boltBoundWith_add_actionPrice (χm χv : Bool) (inst : JobShopInstance)
    (s : ScheduleState inst) (a : Action inst) :
    boltBoundWith χm χv inst s + boltActionPrice χm χv inst s a =
      max (boltBoundWith χm χv inst (applyAction inst s a)) (boltBoundWith χm χv inst s) := by
  rw [boltActionPrice_def, add_max, add_zero, add_sub_cancel]

/-- Solver-free relative optimality gap certificate `(C - B(s_0)) / B(s_0)` (Corollary 2). -/
noncomputable def relativeGap (χm χv : Bool) (inst : JobShopInstance) (C : ℝ) : ℝ :=
  (C - boltBoundWith χm χv inst (rootState inst)) / boltBoundWith χm χv inst (rootState inst)

lemma relativeGap_def (χm χv : Bool) (inst : JobShopInstance) (C : ℝ) :
    relativeGap χm χv inst C =
      (C - boltBoundWith χm χv inst (rootState inst)) /
        boltBoundWith χm χv inst (rootState inst) := by rfl

/-- Finset of operations whose incoming transition requires a mandatory inter-cell move
`\delta_{\min}(o) > 0`. -/
noncomputable def mandatoryOps (inst : JobShopInstance) : Finset (OpId inst) :=
  let _ := Classical.propDecidable
  (Finset.univ : Finset (OpId inst)).filter (fun o ↦ IsMandatoryMove inst o)

lemma mem_mandatoryOps_iff (inst : JobShopInstance) (o : OpId inst) :
    o ∈ mandatoryOps inst ↔ IsMandatoryMove inst o := by
  classical
  simp [mandatoryOps]

/-- Root earliest job-ready time `c_0(\mathrm{pred}\,o) + \ell(\mathrm{pred}\,o)` for an
operation `o` (`0` if `o` has no predecessor). -/
def moveReadyRoot (inst : JobShopInstance) (o : OpId inst) : ℝ :=
  match predOp? inst o with
  | none => 0
  | some p => chainFloor inst (rootState inst) p + inst.lag p.job p.idx

lemma moveReadyRoot_def (inst : JobShopInstance) (o : OpId inst) :
    moveReadyRoot inst o =
      match predOp? inst o with
      | none => 0
      | some p => chainFloor inst (rootState inst) p + inst.lag p.job p.idx := by rfl

/-- Earliest ready time `h` of any mandatory move at the root state (Supplement Section XIV). -/
noncomputable def leadInRoot (inst : JobShopInstance) (hM : (mandatoryOps inst).Nonempty) : ℝ :=
  (mandatoryOps inst).inf' hM (moveReadyRoot inst)

lemma leadInRoot_def (inst : JobShopInstance) (hM : (mandatoryOps inst).Nonempty) :
    leadInRoot inst hM = (mandatoryOps inst).inf' hM (moveReadyRoot inst) := by rfl

/-- Shortest minimal processing time `t` of an operation following a mandatory move
(Supplement Section XIV). -/
noncomputable def leadOutRoot (inst : JobShopInstance) (hM : (mandatoryOps inst).Nonempty) : ℝ :=
  (mandatoryOps inst).inf' hM (minProc inst)

lemma leadOutRoot_def (inst : JobShopInstance) (hM : (mandatoryOps inst).Nonempty) :
    leadOutRoot inst hM = (mandatoryOps inst).inf' hM (minProc inst) := by rfl

/-- Strengthened root fleet bound `h + W_tr(s_0) / |V| + t` from Supplement Section XIV (taken as
`0` if `|V| = 0` or there are no mandatory moves). -/
noncomputable def rootRefinedVehBound (inst : JobShopInstance) : ℝ :=
  if h : 0 < inst.numVehicles ∧ (mandatoryOps inst).Nonempty then
    leadInRoot inst h.2 + pendingTransportWork inst (rootState inst) / (inst.numVehicles : ℝ) +
      leadOutRoot inst h.2
  else 0

lemma rootRefinedVehBound_def (inst : JobShopInstance) :
    rootRefinedVehBound inst =
      if h : 0 < inst.numVehicles ∧ (mandatoryOps inst).Nonempty then
        leadInRoot inst h.2 + pendingTransportWork inst (rootState inst) / (inst.numVehicles : ℝ) +
          leadOutRoot inst h.2
      else 0 := by rfl

end Papers.arxiv_2610_22433
