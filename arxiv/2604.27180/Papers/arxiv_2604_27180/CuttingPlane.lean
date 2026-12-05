module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thuy Anh Nguyen, Harsha Nagarajan,
   Robert Ferrando, Russell Bent, David Fobes, "Efficient Graph Partitioning under Resource
   Constraints: A Cutting-Plane Framework for Distribution Grids", arXiv:2604.27180,
   https://arxiv.org/abs/2604.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2604_27180.Constraints

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cutting-Plane Framework, Cut Validity, Exact Linearization, and Finite Convergence

This module formalizes the iterative cutting-plane algorithm, cycle-elimination and leader
allocation cuts, exact linearization, and finite convergence / global optimality guarantees from
Section 5 of Nguyen, Nagarajan, Ferrando, Bent, and Fobes (`arXiv:2604.27180`) in Lean with
standard axioms.

## Main declarations

* **Cycle-elimination cuts**: `IsCycleCutFeasible`, `SwitchNetwork.cycleSwitchSet`,
  `SwitchNetwork.cycleSwitchSet_nonempty`, `cycle_cut_validity`, `cyclomaticNumber_activeGraph_le`,
  `cyclomaticNumber_activeGraph_add_card_verts`, and `cyclomaticNumber_activeGraph_eq_zero_iff`.
* **Leader allocation cuts and exact linearization**: `SwitchNetwork.ccExternalSwitches`,
  `SwitchNetwork.ccInternalSwitches`, `SwitchNetwork.ccActiveInternalSwitches`,
  `SwitchNetwork.ccBlockSet`, `SwitchNetwork.ccCandidateLeaders`, `leaderPhi`,
  `IsNonlinearLeaderLbCutFeasible`, `IsNonlinearLeaderUbCutFeasible`,
  `IsNonlinearLeaderCutFeasible`, `IsLinearLeaderLbCutFeasible`, `IsLinearLeaderUbCutFeasible`,
  `IsLinearLeaderCutFeasible`, `leader_cut_validity`, `linear_lb_cut_iff_nonlinear`,
  `linear_ub_cut_iff_nonlinear`, `exact_linearization`, and
  `sum_ccProviders_eq_zero_of_ccActivation_eq_zero`.
* **Iterative cutting-plane algorithm and convergence**: `CutSet`, `IsCutSetFeasible`,
  `IsIterationFeasible`, `IsPreservingCutSet`, `isClosed_setOf_isIterationFeasible`,
  `exists_isMinOn_iterationFeasible`, `nextCutSet`, `cuttingPlaneStep`, `cuttingPlaneSeq`, and
  `finite_convergence_and_global_optimality`.
* **Sharpness witness**: `exists_linear_ub_cut_gap_of_card_lt_kappa`.

## Source correspondence

* Section 5.1 (Algorithmic Framework): `CutSet`, `IsCutSetFeasible`, `IsIterationFeasible`,
  `IsPreservingCutSet`, `nextCutSet`, `cuttingPlaneStep`, `cuttingPlaneSeq`.
* Section 5.2 (Cycle Elimination via Cutting-Planes): `IsCycleCutFeasible`,
  `SwitchNetwork.cycleSwitchSet`, `SwitchNetwork.cycleSwitchSet_nonempty`,
  `cyclomaticNumber_activeGraph_le`, `cyclomaticNumber_activeGraph_eq_zero_iff`.
* Section 5.3 (Leader Allocation via Cutting-Planes): `SwitchNetwork.ccExternalSwitches`,
  `SwitchNetwork.ccInternalSwitches`, `SwitchNetwork.ccActiveInternalSwitches`,
  `SwitchNetwork.ccBlockSet`, `SwitchNetwork.ccCandidateLeaders`, `leaderPhi`,
  `IsNonlinearLeaderCutFeasible`, `IsLinearLeaderCutFeasible`.
* Section 5.4 (Theoretical Guarantees): `cycle_cut_validity`, `leader_cut_validity`,
  `linear_lb_cut_iff_nonlinear`, `linear_ub_cut_iff_nonlinear`, `exact_linearization`,
  `finite_convergence_and_global_optimality`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27180

/-! ### Helper Lemmas for Binary Products, Sums, and Continuity -/

section Helpers

private lemma prod_isBinary {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) : Optimization.IsBinary (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_eq_one_iff_of_isBinary {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) : (∏ i ∈ s, f i = 1) ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, (hf a (Finset.mem_insert_self a s)).mul_eq_one_iff
      (prod_isBinary s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ (Finset.mem_insert.mp hi).elim (· ▸ h1) (h2 i),
      fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩

private lemma prod_eq_zero_of_exists_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∃ i ∈ s, f i = 0) : ∏ i ∈ s, f i = 0 := let ⟨_, hi, h0⟩ := h; Finset.prod_eq_zero hi h0

private lemma sum_le_card_of_isBinary {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) : ∑ i ∈ s, f i ≤ (s.card : ℝ) :=
  (Finset.sum_le_sum fun i hi ↦ (hf i hi).le_one).trans (by simp)

private lemma sum_nonneg_of_isBinary {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) : 0 ≤ ∑ i ∈ s, f i :=
  Finset.sum_nonneg fun i hi ↦ (hf i hi).nonneg

private lemma sum_le_card_sub_one_of_exists_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) (h0 : ∃ i ∈ s, f i = 0) :
    ∑ i ∈ s, f i ≤ (s.card : ℝ) - 1 := by
  classical
  obtain ⟨i₀, hi₀, hf0⟩ := h0; rw [← Finset.add_sum_erase s f hi₀, hf0, zero_add]
  have hle := sum_le_card_of_isBinary (s.erase i₀) f fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hcard : ((s.erase i₀).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (Finset.card_pos.mpr ⟨i₀, hi₀⟩), Nat.cast_one]
  linarith

private lemma three_prod_and_sum_of_not_all {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ) (f₃ : ι₃ → ℝ)
    (h1 : ∀ i ∈ s₁, Optimization.IsBinary (f₁ i)) (h2 : ∀ i ∈ s₂, Optimization.IsBinary (f₂ i))
    (h3 : ∀ i ∈ s₃, Optimization.IsBinary (f₃ i))
    (hnot : ¬ ((∀ i ∈ s₁, f₁ i = 1) ∧ (∀ i ∈ s₂, f₂ i = 1) ∧ (∀ i ∈ s₃, f₃ i = 1))) :
    (∏ i ∈ s₁, f₁ i) * (∏ i ∈ s₂, f₂ i) * (∏ i ∈ s₃, f₃ i) = 0 ∧
      (∑ i ∈ s₁, f₁ i) + (∑ i ∈ s₂, f₂ i) + (∑ i ∈ s₃, f₃ i) ≤
        (s₁.card : ℝ) + (s₂.card : ℝ) + (s₃.card : ℝ) - 1 := by
  have hs1 := sum_le_card_of_isBinary s₁ f₁ h1; have hs2 := sum_le_card_of_isBinary s₂ f₂ h2
  have hs3 := sum_le_card_of_isBinary s₃ f₃ h3
  by_cases ha : ∀ i ∈ s₁, f₁ i = 1
  · by_cases hb : ∀ i ∈ s₂, f₂ i = 1
    · have hc : ¬ ∀ i ∈ s₃, f₃ i = 1 := fun hc ↦ hnot ⟨ha, hb, hc⟩
      push Not at hc; obtain ⟨i, hi, hne⟩ := hc; have h0 := (h3 i hi).eq_zero_of_ne_one hne
      have := sum_le_card_sub_one_of_exists_eq_zero s₃ f₃ h3 ⟨i, hi, h0⟩
      exact ⟨by rw [prod_eq_zero_of_exists_eq_zero _ _ ⟨i, hi, h0⟩, mul_zero], by linarith⟩
    · push Not at hb; obtain ⟨i, hi, hne⟩ := hb; have h0 := (h2 i hi).eq_zero_of_ne_one hne
      have := sum_le_card_sub_one_of_exists_eq_zero s₂ f₂ h2 ⟨i, hi, h0⟩
      exact ⟨by rw [prod_eq_zero_of_exists_eq_zero _ _ ⟨i, hi, h0⟩, mul_zero, zero_mul],
        by linarith⟩
  · push Not at ha; obtain ⟨i, hi, hne⟩ := ha; have h0 := (h1 i hi).eq_zero_of_ne_one hne
    have := sum_le_card_sub_one_of_exists_eq_zero s₁ f₁ h1 ⟨i, hi, h0⟩
    exact ⟨by rw [prod_eq_zero_of_exists_eq_zero _ _ ⟨i, hi, h0⟩, zero_mul, zero_mul], by linarith⟩

private lemma one_le_three_sum_of_not_all {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (g₁ : ι₁ → ℝ) (g₂ : ι₂ → ℝ) (g₃ : ι₃ → ℝ)
    (h1 : ∀ i ∈ s₁, Optimization.IsBinary (g₁ i)) (h2 : ∀ i ∈ s₂, Optimization.IsBinary (g₂ i))
    (h3 : ∀ i ∈ s₃, Optimization.IsBinary (g₃ i))
    (hnot : ¬ ((∀ i ∈ s₁, g₁ i = 0) ∧ (∀ i ∈ s₂, g₂ i = 0) ∧ (∀ i ∈ s₃, g₃ i = 0))) :
    1 ≤ (∑ i ∈ s₁, g₁ i) + (∑ i ∈ s₂, g₂ i) + (∑ i ∈ s₃, g₃ i) := by
  have hsub := (three_prod_and_sum_of_not_all s₁ s₂ s₃ (fun i ↦ 1 - g₁ i) (fun i ↦ 1 - g₂ i)
    (fun i ↦ 1 - g₃ i) (fun i hi ↦ (h1 i hi).one_sub) (fun i hi ↦ (h2 i hi).one_sub)
    (fun i hi ↦ (h3 i hi).one_sub) (fun ⟨a, b, c⟩ ↦ hnot ⟨fun i hi ↦ by have := a i hi; linarith,
      fun i hi ↦ by have := b i hi; linarith, fun i hi ↦ by have := c i hi; linarith⟩)).2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsub; linarith

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ### Section 5.2: Cycle-Elimination Cuts and Cyclomatic Number Bounds -/

section CycleCuts

variable {V B : Type*}

/-- Feasibility predicate for a cycle-elimination cut on `C`: `∑ e ∈ C, zSw e ≤ |C| - 1`. -/
def IsCycleCutFeasible (C : Finset (Sym2 V)) (zSw : Sym2 V → ℝ) : Prop :=
  ∑ e ∈ C, zSw e ≤ (C.card : ℝ) - 1

/-- Definitional unfolding lemma for `IsCycleCutFeasible`. -/
theorem isCycleCutFeasible_def (C : Finset (Sym2 V)) (zSw : Sym2 V → ℝ) :
    IsCycleCutFeasible C zSw = (∑ e ∈ C, zSw e ≤ (C.card : ℝ) - 1) := rfl

/-- Characterization of `IsCycleCutFeasible`. -/
@[simp, grind =]
theorem isCycleCutFeasible_iff (C : Finset (Sym2 V)) (zSw : Sym2 V → ℝ) :
    IsCycleCutFeasible C zSw ↔ ∑ e ∈ C, zSw e ≤ (C.card : ℝ) - 1 := Iff.rfl

namespace SwitchNetwork

/-- Controllable switches appearing in the edges of a closed walk `w` in `N.activeGraph zSw`. -/
def cycleSwitchSet (N : SwitchNetwork V B) [DecidableEq V] {zSw : Sym2 V → ℝ} {v : V}
    (w : (N.activeGraph zSw).Walk v v) : Finset (Sym2 V) := w.edges.toFinset.filter (· ∈ N.switches)

/-- Definitional unfolding lemma for `SwitchNetwork.cycleSwitchSet`. -/
theorem cycleSwitchSet_def (N : SwitchNetwork V B) [DecidableEq V] {zSw : Sym2 V → ℝ} {v : V}
    (w : (N.activeGraph zSw).Walk v v) :
    N.cycleSwitchSet w = w.edges.toFinset.filter (· ∈ N.switches) := rfl

/-- Membership characterization for `SwitchNetwork.cycleSwitchSet`. -/
@[simp, grind =]
theorem mem_cycleSwitchSet_iff (N : SwitchNetwork V B) [DecidableEq V] {zSw : Sym2 V → ℝ}
    {v : V} (w : (N.activeGraph zSw).Walk v v) {e : Sym2 V} :
    e ∈ N.cycleSwitchSet w ↔ e ∈ w.edges ∧ e ∈ N.switches := by simp [cycleSwitchSet_def]

/-- Every edge in `N.cycleSwitchSet w` belongs to `N.switches`. -/
theorem cycleSwitchSet_subset_switches (N : SwitchNetwork V B) [DecidableEq V]
    {zSw : Sym2 V → ℝ} {v : V} (w : (N.activeGraph zSw).Walk v v) :
    N.cycleSwitchSet w ⊆ N.switches := fun _ he ↦ ((N.mem_cycleSwitchSet_iff w).mp he).2

/-- If `N.graph.deleteEdges N.switches` is acyclic, every cycle `w` in `N.activeGraph zSw`
contains at least one controllable switch. -/
theorem cycleSwitchSet_nonempty (N : SwitchNetwork V B) [DecidableEq V] {zSw : Sym2 V → ℝ}
    {v : V} (w : (N.activeGraph zSw).Walk v v) (hw : w.IsCycle)
    (hfixed : (N.graph.deleteEdges (N.switches : Set (Sym2 V))).IsAcyclic) :
    (N.cycleSwitchSet w).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : ∀ e ∈ w.edges,
      e ∈ (N.graph.deleteEdges (N.switches : Set (Sym2 V))).edgeSet := fun e he ↦ by
    have hns : e ∉ N.switches := fun hsw ↦ by
      have hmem := (N.mem_cycleSwitchSet_iff w).mpr ⟨he, hsw⟩
      rw [hemp] at hmem; exact Finset.notMem_empty e hmem
    have he_act := w.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, N.activeGraph_def, SimpleGraph.fromEdgeSet_adj] at he_act
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
      exact he_act.1.elim (fun ⟨hG, _⟩ ↦ ⟨hG, hns⟩) fun ⟨hsw, _⟩ ↦ (hns hsw).elim
  exact hfixed (w.transfer _ hsub) (hw.transfer hsub)

/-- Under `[IsSwitchNetwork N]`, if any MCF-radial configuration exists, every cycle `w` in
`N.activeGraph zSw` contains at least one controllable switch. -/
theorem cycleSwitchSet_nonempty_of_exists_isMcfRadial (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] (hex : ∃ zSw₀ : Sym2 V → ℝ, IsMcfRadial N zSw₀)
    {zSw : Sym2 V → ℝ} {v : V} (w : (N.activeGraph zSw).Walk v v) (hw : w.IsCycle) :
    (N.cycleSwitchSet w).Nonempty :=
  let ⟨_, hz₀⟩ := hex; N.cycleSwitchSet_nonempty w hw (fixedGraph_isAcyclic_of_isMcfRadial N hz₀)

end SwitchNetwork

/-- Any edge set `C` where every switch is closed (`zSw e = 1`) violates `IsCycleCutFeasible`. -/
theorem not_isCycleCutFeasible_of_forall_eq_one {C : Finset (Sym2 V)} {zSw : Sym2 V → ℝ}
    (h1 : ∀ e ∈ C, zSw e = 1) : ¬ IsCycleCutFeasible C zSw := by
  rw [isCycleCutFeasible_iff]
  have hsum : ∑ e ∈ C, zSw e = (C.card : ℝ) := (Finset.sum_congr rfl h1).trans (by simp)
  linarith

/-- Any cycle `w` in `N.activeGraph zSwCand` violates `IsCycleCutFeasible (N.cycleSwitchSet w)`
at `zSwCand`. -/
theorem not_isCycleCutFeasible_cycleSwitchSet (N : SwitchNetwork V B) [DecidableEq V]
    {zSwCand : Sym2 V → ℝ} {v : V} (w : (N.activeGraph zSwCand).Walk v v) :
    ¬ IsCycleCutFeasible (N.cycleSwitchSet w) zSwCand := by
  refine not_isCycleCutFeasible_of_forall_eq_one fun e he ↦ ?_
  obtain ⟨he_w, he_sw⟩ := (N.mem_cycleSwitchSet_iff w).mp he
  have he_act := w.edges_subset_edgeSet he_w
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, N.activeGraph_def, SimpleGraph.fromEdgeSet_adj] at he_act
    exact he_act.1.elim (fun ⟨_, hnot⟩ ↦ (hnot he_sw).elim) (·.2)

/-- Every MCF-radial binary switch configuration `zSw` satisfies `IsCycleCutFeasible` on
`N.cycleSwitchSet w` for any cycle `w` in `N.activeGraph zSwCand`. -/
theorem isCycleCutFeasible_cycleSwitchSet_of_isMcfRadial (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [DecidableEq V] {zSwCand zSw : Sym2 V → ℝ} {v : V}
    {w : (N.activeGraph zSwCand).Walk v v} (hw : w.IsCycle)
    (hbin : ∀ e ∈ N.switches, Optimization.IsBinary (zSw e)) (hMcf : IsMcfRadial N zSw) :
    IsCycleCutFeasible (N.cycleSwitchSet w) zSw := by
  by_contra hnot; rw [isCycleCutFeasible_iff] at hnot; push Not at hnot
  have hall1 : ∀ e ∈ N.cycleSwitchSet w, zSw e = 1 := fun e he ↦ by
    by_contra hne1
    have hle := sum_le_card_sub_one_of_exists_eq_zero (N.cycleSwitchSet w) zSw
      (fun e' he' ↦ hbin e' (N.cycleSwitchSet_subset_switches w he'))
      ⟨e, he, (hbin e (N.cycleSwitchSet_subset_switches w he)).eq_zero_of_ne_one hne1⟩
    linarith
  have hsub : ∀ e ∈ w.edges, e ∈ (N.activeGraph zSw).edgeSet := fun e he_w ↦ by
    have he_cand := w.edges_subset_edgeSet he_w
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, N.activeGraph_def, SimpleGraph.fromEdgeSet_adj] at he_cand
      rw [SimpleGraph.mem_edgeSet, N.activeGraph_adj zSw]
      exact he_cand.1.elim (fun ⟨hG, hns⟩ ↦ ⟨hG, Or.inl hns⟩) fun ⟨hsw, _⟩ ↦
        ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr hsw),
          Or.inr (hall1 s(x, y) ((N.mem_cycleSwitchSet_iff w).mpr ⟨he_w, hsw⟩))⟩
  exact ((isMcfRadial_iff_isAcyclic N zSw).mp hMcf) (w.transfer _ hsub) (hw.transfer hsub)

/-- **Validity of Cycle-Elimination Cuts**: `N.cycleSwitchSet w` is a nonempty subset of
`N.switches` whose cycle cut rejects `zSwCand` while preserving every binary MCF-radial config. -/
theorem cycle_cut_validity (N : SwitchNetwork V B) [IsSwitchNetwork N] [Fintype V]
    [DecidableEq V] {zSwCand : Sym2 V → ℝ} {v : V}
    (w : (N.activeGraph zSwCand).Walk v v) (hw : w.IsCycle)
    (hfixed : (N.graph.deleteEdges (N.switches : Set (Sym2 V))).IsAcyclic) :
    (N.cycleSwitchSet w).Nonempty ∧ N.cycleSwitchSet w ⊆ N.switches ∧
      ¬ IsCycleCutFeasible (N.cycleSwitchSet w) zSwCand ∧
      ∀ zSw : Sym2 V → ℝ, (∀ e ∈ N.switches, Optimization.IsBinary (zSw e)) →
        IsMcfRadial N zSw → IsCycleCutFeasible (N.cycleSwitchSet w) zSw :=
  ⟨N.cycleSwitchSet_nonempty w hw hfixed, N.cycleSwitchSet_subset_switches w,
    not_isCycleCutFeasible_cycleSwitchSet N w,
    fun _ hbin hMcf ↦ isCycleCutFeasible_cycleSwitchSet_of_isMcfRadial N hw hbin hMcf⟩

/-- Fundamental cyclomatic identity for `N.activeGraph zSw`. -/
theorem cyclomaticNumber_activeGraph_add_card_verts (N : SwitchNetwork V B) [Fintype V]
    (zSw : Sym2 V → ℝ) [Fintype (N.activeGraph zSw).edgeSet] :
    (N.activeGraph zSw).cyclomaticNumber + Fintype.card V =
      (N.activeGraph zSw).edgeFinset.card + Nat.card (N.activeGraph zSw).ConnectedComponent :=
  SimpleGraph.cyclomaticNumber_add_card_verts (N.activeGraph zSw)

/-- Cyclomatic-number upper bound for `N.activeGraph zSw` in terms of `N.graph.edgeFinset`. -/
theorem cyclomaticNumber_activeGraph_le (N : SwitchNetwork V B) [IsSwitchNetwork N] [Fintype V]
    [Fintype N.graph.edgeSet] (zSw : Sym2 V → ℝ) [Fintype (N.activeGraph zSw).edgeSet] :
    (N.activeGraph zSw).cyclomaticNumber ≤ N.graph.edgeFinset.card +
      Nat.card (N.activeGraph zSw).ConnectedComponent - Fintype.card V := by
  rw [SimpleGraph.cyclomaticNumber_def]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.card_le_card fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (N.activeGraph_le_graph zSw) he) _) _

/-- Equivalence between vanishing cyclomatic number of `N.activeGraph zSw` and `IsMcfRadial`. -/
theorem cyclomaticNumber_activeGraph_eq_zero_iff (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] (zSw : Sym2 V → ℝ) [Fintype (N.activeGraph zSw).edgeSet] :
    (N.activeGraph zSw).cyclomaticNumber = 0 ↔ IsMcfRadial N zSw :=
  (SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic).trans (isMcfRadial_iff_isAcyclic N zSw).symm

/-- Binary cycle-space dimension upper bound for `N.activeGraph zSw`. -/
theorem finrank_cycleSpace_activeGraph_le (N : SwitchNetwork V B) [IsSwitchNetwork N] [Fintype V]
    [DecidableEq V] [Fintype N.graph.edgeSet] (zSw : Sym2 V → ℝ)
    [Fintype (N.activeGraph zSw).edgeSet] :
    Module.finrank (ZMod 2) (N.activeGraph zSw).cycleSpace ≤ N.graph.edgeFinset.card +
      Nat.card (N.activeGraph zSw).ConnectedComponent - Fintype.card V := by
  rw [SimpleGraph.finrank_cycleSpace]; exact cyclomaticNumber_activeGraph_le N zSw

end CycleCuts

/-! ### Sections 5.3–5.4: Leader Allocation Cuts and Exact Linearization -/

section LeaderCuts

variable {V B : Type*}

namespace SwitchNetwork

/-- External controllable switches crossing the boundary of vertex set `C`. -/
noncomputable def ccExternalSwitches (N : SwitchNetwork V B) (C : Finset V) :
    Finset (Sym2 V) := by
  classical exact N.switches.filter (fun e ↦ (∃ u ∈ e, u ∈ C) ∧ (∃ v ∈ e, v ∉ C))
/-- Definitional unfolding lemma for `SwitchNetwork.ccExternalSwitches`. -/
theorem ccExternalSwitches_def (N : SwitchNetwork V B) (C : Finset V)
    [DecidablePred fun e : Sym2 V ↦ (∃ u ∈ e, u ∈ C) ∧ (∃ v ∈ e, v ∉ C)] :
    N.ccExternalSwitches C =
      N.switches.filter (fun e ↦ (∃ u ∈ e, u ∈ C) ∧ (∃ v ∈ e, v ∉ C)) := by
  classical dsimp only [ccExternalSwitches]; exact Finset.filter_congr_decidable ..
/-- Membership characterization for `SwitchNetwork.ccExternalSwitches`. -/
@[simp, grind =] theorem mem_ccExternalSwitches_iff (N : SwitchNetwork V B) {C : Finset V}
    {e : Sym2 V} :
    e ∈ N.ccExternalSwitches C ↔ e ∈ N.switches ∧ (∃ u ∈ e, u ∈ C) ∧ (∃ v ∈ e, v ∉ C) := by
  classical rw [ccExternalSwitches_def, Finset.mem_filter]
/-- Every external switch of `C` belongs to `N.switches`. -/
theorem ccExternalSwitches_subset_switches (N : SwitchNetwork V B) (C : Finset V) :
    N.ccExternalSwitches C ⊆ N.switches := fun _ he ↦ ((N.mem_ccExternalSwitches_iff).mp he).1

/-- Internal controllable switches having both endpoints inside `C`. -/
noncomputable def ccInternalSwitches (N : SwitchNetwork V B) (C : Finset V) : Finset (Sym2 V) := by
  classical exact N.switches.filter (fun e ↦ ∀ u ∈ e, u ∈ C)
/-- Definitional unfolding lemma for `SwitchNetwork.ccInternalSwitches`. -/
theorem ccInternalSwitches_def (N : SwitchNetwork V B) (C : Finset V)
    [DecidablePred fun e : Sym2 V ↦ ∀ u ∈ e, u ∈ C] :
    N.ccInternalSwitches C = N.switches.filter (fun e ↦ ∀ u ∈ e, u ∈ C) := by
  classical dsimp only [ccInternalSwitches]; exact Finset.filter_congr_decidable ..
/-- Membership characterization for `SwitchNetwork.ccInternalSwitches`. -/
@[simp, grind =] theorem mem_ccInternalSwitches_iff (N : SwitchNetwork V B) {C : Finset V}
    {e : Sym2 V} : e ∈ N.ccInternalSwitches C ↔ e ∈ N.switches ∧ ∀ u ∈ e, u ∈ C := by
  classical rw [ccInternalSwitches_def, Finset.mem_filter]
/-- Every internal switch of `C` belongs to `N.switches`. -/
theorem ccInternalSwitches_subset_switches (N : SwitchNetwork V B) (C : Finset V) :
    N.ccInternalSwitches C ⊆ N.switches := fun _ he ↦ ((N.mem_ccInternalSwitches_iff).mp he).1

/-- Active internal switches within `C` under switch configuration `zSw`. -/
noncomputable def ccActiveInternalSwitches (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ)
    (C : Finset V) : Finset (Sym2 V) := by
  classical exact (N.ccInternalSwitches C).filter (fun e ↦ zSw e = 1)
/-- Definitional unfolding lemma for `SwitchNetwork.ccActiveInternalSwitches`. -/
theorem ccActiveInternalSwitches_def (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (C : Finset V)
    [DecidablePred fun e : Sym2 V ↦ zSw e = 1] :
    N.ccActiveInternalSwitches zSw C = (N.ccInternalSwitches C).filter (fun e ↦ zSw e = 1) := by
  classical dsimp only [ccActiveInternalSwitches]; exact Finset.filter_congr_decidable ..
/-- Membership characterization for `SwitchNetwork.ccActiveInternalSwitches`. -/
@[simp, grind =] theorem mem_ccActiveInternalSwitches_iff (N : SwitchNetwork V B) {zSw : Sym2 V → ℝ}
    {C : Finset V} {e : Sym2 V} :
    e ∈ N.ccActiveInternalSwitches zSw C ↔ e ∈ N.switches ∧ (∀ u ∈ e, u ∈ C) ∧ zSw e = 1 := by
  classical rw [ccActiveInternalSwitches_def, Finset.mem_filter, mem_ccInternalSwitches_iff]
  exact and_assoc
/-- Every active internal switch belongs to `N.ccInternalSwitches C`. -/
theorem ccActiveInternalSwitches_subset_ccInternalSwitches (N : SwitchNetwork V B)
    (zSw : Sym2 V → ℝ) (C : Finset V) :
    N.ccActiveInternalSwitches zSw C ⊆ N.ccInternalSwitches C := fun _ he ↦
  let h := (N.mem_ccActiveInternalSwitches_iff).mp he
  (N.mem_ccInternalSwitches_iff).mpr ⟨h.1, h.2.1⟩
/-- Every active internal switch belongs to `N.switches`. -/
theorem ccActiveInternalSwitches_subset_switches (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ)
    (C : Finset V) : N.ccActiveInternalSwitches zSw C ⊆ N.switches :=
  (N.ccActiveInternalSwitches_subset_ccInternalSwitches zSw C).trans
    (N.ccInternalSwitches_subset_switches C)

/-- External switches and internal switches of `C` are disjoint. -/
theorem disjoint_ccExternalSwitches_ccInternalSwitches (N : SwitchNetwork V B) (C : Finset V) :
    Disjoint (N.ccExternalSwitches C) (N.ccInternalSwitches C) := by
  rw [Finset.disjoint_left]; intro e hex hin
  obtain ⟨_, _, v, hv, hvnot⟩ := (N.mem_ccExternalSwitches_iff).mp hex
  exact hvnot (((N.mem_ccInternalSwitches_iff).mp hin).2 v hv)

/-- Finset of base blocks intersecting `C`. -/
def ccBlockSet (N : SwitchNetwork V B) [DecidableEq B] (C : Finset V) : Finset B :=
  C.image N.blockOf
/-- Definitional unfolding lemma for `SwitchNetwork.ccBlockSet`. -/
theorem ccBlockSet_def (N : SwitchNetwork V B) [DecidableEq B] (C : Finset V) :
    N.ccBlockSet C = C.image N.blockOf := rfl
/-- Membership characterization for `SwitchNetwork.ccBlockSet`. -/
@[simp, grind =] theorem mem_ccBlockSet_iff (N : SwitchNetwork V B) [DecidableEq B] {C : Finset V}
    {ℓ : B} : ℓ ∈ N.ccBlockSet C ↔ ∃ u ∈ C, N.blockOf u = ℓ := by simp [ccBlockSet_def]

/-- Finset of candidate leader (provider) vertices contained in `C`. -/
def ccCandidateLeaders (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] (C : Finset V) :
    Finset V := N.providers.filter (· ∈ C)
/-- Definitional unfolding lemma for `SwitchNetwork.ccCandidateLeaders`. -/
theorem ccCandidateLeaders_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] (C : Finset V) :
    N.ccCandidateLeaders C = N.providers.filter (· ∈ C) := rfl
/-- Membership characterization for `SwitchNetwork.ccCandidateLeaders`. -/
@[simp, grind =] theorem mem_ccCandidateLeaders_iff (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] {C : Finset V} {g : V} :
    g ∈ N.ccCandidateLeaders C ↔ N.role g = .provider ∧ g ∈ C := by
  simp [ccCandidateLeaders_def, mem_providers_iff]
/-- Every candidate leader in `C` is a network provider in `N.providers`. -/
theorem ccCandidateLeaders_subset_providers (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (C : Finset V) : N.ccCandidateLeaders C ⊆ N.providers := fun _ hg ↦
  (N.mem_providers_iff).mpr ((N.mem_ccCandidateLeaders_iff).mp hg).1
/-- For `C = c.supp.toFinset`, candidate leaders coincide with `N.ccProviders zSw c`. -/
theorem ccCandidateLeaders_supp_eq_ccProviders (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) (c : (N.activeGraph zSw).ConnectedComponent) [Fintype c.supp] :
    N.ccCandidateLeaders c.supp.toFinset = N.ccProviders zSw c := by
  ext g; simp [mem_ccCandidateLeaders_iff, mem_ccProviders_iff]

end SwitchNetwork

/-- Nonlinear component activation product `Phi(C)` for `C` and internal switches `S_in`. -/
noncomputable def leaderPhi (N : SwitchNetwork V B) [DecidableEq B] (C : Finset V)
    (S_in : Finset (Sym2 V)) (x : GridDecision V B) : ℝ :=
  (∏ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) * (∏ e ∈ S_in, x.zSw e) *
    (∏ ℓ ∈ N.ccBlockSet C, x.zBl ℓ)

/-- Definitional unfolding lemma for `leaderPhi`. -/
theorem leaderPhi_def (N : SwitchNetwork V B) [DecidableEq B] (C : Finset V)
    (S_in : Finset (Sym2 V)) (x : GridDecision V B) : leaderPhi N C S_in x =
    (∏ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) * (∏ e ∈ S_in, x.zSw e) *
      (∏ ℓ ∈ N.ccBlockSet C, x.zBl ℓ) := rfl

/-- Pointwise evaluation lemma for `leaderPhi`. -/
@[simp, grind =]
theorem leaderPhi_apply (N : SwitchNetwork V B) [DecidableEq B] (C : Finset V)
    (S_in : Finset (Sym2 V)) (x : GridDecision V B) : leaderPhi N C S_in x =
    (∏ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) * (∏ e ∈ S_in, x.zSw e) *
      (∏ ℓ ∈ N.ccBlockSet C, x.zBl ℓ) := rfl

section CutPredicates

variable (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
  (C : Finset V) (S_in : Finset (Sym2 V)) (x : GridDecision V B)

/-- Nonlinear lower-bound leader allocation cut. -/
noncomputable def IsNonlinearLeaderLbCutFeasible : Prop :=
  leaderPhi N C S_in x ≤ ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g
/-- Definitional unfolding lemma for `IsNonlinearLeaderLbCutFeasible`. -/
theorem isNonlinearLeaderLbCutFeasible_def : IsNonlinearLeaderLbCutFeasible N C S_in x =
    (leaderPhi N C S_in x ≤ ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g) := rfl
/-- Characterization of `IsNonlinearLeaderLbCutFeasible`. -/
@[simp, grind =] theorem isNonlinearLeaderLbCutFeasible_iff :
    IsNonlinearLeaderLbCutFeasible N C S_in x ↔
      leaderPhi N C S_in x ≤ ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g := Iff.rfl

/-- Nonlinear upper-bound leader allocation cut. -/
noncomputable def IsNonlinearLeaderUbCutFeasible : Prop :=
  ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ ((N.ccCandidateLeaders C).card : ℝ) +
    ((N.kappa : ℝ) - ((N.ccCandidateLeaders C).card : ℝ)) * leaderPhi N C S_in x
/-- Definitional unfolding lemma for `IsNonlinearLeaderUbCutFeasible`. -/
theorem isNonlinearLeaderUbCutFeasible_def : IsNonlinearLeaderUbCutFeasible N C S_in x =
    (∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ ((N.ccCandidateLeaders C).card : ℝ) +
      ((N.kappa : ℝ) - ((N.ccCandidateLeaders C).card : ℝ)) * leaderPhi N C S_in x) := rfl
/-- Characterization of `IsNonlinearLeaderUbCutFeasible`. -/
@[simp, grind =] theorem isNonlinearLeaderUbCutFeasible_iff :
    IsNonlinearLeaderUbCutFeasible N C S_in x ↔
      ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ ((N.ccCandidateLeaders C).card : ℝ) +
        ((N.kappa : ℝ) - ((N.ccCandidateLeaders C).card : ℝ)) * leaderPhi N C S_in x := Iff.rfl

/-- Combined nonlinear leader allocation cut. -/
noncomputable def IsNonlinearLeaderCutFeasible : Prop :=
  IsNonlinearLeaderLbCutFeasible N C S_in x ∧ IsNonlinearLeaderUbCutFeasible N C S_in x
/-- Definitional unfolding lemma for `IsNonlinearLeaderCutFeasible`. -/
theorem isNonlinearLeaderCutFeasible_def : IsNonlinearLeaderCutFeasible N C S_in x =
    (IsNonlinearLeaderLbCutFeasible N C S_in x ∧ IsNonlinearLeaderUbCutFeasible N C S_in x) := rfl
/-- Characterization of `IsNonlinearLeaderCutFeasible`. -/
@[simp, grind =] theorem isNonlinearLeaderCutFeasible_iff :
    IsNonlinearLeaderCutFeasible N C S_in x ↔
      IsNonlinearLeaderLbCutFeasible N C S_in x ∧
        IsNonlinearLeaderUbCutFeasible N C S_in x := Iff.rfl

/-- Exact linearized lower-bound leader allocation cut. -/
noncomputable def IsLinearLeaderLbCutFeasible : Prop :=
  (∑ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) + (∑ e ∈ S_in, x.zSw e) +
    (∑ ℓ ∈ N.ccBlockSet C, x.zBl ℓ) - ((N.ccExternalSwitches C).card : ℝ) -
    (S_in.card : ℝ) - ((N.ccBlockSet C).card : ℝ) + 1 ≤ ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g
/-- Definitional unfolding lemma for `IsLinearLeaderLbCutFeasible`. -/
theorem isLinearLeaderLbCutFeasible_def : IsLinearLeaderLbCutFeasible N C S_in x =
    ((∑ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) + (∑ e ∈ S_in, x.zSw e) +
      (∑ ℓ ∈ N.ccBlockSet C, x.zBl ℓ) - ((N.ccExternalSwitches C).card : ℝ) -
      (S_in.card : ℝ) - ((N.ccBlockSet C).card : ℝ) + 1 ≤
        ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g) := rfl
/-- Characterization of `IsLinearLeaderLbCutFeasible`. -/
@[simp, grind =] theorem isLinearLeaderLbCutFeasible_iff :
    IsLinearLeaderLbCutFeasible N C S_in x ↔
      (∑ e ∈ N.ccExternalSwitches C, (1 - x.zSw e)) + (∑ e ∈ S_in, x.zSw e) +
        (∑ ℓ ∈ N.ccBlockSet C, x.zBl ℓ) - ((N.ccExternalSwitches C).card : ℝ) -
        (S_in.card : ℝ) - ((N.ccBlockSet C).card : ℝ) + 1 ≤
          ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g := Iff.rfl

/-- Exact linearized upper-bound leader allocation cut. -/
noncomputable def IsLinearLeaderUbCutFeasible : Prop :=
  ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ (N.kappa : ℝ) +
    (((N.ccCandidateLeaders C).card : ℝ) - (N.kappa : ℝ)) *
      ((∑ e ∈ N.ccExternalSwitches C, x.zSw e) + (∑ e ∈ S_in, (1 - x.zSw e)) +
        (∑ ℓ ∈ N.ccBlockSet C, (1 - x.zBl ℓ)))
/-- Definitional unfolding lemma for `IsLinearLeaderUbCutFeasible`. -/
theorem isLinearLeaderUbCutFeasible_def : IsLinearLeaderUbCutFeasible N C S_in x =
    (∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ (N.kappa : ℝ) +
      (((N.ccCandidateLeaders C).card : ℝ) - (N.kappa : ℝ)) *
        ((∑ e ∈ N.ccExternalSwitches C, x.zSw e) + (∑ e ∈ S_in, (1 - x.zSw e)) +
          (∑ ℓ ∈ N.ccBlockSet C, (1 - x.zBl ℓ)))) := rfl
/-- Characterization of `IsLinearLeaderUbCutFeasible`. -/
@[simp, grind =] theorem isLinearLeaderUbCutFeasible_iff :
    IsLinearLeaderUbCutFeasible N C S_in x ↔
      ∑ g ∈ N.ccCandidateLeaders C, x.zLdr g ≤ (N.kappa : ℝ) +
        (((N.ccCandidateLeaders C).card : ℝ) - (N.kappa : ℝ)) *
          ((∑ e ∈ N.ccExternalSwitches C, x.zSw e) + (∑ e ∈ S_in, (1 - x.zSw e)) +
            (∑ ℓ ∈ N.ccBlockSet C, (1 - x.zBl ℓ))) := Iff.rfl

/-- Combined exact linearized leader allocation cut. -/
noncomputable def IsLinearLeaderCutFeasible : Prop :=
  IsLinearLeaderLbCutFeasible N C S_in x ∧ IsLinearLeaderUbCutFeasible N C S_in x
/-- Definitional unfolding lemma for `IsLinearLeaderCutFeasible`. -/
theorem isLinearLeaderCutFeasible_def : IsLinearLeaderCutFeasible N C S_in x =
    (IsLinearLeaderLbCutFeasible N C S_in x ∧ IsLinearLeaderUbCutFeasible N C S_in x) := rfl
/-- Characterization of `IsLinearLeaderCutFeasible`. -/
@[simp, grind =] theorem isLinearLeaderCutFeasible_iff :
    IsLinearLeaderCutFeasible N C S_in x ↔
      IsLinearLeaderLbCutFeasible N C S_in x ∧ IsLinearLeaderUbCutFeasible N C S_in x := Iff.rfl

end CutPredicates

private lemma leaderPhi_isBinary (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] [Fintype N.graph.edgeSet] (C : Finset V) (S_in : Finset (Sym2 V))
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) :
    Optimization.IsBinary (leaderPhi N C S_in x) := by
  rw [isBinaryDecision_iff] at hbin
  have hin : ∀ e ∈ S_in, Optimization.IsBinary (x.zSw e) := fun e _ ↦ by
    by_cases hsw : e ∈ N.switches
    · exact hbin.1 e hsw
    · rw [hbin.2.1 e hsw]; exact Optimization.isBinary_zero
  rw [leaderPhi_apply]; exact ((prod_isBinary _ _ fun e he ↦
    (hbin.1 e (N.ccExternalSwitches_subset_switches C he)).one_sub).mul
    (prod_isBinary _ _ hin)).mul (prod_isBinary _ _ fun ℓ _ ↦ hbin.2.2.1 ℓ)

private lemma leaderPhi_eq_one_iff (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq B] [Fintype N.graph.edgeSet] (C : Finset V) (S_in : Finset (Sym2 V))
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) :
    leaderPhi N C S_in x = 1 ↔ (∀ e ∈ N.ccExternalSwitches C, x.zSw e = 0) ∧
      (∀ e ∈ S_in, x.zSw e = 1) ∧ (∀ ℓ ∈ N.ccBlockSet C, x.zBl ℓ = 1) := by
  rw [isBinaryDecision_iff] at hbin
  have hex_b : ∀ e ∈ N.ccExternalSwitches C, Optimization.IsBinary (1 - x.zSw e) :=
    fun e he ↦ (hbin.1 e (N.ccExternalSwitches_subset_switches C he)).one_sub
  have hin_b : ∀ e ∈ S_in, Optimization.IsBinary (x.zSw e) := fun e _ ↦ by
    by_cases hsw : e ∈ N.switches
    · exact hbin.1 e hsw
    · rw [hbin.2.1 e hsw]; exact Optimization.isBinary_zero
  have hbl_b : ∀ ℓ ∈ N.ccBlockSet C, Optimization.IsBinary (x.zBl ℓ) := fun ℓ _ ↦ hbin.2.2.1 ℓ
  rw [leaderPhi_apply, ((prod_isBinary _ _ hex_b).mul (prod_isBinary _ _ hin_b)).mul_eq_one_iff
      (prod_isBinary _ _ hbl_b),
    (prod_isBinary _ _ hex_b).mul_eq_one_iff (prod_isBinary _ _ hin_b),
    prod_eq_one_iff_of_isBinary _ _ hex_b, prod_eq_one_iff_of_isBinary _ _ hin_b,
    prod_eq_one_iff_of_isBinary _ _ hbl_b, and_assoc]
  exact and_congr ⟨fun h e he ↦ by have := h e he; linarith,
    fun h e he ↦ by rw [h e he, sub_zero]⟩ Iff.rfl

/-- **Preservation of Nonlinear Leader Allocation Cuts (General Reachability Form)**:
for any nonempty, block-closed `C` internally connected in `N.graph` without switches outside
`S_in`, every binary decision `x` satisfying `IsCCLeaderBounded N x` satisfies
`IsNonlinearLeaderCutFeasible N C S_in x`. -/
theorem isNonlinearLeaderCutFeasible_of_reachable (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C : Finset V} {S_in : Finset (Sym2 V)} (hC_ne : C.Nonempty)
    (hC_block : ∀ u v : V, N.blockOf u = N.blockOf v → (u ∈ C ↔ v ∈ C))
    (hC_conn : ∀ u ∈ C, ∀ v ∈ C,
      (N.graph.deleteEdges ((N.switches : Set (Sym2 V)) \ (S_in : Set (Sym2 V)))).Reachable u v)
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcc : IsCCLeaderBounded N x) :
    IsNonlinearLeaderCutFeasible N C S_in x := by
  classical
  have hbin' := hbin; rw [isBinaryDecision_iff] at hbin'
  have hldr_bin : ∀ g ∈ N.ccCandidateLeaders C, Optimization.IsBinary (x.zLdr g) :=
    fun g hg ↦ hbin'.2.2.2.1 g (N.ccCandidateLeaders_subset_providers C hg)
  rcases leaderPhi_isBinary N C S_in hbin with hphi0 | hphi1
  · rw [isNonlinearLeaderCutFeasible_iff, isNonlinearLeaderLbCutFeasible_iff,
      isNonlinearLeaderUbCutFeasible_iff, hphi0, mul_zero, add_zero]
    exact ⟨sum_nonneg_of_isBinary _ _ hldr_bin, sum_le_card_of_isBinary _ _ hldr_bin⟩
  · obtain ⟨hex0, hin1, hbl1⟩ := (leaderPhi_eq_one_iff N C S_in hbin).mp hphi1
    have hdel_le : N.graph.deleteEdges ((N.switches : Set (Sym2 V)) \ (S_in : Set (Sym2 V))) ≤
        N.activeGraph x.zSw := fun u v huv ↦ by
      rw [SimpleGraph.deleteEdges_adj] at huv; rw [N.activeGraph_adj x.zSw]
      refine ⟨huv.1, ?_⟩; by_cases hsw : s(u, v) ∈ N.switches
      · exact Or.inr (hin1 s(u, v) (by
          by_contra hn; exact huv.2 ⟨Finset.mem_coe.mpr hsw, Finset.mem_coe.not.mpr hn⟩))
      · exact Or.inl hsw
    have hno_cross : ∀ ⦃u v : V⦄, (N.activeGraph x.zSw).Adj u v → (u ∈ C ↔ v ∈ C) := by
      intro u v hadj; rw [N.activeGraph_adj x.zSw] at hadj; rcases hadj.2 with hns | hz1
      · exact hC_block u v (IsSwitchNetwork.fixed_within_block hadj.1 hns)
      · by_cases hsw : s(u, v) ∈ N.switches
        · exact ⟨fun hu ↦ by by_contra hv; have := hex0 s(u, v) ((N.mem_ccExternalSwitches_iff).mpr
              ⟨hsw, ⟨u, Sym2.mem_mk_left u v, hu⟩, ⟨v, Sym2.mem_mk_right u v, hv⟩⟩); linarith,
            fun hv ↦ by by_contra hu; have := hex0 s(u, v) ((N.mem_ccExternalSwitches_iff).mpr
              ⟨hsw, ⟨v, Sym2.mem_mk_right u v, hv⟩, ⟨u, Sym2.mem_mk_left u v, hu⟩⟩); linarith⟩
        · exact hC_block u v (IsSwitchNetwork.fixed_within_block hadj.1 hsw)
    have hwalk_mem : ∀ ⦃u v : V⦄, (N.activeGraph x.zSw).Walk u v → (u ∈ C ↔ v ∈ C) := by
      intro u v w; induction w with
      | nil => exact Iff.rfl
      | @cons _ _ _ h _ ih => exact (hno_cross h).trans ih
    obtain ⟨u₀, hu₀⟩ := hC_ne; let c := (N.activeGraph x.zSw).connectedComponentMk u₀
    have hsupp_eq : ∀ v : V, v ∈ c.supp ↔ v ∈ C := fun v ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact ⟨fun hv ↦ let ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hv; (hwalk_mem w).mpr hu₀,
        fun hv ↦ SimpleGraph.ConnectedComponent.sound ((hC_conn v hv u₀ hu₀).mono hdel_le)⟩
    have hrep_mem : c.exists_rep.choose ∈ C := by
      rw [← hsupp_eq, SimpleGraph.ConnectedComponent.mem_supp_iff]; exact c.exists_rep.choose_spec
    have hact1 : ccActivation N x c = 1 := by
      rw [ccActivation_def]
      exact hbl1 _ ((N.mem_ccBlockSet_iff).mpr ⟨c.exists_rep.choose, hrep_mem, rfl⟩)
    have hprov_eq : N.ccCandidateLeaders C = N.ccProviders x.zSw c := by
      ext g; rw [N.mem_ccCandidateLeaders_iff, N.mem_ccProviders_iff, hsupp_eq g]
    have hbd := hcc c; rw [hact1, mul_one, ← hprov_eq] at hbd
    rw [isNonlinearLeaderCutFeasible_iff, isNonlinearLeaderLbCutFeasible_iff,
      isNonlinearLeaderUbCutFeasible_iff, hphi1, mul_one, add_sub_cancel]; exact hbd

/-- **Preservation of Nonlinear Leader Allocation Cuts (Induced Subgraph Form)**:
if `(N.graph.deleteEdges (N.switches \ S_in)).induce C` is connected and `C` is block-closed,
every binary decision `x` satisfying `IsCCLeaderBounded N x` satisfies
`IsNonlinearLeaderCutFeasible N C S_in x`. -/
theorem isNonlinearLeaderCutFeasible_of_induce_connected (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C : Finset V} {S_in : Finset (Sym2 V)}
    (hC_block : ∀ u v : V, N.blockOf u = N.blockOf v → (u ∈ C ↔ v ∈ C))
    (hC_ind : ((N.graph.deleteEdges
      ((N.switches : Set (Sym2 V)) \ (S_in : Set (Sym2 V)))).induce (C : Set V)).Connected)
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcc : IsCCLeaderBounded N x) :
    IsNonlinearLeaderCutFeasible N C S_in x := by
  obtain ⟨⟨u, hu⟩⟩ := hC_ind.nonempty
  refine isNonlinearLeaderCutFeasible_of_reachable N ⟨u, hu⟩ hC_block (fun a ha b hb ↦ ?_) hbin hcc
  obtain ⟨w⟩ := hC_ind ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨w.map (SimpleGraph.Embedding.induce (C : Set V)).toHom⟩

/-- **Preservation of Nonlinear Leader Allocation Cuts (Candidate-Component Form)**:
for any connected component `c` of `N.activeGraph zSwCand`, taking `C = c.supp.toFinset` and
`S_in = N.ccActiveInternalSwitches zSwCand C`, every binary `IsCCLeaderBounded` decision
satisfies `IsNonlinearLeaderCutFeasible N C S_in x`. -/
theorem isNonlinearLeaderCutFeasible_of_cc (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {zSwCand : Sym2 V → ℝ} (c : (N.activeGraph zSwCand).ConnectedComponent) [Fintype c.supp]
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcc : IsCCLeaderBounded N x) :
    IsNonlinearLeaderCutFeasible N c.supp.toFinset
      (N.ccActiveInternalSwitches zSwCand c.supp.toFinset) x := by
  let C := c.supp.toFinset; let S_in := N.ccActiveInternalSwitches zSwCand C
  have hC_ne : C.Nonempty := let ⟨u, hu⟩ := c.exists_rep
    ⟨u, Set.mem_toFinset.mpr (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hu)⟩
  have hC_block : ∀ u v : V, N.blockOf u = N.blockOf v → (u ∈ C ↔ v ∈ C) := fun u v huv ↦ by
    have hc_eq : (N.activeGraph zSwCand).connectedComponentMk u =
        (N.activeGraph zSwCand).connectedComponentMk v := SimpleGraph.ConnectedComponent.sound
      ((N.activeGraph_reachable_iff_blockSwitchGraph_reachable zSwCand).mpr (by rw [huv]))
    simp only [C, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff, hc_eq]
  have hC_conn : ∀ u ∈ C, ∀ v ∈ C, (N.graph.deleteEdges
      ((N.switches : Set (Sym2 V)) \ (S_in : Set (Sym2 V)))).Reachable u v := fun u hu v hv ↦ by
    have hu_supp : u ∈ c.supp := Set.mem_toFinset.mp hu
    have hv_supp : v ∈ c.supp := Set.mem_toFinset.mp hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu_supp hv_supp
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hu_supp.trans hv_supp.symm)
    have hsub : ∀ e ∈ w.edges, e ∈ (N.graph.deleteEdges
        ((N.switches : Set (Sym2 V)) \ (S_in : Set (Sym2 V)))).edgeSet := fun e he_w ↦ by
      have he_act := w.edges_subset_edgeSet he_w
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, N.activeGraph_adj zSwCand] at he_act
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]; refine ⟨he_act.1, ?_⟩
        rintro ⟨hsw, hnSin⟩; have hsw' : s(a, b) ∈ N.switches := Finset.mem_coe.mp hsw
        rcases he_act.2 with hns | hz1
        · exact hns hsw'
        · have hmem : ∀ z ∈ w.support, z ∈ C := fun z hz ↦ by
            rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact (SimpleGraph.ConnectedComponent.sound
              (w.takeUntil z hz).reachable.symm).trans hu_supp
          have ha_C := hmem a (w.fst_mem_support_of_mem_edges he_w)
          have hb_C := hmem b (w.snd_mem_support_of_mem_edges he_w)
          exact hnSin (Finset.mem_coe.mpr ((N.mem_ccActiveInternalSwitches_iff).mpr
            ⟨hsw', fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption, hz1⟩))
    exact ⟨w.transfer _ hsub⟩
  exact isNonlinearLeaderCutFeasible_of_reachable N hC_ne hC_block hC_conn hbin hcc

/-- For an active connected component `c` of `N.activeGraph xCand.zSw` (`ccActivation = 1`)
under `IsBinaryDecision` and `IsBlockConsistent`, `leaderPhi` equals `1`. -/
theorem leaderPhi_eq_one_of_ccActivation_eq_one (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {xCand : GridDecision V B} (hbin : IsBinaryDecision N xCand)
    (hcons : IsBlockConsistent N xCand) (c : (N.activeGraph xCand.zSw).ConnectedComponent)
    [Fintype c.supp] (hact : ccActivation N xCand c = 1) :
    leaderPhi N c.supp.toFinset
      (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) xCand = 1 := by
  let C := c.supp.toFinset; let S_in := N.ccActiveInternalSwitches xCand.zSw C
  rw [leaderPhi_eq_one_iff N C S_in hbin]
  refine ⟨?_, fun e he ↦ ((N.mem_ccActiveInternalSwitches_iff).mp he).2.2, ?_⟩
  · intro e he
    obtain ⟨hsw, ⟨u, hu, huC⟩, ⟨v, hv, hvC⟩⟩ := (N.mem_ccExternalSwitches_iff).mp he
    have hbin' := hbin; rw [isBinaryDecision_iff] at hbin'
    rcases hbin'.1 e hsw with hz0 | hz1
    · exact hz0
    · exfalso; have hne : u ≠ v := fun huv ↦ hvC (huv ▸ huC)
      have he_eq : e = s(u, v) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      have hadj : (N.activeGraph xCand.zSw).Adj u v := (N.activeGraph_adj xCand.zSw).mpr
        ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr (he_eq ▸ hsw)),
          Or.inr (he_eq ▸ hz1)⟩
      have hu_supp : (N.activeGraph xCand.zSw).connectedComponentMk u = c := by
        rw [← SimpleGraph.ConnectedComponent.mem_supp_iff]; exact Set.mem_toFinset.mp huC
      exact hvC (Set.mem_toFinset.mpr (by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm).trans hu_supp))
  · intro ℓ hℓ; obtain ⟨u, huC, rfl⟩ := (N.mem_ccBlockSet_iff).mp hℓ
    rw [← ccActivation_eq_zBl_of_mem_supp N hcons (Set.mem_toFinset.mp huC), hact]

/-- Lower-bound violation on an active component eliminates `xCand`. -/
theorem not_isNonlinearLeaderLbCutFeasible_of_cc (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {xCand : GridDecision V B} (hbin : IsBinaryDecision N xCand)
    (hcons : IsBlockConsistent N xCand) (c : (N.activeGraph xCand.zSw).ConnectedComponent)
    [Fintype c.supp] (hact : ccActivation N xCand c = 1)
    (hlb : ∑ g ∈ N.ccProviders xCand.zSw c, xCand.zLdr g < 1) :
    ¬ IsNonlinearLeaderLbCutFeasible N c.supp.toFinset
      (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) xCand := by
  rw [isNonlinearLeaderLbCutFeasible_iff,
    leaderPhi_eq_one_of_ccActivation_eq_one N hbin hcons c hact,
    N.ccCandidateLeaders_supp_eq_ccProviders xCand.zSw c]; linarith

/-- Upper-bound violation on an active component eliminates `xCand`. -/
theorem not_isNonlinearLeaderUbCutFeasible_of_cc (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {xCand : GridDecision V B} (hbin : IsBinaryDecision N xCand)
    (hcons : IsBlockConsistent N xCand) (c : (N.activeGraph xCand.zSw).ConnectedComponent)
    [Fintype c.supp] (hact : ccActivation N xCand c = 1)
    (hub : (N.kappa : ℝ) < ∑ g ∈ N.ccProviders xCand.zSw c, xCand.zLdr g) :
    ¬ IsNonlinearLeaderUbCutFeasible N c.supp.toFinset
      (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) xCand := by
  rw [isNonlinearLeaderUbCutFeasible_iff,
    leaderPhi_eq_one_of_ccActivation_eq_one N hbin hcons c hact,
    N.ccCandidateLeaders_supp_eq_ccProviders xCand.zSw c, mul_one, add_sub_cancel]; linarith

/-- **Validity of Leader Allocation Cuts**: for any incumbent `xCand` satisfying binary and
block-consistency constraints and an active CC `c` violating leader count bounds, the cut for
`(c.supp.toFinset, N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset)` has `leaderPhi = 1`,
eliminates `xCand`, and preserves every binary configuration satisfying `IsCCLeaderBounded`. -/
theorem leader_cut_validity (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {xCand : GridDecision V B} (hbin : IsBinaryDecision N xCand)
    (hcons : IsBlockConsistent N xCand) (c : (N.activeGraph xCand.zSw).ConnectedComponent)
    [Fintype c.supp] (hact : ccActivation N xCand c = 1)
    (hviol : ∑ g ∈ N.ccProviders xCand.zSw c, xCand.zLdr g < 1 ∨
      (N.kappa : ℝ) < ∑ g ∈ N.ccProviders xCand.zSw c, xCand.zLdr g) :
    leaderPhi N c.supp.toFinset (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) xCand = 1 ∧
      ¬ IsNonlinearLeaderCutFeasible N c.supp.toFinset
        (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) xCand ∧
      ∀ x : GridDecision V B, IsBinaryDecision N x → IsCCLeaderBounded N x →
        IsNonlinearLeaderCutFeasible N c.supp.toFinset
          (N.ccActiveInternalSwitches xCand.zSw c.supp.toFinset) x := by
  refine ⟨leaderPhi_eq_one_of_ccActivation_eq_one N hbin hcons c hact, ?_,
    fun x hx_bin hx_cc ↦ isNonlinearLeaderCutFeasible_of_cc N c hx_bin hx_cc⟩
  rw [isNonlinearLeaderCutFeasible_iff]; rintro ⟨hlb_ok, hub_ok⟩
  rcases hviol with hlt | hgt
  · exact not_isNonlinearLeaderLbCutFeasible_of_cc N hbin hcons c hact hlt hlb_ok
  · exact not_isNonlinearLeaderUbCutFeasible_of_cc N hbin hcons c hact hgt hub_ok

/-- **Exact Linearization (Lower Bound)**: for `S_in ⊆ N.switches` and binary `x`,
`IsLinearLeaderLbCutFeasible N C S_in x ↔ IsNonlinearLeaderLbCutFeasible N C S_in x`. -/
theorem linear_lb_cut_iff_nonlinear (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (C : Finset V) {S_in : Finset (Sym2 V)} (hSin : S_in ⊆ N.switches)
    {x : GridDecision V B} (hzSw : ∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e))
    (hzBl : ∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ))
    (hzLdr : ∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) :
    IsLinearLeaderLbCutFeasible N C S_in x ↔ IsNonlinearLeaderLbCutFeasible N C S_in x := by
  have hex_b : ∀ e ∈ N.ccExternalSwitches C, Optimization.IsBinary (1 - x.zSw e) :=
    fun e he ↦ (hzSw e (N.ccExternalSwitches_subset_switches C he)).one_sub
  have hin_b : ∀ e ∈ S_in, Optimization.IsBinary (x.zSw e) := fun e he ↦ hzSw e (hSin he)
  have hbl_b : ∀ ℓ ∈ N.ccBlockSet C, Optimization.IsBinary (x.zBl ℓ) := fun ℓ _ ↦ hzBl ℓ
  rw [isLinearLeaderLbCutFeasible_iff, isNonlinearLeaderLbCutFeasible_iff, leaderPhi_apply]
  by_cases hall : (∀ e ∈ N.ccExternalSwitches C, 1 - x.zSw e = 1) ∧
      (∀ e ∈ S_in, x.zSw e = 1) ∧ (∀ ℓ ∈ N.ccBlockSet C, x.zBl ℓ = 1)
  · rcases hall with ⟨hex1, hin1, hbl1⟩
    have hs1 : ∑ e ∈ N.ccExternalSwitches C, (1 - x.zSw e) =
        ((N.ccExternalSwitches C).card : ℝ) := (Finset.sum_congr rfl hex1).trans (by simp)
    have hs2 : ∑ e ∈ S_in, x.zSw e = (S_in.card : ℝ) := (Finset.sum_congr rfl hin1).trans (by simp)
    have hs3 : ∑ ℓ ∈ N.ccBlockSet C, x.zBl ℓ = ((N.ccBlockSet C).card : ℝ) :=
      (Finset.sum_congr rfl hbl1).trans (by simp)
    rw [(prod_eq_one_iff_of_isBinary _ _ hex_b).mpr hex1,
      (prod_eq_one_iff_of_isBinary _ _ hin_b).mpr hin1,
      (prod_eq_one_iff_of_isBinary _ _ hbl_b).mpr hbl1, mul_one, mul_one, hs1, hs2, hs3]; ring_nf
  · have hsum_nonneg := sum_nonneg_of_isBinary _ (x.zLdr) fun g hg ↦
      hzLdr g (N.ccCandidateLeaders_subset_providers C hg)
    obtain ⟨hp0, hsum_le⟩ := three_prod_and_sum_of_not_all
      (N.ccExternalSwitches C) S_in (N.ccBlockSet C) _ _ _ hex_b hin_b hbl_b hall
    rw [hp0]; exact ⟨fun _ ↦ hsum_nonneg, fun _ ↦ by linarith⟩

/-- **Exact Linearization (Upper Bound)**: for `S_in ⊆ N.switches`, under
`N.kappa ≤ (N.ccCandidateLeaders C).card` and binary `x`,
`IsLinearLeaderUbCutFeasible N C S_in x ↔ IsNonlinearLeaderUbCutFeasible N C S_in x`. -/
theorem linear_ub_cut_iff_nonlinear (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (C : Finset V) {S_in : Finset (Sym2 V)} (hSin : S_in ⊆ N.switches)
    (hkap : (N.kappa : ℝ) ≤ (N.ccCandidateLeaders C).card)
    {x : GridDecision V B} (hzSw : ∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e))
    (hzBl : ∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ))
    (hzLdr : ∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) :
    IsLinearLeaderUbCutFeasible N C S_in x ↔ IsNonlinearLeaderUbCutFeasible N C S_in x := by
  have hex_b : ∀ e ∈ N.ccExternalSwitches C, Optimization.IsBinary (x.zSw e) :=
    fun e he ↦ hzSw e (N.ccExternalSwitches_subset_switches C he)
  have hin_b : ∀ e ∈ S_in, Optimization.IsBinary (x.zSw e) := fun e he ↦ hzSw e (hSin he)
  have hbl_b : ∀ ℓ ∈ N.ccBlockSet C, Optimization.IsBinary (x.zBl ℓ) := fun ℓ _ ↦ hzBl ℓ
  rw [isLinearLeaderUbCutFeasible_iff, isNonlinearLeaderUbCutFeasible_iff, leaderPhi_apply]
  by_cases hall : (∀ e ∈ N.ccExternalSwitches C, x.zSw e = 0) ∧
      (∀ e ∈ S_in, x.zSw e = 1) ∧ (∀ ℓ ∈ N.ccBlockSet C, x.zBl ℓ = 1)
  · rcases hall with ⟨hex0, hin1, hbl1⟩
    have hv1 : ∑ e ∈ N.ccExternalSwitches C, x.zSw e = 0 := Finset.sum_eq_zero hex0
    have hv2 : ∑ e ∈ S_in, (1 - x.zSw e) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by rw [hin1 e he, sub_self]
    have hv3 : ∑ ℓ ∈ N.ccBlockSet C, (1 - x.zBl ℓ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [hbl1 ℓ hℓ, sub_self]
    rw [(prod_eq_one_iff_of_isBinary _ _ fun e he ↦ (hex_b e he).one_sub).mpr
        (fun e he ↦ by rw [hex0 e he, sub_zero]),
      (prod_eq_one_iff_of_isBinary _ _ hin_b).mpr hin1,
      (prod_eq_one_iff_of_isBinary _ _ hbl_b).mpr hbl1,
      mul_one, mul_one, hv1, hv2, hv3, add_zero, add_zero, mul_one, mul_zero, add_zero,
      add_sub_cancel]
  · have hsum_le := sum_le_card_of_isBinary _ (x.zLdr) fun g hg ↦
      hzLdr g (N.ccCandidateLeaders_subset_providers C hg)
    have hnot1 : ¬ ((∀ e ∈ N.ccExternalSwitches C, 1 - x.zSw e = 1) ∧
        (∀ e ∈ S_in, x.zSw e = 1) ∧ (∀ ℓ ∈ N.ccBlockSet C, x.zBl ℓ = 1)) := by
      rintro ⟨h1, h2, h3⟩; exact hall ⟨fun e he ↦ by have := h1 e he; linarith, h2, h3⟩
    have hnot0 : ¬ ((∀ e ∈ N.ccExternalSwitches C, x.zSw e = 0) ∧
        (∀ e ∈ S_in, 1 - x.zSw e = 0) ∧ (∀ ℓ ∈ N.ccBlockSet C, 1 - x.zBl ℓ = 0)) := by
      rintro ⟨h1, h2, h3⟩; exact hall ⟨h1, fun e he ↦ by have := h2 e he; linarith,
        fun ℓ hℓ ↦ by have := h3 ℓ hℓ; linarith⟩
    rw [(three_prod_and_sum_of_not_all _ _ _ _ _ _ (fun e he ↦ (hex_b e he).one_sub)
      hin_b hbl_b hnot1).1, mul_zero, add_zero]
    have h1_le_V := one_le_three_sum_of_not_all (N.ccExternalSwitches C) S_in (N.ccBlockSet C)
      _ _ _ hex_b (fun e he ↦ (hin_b e he).one_sub) (fun ℓ hℓ ↦ (hbl_b ℓ hℓ).one_sub) hnot0
    have hdiff : 0 ≤ ((N.ccCandidateLeaders C).card : ℝ) - (N.kappa : ℝ) := sub_nonneg.mpr hkap
    exact ⟨fun _ ↦ hsum_le, fun _ ↦ hsum_le.trans (by nlinarith)⟩

/-- **Exactness of Linearization**: for `S_in ⊆ N.switches` with
`N.kappa ≤ (N.ccCandidateLeaders C).card` and binary `x`,
`IsLinearLeaderCutFeasible N C S_in x ↔ IsNonlinearLeaderCutFeasible N C S_in x`. -/
theorem exact_linearization (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
    (C : Finset V) {S_in : Finset (Sym2 V)} (hSin : S_in ⊆ N.switches)
    (hkap : (N.kappa : ℝ) ≤ (N.ccCandidateLeaders C).card)
    {x : GridDecision V B} (hzSw : ∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e))
    (hzBl : ∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ))
    (hzLdr : ∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) :
    IsLinearLeaderCutFeasible N C S_in x ↔ IsNonlinearLeaderCutFeasible N C S_in x := by
  rw [isLinearLeaderCutFeasible_iff, isNonlinearLeaderCutFeasible_iff]
  exact and_congr (linear_lb_cut_iff_nonlinear N C hSin hzSw hzBl hzLdr)
    (linear_ub_cut_iff_nonlinear N C hSin hkap hzSw hzBl hzLdr)

/-- When a binary incumbent `xCand` violates the upper leader bound on `C`,
`(N.kappa : ℝ) ≤ (N.ccCandidateLeaders C).card` holds automatically. -/
theorem exact_linearization_of_ub_violated (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (C : Finset V) {S_in : Finset (Sym2 V)} (hSin : S_in ⊆ N.switches)
    {xCand x : GridDecision V B}
    (hzLdrCand : ∀ g ∈ N.providers, Optimization.IsBinary (xCand.zLdr g))
    (hub_viol : (N.kappa : ℝ) < ∑ g ∈ N.ccCandidateLeaders C, xCand.zLdr g)
    (hzSw : ∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e))
    (hzBl : ∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ))
    (hzLdr : ∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) :
    IsLinearLeaderCutFeasible N C S_in x ↔ IsNonlinearLeaderCutFeasible N C S_in x :=
  exact_linearization N C hSin (le_of_lt (hub_viol.trans_le (sum_le_card_of_isBinary
    (N.ccCandidateLeaders C) xCand.zLdr fun g hg ↦
      hzLdrCand g (N.ccCandidateLeaders_subset_providers C hg)))) hzSw hzBl hzLdr

/-- Under `[IsSwitchNetwork N]`, `IsBinaryDecision`, `IsBlockConsistent`, and `IsBlockLeaderLimit`,
any inactive connected component (`ccActivation N x c = 0`) has zero active leaders. -/
theorem sum_ccProviders_eq_zero_of_ccActivation_eq_zero (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcons : IsBlockConsistent N x)
    (hbl : IsBlockLeaderLimit N x) (c : (N.activeGraph x.zSw).ConnectedComponent)
    (hact : ccActivation N x c = 0) : ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g = 0 := by
  classical rw [isBinaryDecision_iff] at hbin
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  obtain ⟨hprov, hsupp⟩ := (N.mem_ccProviders_iff).mp hg
  have hzBl0 : x.zBl (N.blockOf g) = 0 := by
    rw [← ccActivation_eq_zBl_of_mem_supp N hcons hsupp, hact]
  have hub := (hbl (N.blockOf g)).2; rw [hzBl0, mul_zero] at hub
  have hnn : ∀ g' ∈ N.blockProviders (N.blockOf g), 0 ≤ x.zLdr g' := fun g' hg' ↦
    (hbin.2.2.2.1 g' ((N.mem_providers_iff).mpr ((N.mem_blockProviders_iff).mp hg').2)).nonneg
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hub (Finset.sum_nonneg hnn)) g ((N.mem_blockProviders_iff).mpr ⟨rfl, hprov⟩)

/-- Any inactive connected component (`ccActivation N x c = 0`) satisfies the CC leader bounds. -/
theorem isCCLeaderBounded_on_cc_of_ccActivation_eq_zero (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcons : IsBlockConsistent N x)
    (hbl : IsBlockLeaderLimit N x) (c : (N.activeGraph x.zSw).ConnectedComponent)
    (hact : ccActivation N x c = 0) :
    ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ∧
      ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ≤ (N.kappa : ℝ) * ccActivation N x c := by
  rw [sum_ccProviders_eq_zero_of_ccActivation_eq_zero N hbin hcons hbl c hact, hact, mul_zero]
  exact ⟨le_rfl, le_rfl⟩

end LeaderCuts

/-! ### Sections 5.1 & 5.4: Algorithm 1, Cut-Set Preservation, and Finite Convergence -/

section CuttingPlaneAlgorithm

variable {V B : Type*}

/-- Finite collection of dynamically generated cycle-elimination and linearized leader cuts. -/
@[ext]
structure CutSet (V B : Type*) where
  /-- Cycle-elimination cuts `C ⊆ N.switches`. -/
  cycleCuts : Finset (Finset (Sym2 V))
  /-- Lower-bound leader allocation cuts `(C, S_in)`. -/
  leaderLbCuts : Finset (Finset V × Finset (Sym2 V))
  /-- Upper-bound leader allocation cuts `(C, S_in)`. -/
  leaderUbCuts : Finset (Finset V × Finset (Sym2 V))

section IterationPredicates

variable (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]

/-- Feasibility of `x` with respect to all cuts in `Λ : CutSet V B`. -/
noncomputable def IsCutSetFeasible (Λ : CutSet V B) (x : GridDecision V B) : Prop :=
  (∀ C ∈ Λ.cycleCuts, IsCycleCutFeasible C x.zSw) ∧
    (∀ p ∈ Λ.leaderLbCuts, IsLinearLeaderLbCutFeasible N p.1 p.2 x) ∧
    (∀ p ∈ Λ.leaderUbCuts, IsLinearLeaderUbCutFeasible N p.1 p.2 x)
/-- Definitional unfolding lemma for `IsCutSetFeasible`. -/
theorem isCutSetFeasible_def (Λ : CutSet V B) (x : GridDecision V B) : IsCutSetFeasible N Λ x =
    ((∀ C ∈ Λ.cycleCuts, IsCycleCutFeasible C x.zSw) ∧
      (∀ p ∈ Λ.leaderLbCuts, IsLinearLeaderLbCutFeasible N p.1 p.2 x) ∧
      (∀ p ∈ Λ.leaderUbCuts, IsLinearLeaderUbCutFeasible N p.1 p.2 x)) := rfl
/-- Characterization of `IsCutSetFeasible`. -/
@[simp, grind =] theorem isCutSetFeasible_iff (Λ : CutSet V B) (x : GridDecision V B) :
    IsCutSetFeasible N Λ x ↔ (∀ C ∈ Λ.cycleCuts, IsCycleCutFeasible C x.zSw) ∧
      (∀ p ∈ Λ.leaderLbCuts, IsLinearLeaderLbCutFeasible N p.1 p.2 x) ∧
      (∀ p ∈ Λ.leaderUbCuts, IsLinearLeaderUbCutFeasible N p.1 p.2 x) := Iff.rfl

variable [Fintype N.graph.edgeSet]

/-- Feasible region `Ω^(τ)` at a cutting-plane iteration: relaxed constraints plus `Λ`. -/
noncomputable def IsIterationFeasible (C4 : GridDecision V B → Prop) (Λ : CutSet V B)
    (x : GridDecision V B) : Prop := IsRelaxedFeasible N C4 x ∧ IsCutSetFeasible N Λ x
/-- Definitional unfolding lemma for `IsIterationFeasible`. -/
theorem isIterationFeasible_def (C4 : GridDecision V B → Prop) (Λ : CutSet V B)
    (x : GridDecision V B) : IsIterationFeasible N C4 Λ x =
    (IsRelaxedFeasible N C4 x ∧ IsCutSetFeasible N Λ x) := rfl
/-- Characterization of `IsIterationFeasible`. -/
@[simp, grind =] theorem isIterationFeasible_iff (C4 : GridDecision V B → Prop) (Λ : CutSet V B)
    (x : GridDecision V B) : IsIterationFeasible N C4 Λ x ↔
    IsRelaxedFeasible N C4 x ∧ IsCutSetFeasible N Λ x := Iff.rfl

/-- Validity invariant: every cut in `Λ` holds for all MCF-radial, leader-bounded binary `x`. -/
def IsPreservingCutSet (Λ : CutSet V B) : Prop := ∀ x : GridDecision V B,
  IsMcfRadial N x.zSw → IsCCLeaderBounded N x → IsBinaryDecision N x → IsCutSetFeasible N Λ x
/-- Definitional unfolding lemma for `IsPreservingCutSet`. -/
theorem isPreservingCutSet_def (Λ : CutSet V B) : IsPreservingCutSet N Λ =
    (∀ x : GridDecision V B, IsMcfRadial N x.zSw → IsCCLeaderBounded N x → IsBinaryDecision N x →
      IsCutSetFeasible N Λ x) := rfl
/-- Characterization of `IsPreservingCutSet`. -/
@[simp, grind =] theorem isPreservingCutSet_iff (Λ : CutSet V B) : IsPreservingCutSet N Λ ↔
    ∀ x : GridDecision V B, IsMcfRadial N x.zSw → IsCCLeaderBounded N x → IsBinaryDecision N x →
      IsCutSetFeasible N Λ x := Iff.rfl

/-- The empty cut set preserves all radial, leader-bounded binary configurations. -/
theorem isPreservingCutSet_empty : IsPreservingCutSet N (⟨∅, ∅, ∅⟩ : CutSet V B) :=
  fun _ _ _ _ ↦ by simp [isCutSetFeasible_iff]

end IterationPredicates

/-- Every monolithic-feasible decision belongs to `IsIterationFeasible N C4 Λ` whenever `Λ` is
preserving. -/
theorem IsPreservingCutSet.isIterationFeasible_of_isMonolithicFeasible (N : SwitchNetwork V B)
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} {Λ : CutSet V B} (hpres : IsPreservingCutSet N Λ)
    {x : GridDecision V B} (hx : IsMonolithicFeasible N C4 x) :
    IsIterationFeasible N C4 Λ x := by
  have hx' := hx; rw [isMonolithicFeasible_iff] at hx'
  have hrel := hx'.2.2; rw [isRelaxedFeasible_iff] at hrel
  exact ⟨hx'.2.2, hpres x hx'.1 hx'.2.1 hrel.2.2.2.2.2.2⟩

/-- Closedness of `{x | IsCutSetFeasible N Λ x}` in `GridDecision V B`. -/
theorem isClosed_setOf_isCutSetFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (Λ : CutSet V B) :
    IsClosed {x : GridDecision V B | IsCutSetFeasible N Λ x} := by
  have hSw : ∀ e, Continuous (fun x : GridDecision V B ↦ x.zSw e) := fun _ ↦ by fun_prop
  have hBl : ∀ ℓ, Continuous (fun x : GridDecision V B ↦ x.zBl ℓ) := fun _ ↦ by fun_prop
  have hLdr : ∀ g, Continuous (fun x : GridDecision V B ↦ x.zLdr g) := fun _ ↦ by fun_prop
  simp only [isCutSetFeasible_iff]; refine IsClosed.and ?_ (IsClosed.and ?_ ?_) <;>
    simp only [Set.ofPred_forall]
  · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_finset_sum_real _ _ fun e _ ↦ hSw e) continuous_const
  · refine isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    simp only [isLinearLeaderLbCutFeasible_iff]
    exact isClosed_le (((((continuous_finset_sum_real _ _ fun e _ ↦ continuous_const.sub (hSw e))
      |>.add (continuous_finset_sum_real _ _ fun e _ ↦ hSw e)).add
      (continuous_finset_sum_real _ _ fun ℓ _ ↦ hBl ℓ)).sub continuous_const).sub
      continuous_const |>.sub continuous_const |>.add continuous_const)
      (continuous_finset_sum_real _ _ fun g _ ↦ hLdr g)
  · refine isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    simp only [isLinearLeaderUbCutFeasible_iff]
    exact isClosed_le (continuous_finset_sum_real _ _ fun g _ ↦ hLdr g)
      (continuous_const.add (continuous_const.mul
        (((continuous_finset_sum_real _ _ fun e _ ↦ hSw e).add
          (continuous_finset_sum_real _ _ fun e _ ↦ continuous_const.sub (hSw e))).add
          (continuous_finset_sum_real _ _ fun ℓ _ ↦ continuous_const.sub (hBl ℓ)))))

/-- Closedness of `{x | IsIterationFeasible N C4 Λ x}` in `GridDecision V B`. -/
theorem isClosed_setOf_isIterationFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] {C4 : GridDecision V B → Prop}
    (hC4 : IsClosed {x : GridDecision V B | C4 x}) (Λ : CutSet V B) :
    IsClosed {x : GridDecision V B | IsIterationFeasible N C4 Λ x} := by
  have heq : {x : GridDecision V B | IsIterationFeasible N C4 Λ x} =
      {x : GridDecision V B | IsRelaxedFeasible N C4 x} ∩
        {x : GridDecision V B | IsCutSetFeasible N Λ x} := by ext x; simp
  rw [heq]; exact (isCompact_setOf_isRelaxedFeasible N hC4).isClosed.inter
    (isClosed_setOf_isCutSetFeasible N Λ)

/-- Any nonempty iteration feasible set with preserving `Λ` and closed `C4` attains a minimum of
any continuous objective `obj`. -/
theorem exists_isMinOn_iterationFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] {C4 : GridDecision V B → Prop}
    (hC4 : IsClosed {x : GridDecision V B | C4 x}) (Λ : CutSet V B)
    (hpres : IsPreservingCutSet N Λ) (hmono : ∃ x : GridDecision V B, IsMonolithicFeasible N C4 x)
    {obj : GridDecision V B → ℝ} (hobj : Continuous obj) :
    ∃ x : GridDecision V B, IsIterationFeasible N C4 Λ x ∧
      IsMinOn obj {y : GridDecision V B | IsIterationFeasible N C4 Λ y} x := by
  obtain ⟨x₀, hx₀⟩ := hmono
  exact exists_isMinOn_of_subset_relaxedFeasible N (isClosed_setOf_isIterationFeasible N hC4 Λ)
    (fun _ hy ↦ hy.1) ⟨x₀, hpres.isIterationFeasible_of_isMonolithicFeasible N hx₀⟩ hobj

/-- Cut-set update rule for the cutting-plane iteration: insert a cycle cut or a violated active
connected-component leader cut. -/
noncomputable def nextCutSet (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (st : CutSet V B × GridDecision V B) : CutSet V B := by
  classical exact if _hrel : IsRelaxedFeasible N C4 st.2 then
    if hcyc : ∃ (v : V) (w : (N.activeGraph st.2.zSw).Walk v v), w.IsCycle then
      ⟨insert (N.cycleSwitchSet hcyc.choose_spec.choose) st.1.cycleCuts, st.1.leaderLbCuts,
        st.1.leaderUbCuts⟩
    else if hcc : ∃ c : (N.activeGraph st.2.zSw).ConnectedComponent, ccActivation N st.2 c = 1 ∧
        (∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g < 1 ∨
          (N.kappa : ℝ) < ∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g) then
      if ∑ g ∈ N.ccProviders st.2.zSw hcc.choose, st.2.zLdr g < 1 then
        ⟨st.1.cycleCuts, insert (hcc.choose.supp.toFinset, N.ccActiveInternalSwitches st.2.zSw
          hcc.choose.supp.toFinset) st.1.leaderLbCuts, st.1.leaderUbCuts⟩
      else ⟨st.1.cycleCuts, st.1.leaderLbCuts, insert (hcc.choose.supp.toFinset,
        N.ccActiveInternalSwitches st.2.zSw hcc.choose.supp.toFinset) st.1.leaderUbCuts⟩
    else st.1 else st.1

/-- Definitional unfolding lemma for `nextCutSet`. -/
theorem nextCutSet_def (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (st : CutSet V B × GridDecision V B) :
    nextCutSet N C4 st = by
      classical exact if _hrel : IsRelaxedFeasible N C4 st.2 then
        if hcyc : ∃ (v : V) (w : (N.activeGraph st.2.zSw).Walk v v), w.IsCycle then
          ⟨insert (N.cycleSwitchSet hcyc.choose_spec.choose) st.1.cycleCuts, st.1.leaderLbCuts,
            st.1.leaderUbCuts⟩
        else if hcc : ∃ c : (N.activeGraph st.2.zSw).ConnectedComponent,
            ccActivation N st.2 c = 1 ∧ (∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g < 1 ∨
              (N.kappa : ℝ) < ∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g) then
          if ∑ g ∈ N.ccProviders st.2.zSw hcc.choose, st.2.zLdr g < 1 then
            ⟨st.1.cycleCuts, insert (hcc.choose.supp.toFinset, N.ccActiveInternalSwitches st.2.zSw
              hcc.choose.supp.toFinset) st.1.leaderLbCuts, st.1.leaderUbCuts⟩
          else ⟨st.1.cycleCuts, st.1.leaderLbCuts, insert (hcc.choose.supp.toFinset,
            N.ccActiveInternalSwitches st.2.zSw hcc.choose.supp.toFinset) st.1.leaderUbCuts⟩
        else st.1 else st.1 := rfl

/-- One iteration of the cutting-plane loop: update `Λ` via `nextCutSet` and re-solve `Ω^(τ+1)`. -/
noncomputable def cuttingPlaneStep (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ)
    (st : CutSet V B × GridDecision V B) : CutSet V B × GridDecision V B := by
  classical exact if _heq : nextCutSet N C4 st = st.1 then st
    else if hmin : ∃ x : GridDecision V B, IsIterationFeasible N C4 (nextCutSet N C4 st) x ∧
        IsMinOn obj {y : GridDecision V B | IsIterationFeasible N C4 (nextCutSet N C4 st) y} x then
      (nextCutSet N C4 st, hmin.choose) else (nextCutSet N C4 st, st.2)

/-- Definitional unfolding lemma for `cuttingPlaneStep`. -/
theorem cuttingPlaneStep_def (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ)
    (st : CutSet V B × GridDecision V B) : cuttingPlaneStep N C4 obj st = by
      classical exact if _heq : nextCutSet N C4 st = st.1 then st
        else if hmin : ∃ x : GridDecision V B, IsIterationFeasible N C4 (nextCutSet N C4 st) x ∧
            IsMinOn obj {y : GridDecision V B | IsIterationFeasible N C4 (nextCutSet N C4 st) y} x
          then (nextCutSet N C4 st, hmin.choose) else (nextCutSet N C4 st, st.2) := rfl

/-- Sequence of `(Λ^(τ), θ^(τ))` pairs generated by the iterative cutting-plane method starting
from `Λ^(0) = ∅`. -/
noncomputable def cuttingPlaneSeq (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ) :
    ℕ → CutSet V B × GridDecision V B
  | 0 => by
    classical
    exact if hmin : ∃ x : GridDecision V B, IsIterationFeasible N C4 ⟨∅, ∅, ∅⟩ x ∧
        IsMinOn obj {y : GridDecision V B | IsIterationFeasible N C4 ⟨∅, ∅, ∅⟩ y} x then
      (⟨∅, ∅, ∅⟩, hmin.choose)
    else (⟨∅, ∅, ∅⟩, ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩)
  | τ + 1 => cuttingPlaneStep N C4 obj (cuttingPlaneSeq N C4 obj τ)

/-- Zero-step unfolding for `cuttingPlaneSeq`. -/
@[simp, grind =] theorem cuttingPlaneSeq_zero (N : SwitchNetwork V B)
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ) :
    cuttingPlaneSeq N C4 obj 0 = by
      classical
      exact if hmin : ∃ x : GridDecision V B, IsIterationFeasible N C4 ⟨∅, ∅, ∅⟩ x ∧
          IsMinOn obj {y : GridDecision V B | IsIterationFeasible N C4 ⟨∅, ∅, ∅⟩ y} x then
        (⟨∅, ∅, ∅⟩, hmin.choose)
      else (⟨∅, ∅, ∅⟩, ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩) := rfl

/-- Successor-step unfolding for `cuttingPlaneSeq`. -/
@[simp, grind =] theorem cuttingPlaneSeq_succ (N : SwitchNetwork V B)
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ) (τ : ℕ) :
    cuttingPlaneSeq N C4 obj (τ + 1) =
      cuttingPlaneStep N C4 obj (cuttingPlaneSeq N C4 obj τ) := rfl

/-- Definitional unfolding lemma for `cuttingPlaneSeq`. -/
theorem cuttingPlaneSeq_def (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ) (τ : ℕ) :
    cuttingPlaneSeq N C4 obj τ =
      Nat.rec (cuttingPlaneSeq N C4 obj 0) (fun _ acc ↦ cuttingPlaneStep N C4 obj acc) τ := by
  induction τ with | zero => rfl | succ _ ih => rw [cuttingPlaneSeq_succ, ih]

private lemma exists_violated_cc_of_not_isCCLeaderBounded (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcons : IsBlockConsistent N x)
    (hbl : IsBlockLeaderLimit N x) (hncc : ¬ IsCCLeaderBounded N x) :
    ∃ c : (N.activeGraph x.zSw).ConnectedComponent, ccActivation N x c = 1 ∧
      (∑ g ∈ N.ccProviders x.zSw c, x.zLdr g < 1 ∨
        (N.kappa : ℝ) < ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g) := by
  rw [isCCLeaderBounded_iff] at hncc; push Not at hncc; obtain ⟨c, hviol⟩ := hncc
  have hact_bin : Optimization.IsBinary (ccActivation N x c) := by
    rw [ccActivation_def]; have hbin' := hbin; rw [isBinaryDecision_iff] at hbin'
    exact hbin'.2.2.1 _
  have hact1 : ccActivation N x c = 1 := by
    rcases hact_bin with h0 | h1
    · have hok := isCCLeaderBounded_on_cc_of_ccActivation_eq_zero N hbin hcons hbl c h0
      exact absurd hok.2 (not_le.mpr (hviol hok.1))
    · exact h1
  refine ⟨c, hact1, ?_⟩
  by_cases hlt : ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g < 1
  · exact Or.inl hlt
  · push Not at hlt; have hgt := hviol (by rw [hact1]; exact hlt); rw [hact1, mul_one] at hgt
    exact Or.inr hgt

private lemma nextCutSet_of_isMonolithicFeasible (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} {st : CutSet V B × GridDecision V B}
    (hmono : IsMonolithicFeasible N C4 st.2) : nextCutSet N C4 st = st.1 := by
  classical
  have hm := hmono; rw [isMonolithicFeasible_iff] at hm
  have hnocyc : ¬ ∃ (v : V) (w : (N.activeGraph st.2.zSw).Walk v v), w.IsCycle := by
    rw [← SimpleGraph.not_isAcyclic_iff_exists_isCycle, not_not]
    exact (isMcfRadial_iff_isAcyclic N st.2.zSw).mp hm.1
  have hnocc : ¬ ∃ c : (N.activeGraph st.2.zSw).ConnectedComponent, ccActivation N st.2 c = 1 ∧
      (∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g < 1 ∨
        (N.kappa : ℝ) < ∑ g ∈ N.ccProviders st.2.zSw c, st.2.zLdr g) := by
    rintro ⟨c, hact1, hviol⟩; have hbd := hm.2.1 c; rw [hact1, mul_one] at hbd
    rcases hviol with hlt | hgt <;> linarith
  rw [nextCutSet_def]; split_ifs <;> rfl

/-- Fixed-point property: when `st.2` is monolithic-feasible, `cuttingPlaneStep` leaves `st`
unchanged. -/
theorem cuttingPlaneStep_of_isMonolithicFeasible (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} (obj : GridDecision V B → ℝ)
    {st : CutSet V B × GridDecision V B} (hmono : IsMonolithicFeasible N C4 st.2) :
    cuttingPlaneStep N C4 obj st = st := by
  classical
  have heq := nextCutSet_of_isMonolithicFeasible N hmono
  rw [cuttingPlaneStep_def, dite_eq_left_of_eq_true (eq_true heq)]

private lemma cuttingPlaneStep_fst_eq (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ)
    (st : CutSet V B × GridDecision V B) :
    (cuttingPlaneStep N C4 obj st).1 = nextCutSet N C4 st := by
  classical
  rw [cuttingPlaneStep_def]; split_ifs with heq <;> [exact heq.symm; rfl; rfl]

private lemma nextCutSet_subset (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (st : CutSet V B × GridDecision V B) :
    st.1.cycleCuts ⊆ (nextCutSet N C4 st).cycleCuts ∧
      st.1.leaderLbCuts ⊆ (nextCutSet N C4 st).leaderLbCuts ∧
      st.1.leaderUbCuts ⊆ (nextCutSet N C4 st).leaderUbCuts := by
  classical
  rw [nextCutSet_def]; split_ifs <;> simp

private lemma isCutSetFeasible_mono_cutSet {N : SwitchNetwork V B} [Fintype V] [DecidableEq V]
    [DecidableEq B] {Λ₁ Λ₂ : CutSet V B}
    (h1 : Λ₁.cycleCuts ⊆ Λ₂.cycleCuts) (h2 : Λ₁.leaderLbCuts ⊆ Λ₂.leaderLbCuts)
    (h3 : Λ₁.leaderUbCuts ⊆ Λ₂.leaderUbCuts) {x : GridDecision V B}
    (hx : IsCutSetFeasible N Λ₂ x) : IsCutSetFeasible N Λ₁ x := by
  rw [isCutSetFeasible_iff] at hx ⊢
  exact ⟨fun C hC ↦ hx.1 C (h1 hC), fun p hp ↦ hx.2.1 p (h2 hp), fun p hp ↦ hx.2.2 p (h3 hp)⟩

private lemma nextCutSet_preserves_and_eliminates (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} {st : CutSet V B × GridDecision V B}
    (hpres : IsPreservingCutSet N st.1) :
    IsPreservingCutSet N (nextCutSet N C4 st) ∧
      ((IsRelaxedFeasible N C4 st.2 ∧ ¬ IsMonolithicFeasible N C4 st.2) →
        ¬ IsCutSetFeasible N (nextCutSet N C4 st) st.2) := by
  classical
  rw [nextCutSet_def]; split_ifs with hrel hcyc hcc hlb
  · refine ⟨fun x hMcf hcc_x hbin ↦ ?_, fun _ hsat ↦ not_isCycleCutFeasible_cycleSwitchSet N
      hcyc.choose_spec.choose
      ((isCutSetFeasible_iff N _ _).mp hsat |>.1 _ (Finset.mem_insert_self _ _))⟩
    have hx_old := hpres x hMcf hcc_x hbin; rw [isCutSetFeasible_iff] at hx_old ⊢
    refine ⟨fun C hC ↦ (Finset.mem_insert.mp hC).elim (fun h ↦ h ▸ ?_) (hx_old.1 C),
      hx_old.2.1, hx_old.2.2⟩
    have hbin' := hbin; rw [isBinaryDecision_iff] at hbin'
    exact isCycleCutFeasible_cycleSwitchSet_of_isMcfRadial N
      hcyc.choose_spec.choose_spec hbin'.1 hMcf
  · have hrel' := hrel; rw [isRelaxedFeasible_iff] at hrel'
    have hbin_cand := hrel'.2.2.2.2.2.2; have hcons_cand := hrel'.2.2.2.1
    let c := hcc.choose; let C := c.supp.toFinset; let S_in := N.ccActiveInternalSwitches st.2.zSw C
    have hSin_sub := N.ccActiveInternalSwitches_subset_switches st.2.zSw C
    refine ⟨fun x hMcf hx_cc hx_bin ↦ ?_, fun _ hsat ↦ ?_⟩
    · have hx_old := hpres x hMcf hx_cc hx_bin; rw [isCutSetFeasible_iff] at hx_old ⊢
      refine ⟨hx_old.1, fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ ?_) (hx_old.2.1 p),
        hx_old.2.2⟩
      have hx_bin' := hx_bin; rw [isBinaryDecision_iff] at hx_bin'
      exact (linear_lb_cut_iff_nonlinear N C hSin_sub hx_bin'.1 hx_bin'.2.2.1
        hx_bin'.2.2.2.1).mpr (isNonlinearLeaderCutFeasible_of_cc N c hx_bin hx_cc).1
    · rw [isCutSetFeasible_iff] at hsat; have hbin_cand' := hbin_cand
      rw [isBinaryDecision_iff] at hbin_cand'
      exact not_isNonlinearLeaderLbCutFeasible_of_cc N hbin_cand hcons_cand c hcc.choose_spec.1 hlb
        ((linear_lb_cut_iff_nonlinear N C hSin_sub hbin_cand'.1 hbin_cand'.2.2.1
          hbin_cand'.2.2.2.1).mp (hsat.2.1 (C, S_in) (Finset.mem_insert_self _ _)))
  · have hrel' := hrel; rw [isRelaxedFeasible_iff] at hrel'
    have hbin_cand := hrel'.2.2.2.2.2.2; have hbin_cand' := hbin_cand
    rw [isBinaryDecision_iff] at hbin_cand'; have hcons_cand := hrel'.2.2.2.1
    let c := hcc.choose; let C := c.supp.toFinset; let S_in := N.ccActiveInternalSwitches st.2.zSw C
    have hSin_sub := N.ccActiveInternalSwitches_subset_switches st.2.zSw C
    have hub_viol := hcc.choose_spec.2.resolve_left hlb
    have hkap : (N.kappa : ℝ) ≤ (N.ccCandidateLeaders C).card := by
      have hle := sum_le_card_of_isBinary (N.ccCandidateLeaders C) st.2.zLdr
        fun g hg ↦ hbin_cand'.2.2.2.1 g (N.ccCandidateLeaders_subset_providers C hg)
      have hub_c : (N.kappa : ℝ) < ∑ g ∈ N.ccCandidateLeaders C, st.2.zLdr g := by
        rw [N.ccCandidateLeaders_supp_eq_ccProviders st.2.zSw c]; exact hub_viol
      exact le_of_lt (hub_c.trans_le hle)
    refine ⟨fun x hMcf hx_cc hx_bin ↦ ?_, fun _ hsat ↦ ?_⟩
    · have hx_old := hpres x hMcf hx_cc hx_bin; rw [isCutSetFeasible_iff] at hx_old ⊢
      refine ⟨hx_old.1, hx_old.2.1, fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ ?_)
        (hx_old.2.2 p)⟩
      have hx_bin' := hx_bin; rw [isBinaryDecision_iff] at hx_bin'
      exact (linear_ub_cut_iff_nonlinear N C hSin_sub hkap hx_bin'.1 hx_bin'.2.2.1
        hx_bin'.2.2.2.1).mpr (isNonlinearLeaderCutFeasible_of_cc N c hx_bin hx_cc).2
    · rw [isCutSetFeasible_iff] at hsat
      exact not_isNonlinearLeaderUbCutFeasible_of_cc N hbin_cand hcons_cand c hcc.choose_spec.1
        hub_viol ((linear_ub_cut_iff_nonlinear N C hSin_sub hkap hbin_cand'.1 hbin_cand'.2.2.1
          hbin_cand'.2.2.2.1).mp (hsat.2.2 (C, S_in) (Finset.mem_insert_self _ _)))
  · refine ⟨hpres, fun ⟨hrel_ok, hnmono⟩ _ ↦ ?_⟩
    have hrel' := hrel_ok; rw [isRelaxedFeasible_iff] at hrel'
    have hmcf : IsMcfRadial N st.2.zSw := by
      rw [isMcfRadial_iff_isAcyclic, SimpleGraph.isAcyclic_iff_forall_not_isCycle]
      exact fun _ w hw ↦ hcyc ⟨_, w, hw⟩
    have hcc_ok : IsCCLeaderBounded N st.2 := by
      by_contra hncc; exact hcc (exists_violated_cc_of_not_isCCLeaderBounded N
        hrel'.2.2.2.2.2.2 hrel'.2.2.2.1 hrel'.2.2.2.2.1 hncc)
    exact hnmono ⟨hmcf, hcc_ok, hrel_ok⟩
  · exact ⟨hpres, fun h ↦ absurd h.1 hrel⟩

private lemma cuttingPlaneSeq_invariant (N : SwitchNetwork V B) [IsSwitchNetwork N] [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} (hC4 : IsClosed {x : GridDecision V B | C4 x})
    {obj : GridDecision V B → ℝ} (hobj : Continuous obj)
    (hmono : ∃ x : GridDecision V B, IsMonolithicFeasible N C4 x) (τ : ℕ) :
    IsPreservingCutSet N (cuttingPlaneSeq N C4 obj τ).1 ∧
      IsIterationFeasible N C4 (cuttingPlaneSeq N C4 obj τ).1 (cuttingPlaneSeq N C4 obj τ).2 ∧
      IsMinOn obj {y : GridDecision V B |
        IsIterationFeasible N C4 (cuttingPlaneSeq N C4 obj τ).1 y}
        (cuttingPlaneSeq N C4 obj τ).2 := by
  classical induction τ with
  | zero =>
    have hpres0 := isPreservingCutSet_empty N
    have hex0 := exists_isMinOn_iterationFeasible N hC4 ⟨∅, ∅, ∅⟩ hpres0 hmono hobj
    rw [cuttingPlaneSeq_zero, dite_eq_left_of_eq_true (eq_true hex0)]
    exact ⟨hpres0, hex0.choose_spec⟩
  | succ τ ih =>
    rcases ih with ⟨hpres_τ, hiter_τ, hmin_τ⟩; rw [cuttingPlaneSeq_succ]
    have hstep := nextCutSet_preserves_and_eliminates (C4 := C4) N hpres_τ
    rw [← cuttingPlaneStep_fst_eq N C4 obj] at hstep; refine ⟨hstep.1, ?_⟩
    by_cases hmono_τ : IsMonolithicFeasible N C4 (cuttingPlaneSeq N C4 obj τ).2
    · rw [cuttingPlaneStep_of_isMonolithicFeasible N obj hmono_τ]; exact ⟨hiter_τ, hmin_τ⟩
    · have hne_cut : nextCutSet N C4 (cuttingPlaneSeq N C4 obj τ) ≠
          (cuttingPlaneSeq N C4 obj τ).1 := fun heq ↦ by
        have hnot := hstep.2 ⟨hiter_τ.1, hmono_τ⟩
        rw [cuttingPlaneStep_fst_eq, heq] at hnot; exact hnot hiter_τ.2
      have hpres_next : IsPreservingCutSet N (nextCutSet N C4 (cuttingPlaneSeq N C4 obj τ)) := by
        rw [← cuttingPlaneStep_fst_eq N C4 obj]; exact hstep.1
      have hex_next := exists_isMinOn_iterationFeasible N hC4
        (nextCutSet N C4 (cuttingPlaneSeq N C4 obj τ)) hpres_next hmono hobj
      rw [cuttingPlaneStep_def, dite_eq_right_of_eq_false (eq_false hne_cut),
        dite_eq_left_of_eq_true (eq_true hex_next)]
      exact hex_next.choose_spec

private lemma cuttingPlaneSeq_cutSet_mono (N : SwitchNetwork V B) [Fintype V]
    [DecidableEq V] [DecidableEq B] [Fintype N.graph.edgeSet]
    (C4 : GridDecision V B → Prop) (obj : GridDecision V B → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (cuttingPlaneSeq N C4 obj i).1.cycleCuts ⊆ (cuttingPlaneSeq N C4 obj j).1.cycleCuts ∧
      (cuttingPlaneSeq N C4 obj i).1.leaderLbCuts ⊆
        (cuttingPlaneSeq N C4 obj j).1.leaderLbCuts ∧
      (cuttingPlaneSeq N C4 obj i).1.leaderUbCuts ⊆
        (cuttingPlaneSeq N C4 obj j).1.leaderUbCuts := by
  induction hij with
  | refl => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩
  | @step k _ ih =>
    have hstep := nextCutSet_subset N C4 (cuttingPlaneSeq N C4 obj k)
    rw [cuttingPlaneSeq_succ, cuttingPlaneStep_fst_eq]
    exact ⟨ih.1.trans hstep.1, ih.2.1.trans hstep.2.1, ih.2.2.trans hstep.2.2⟩

private lemma isCutSetFeasible_congr_discrete (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (Λ : CutSet V B) {x₁ x₂ : GridDecision V B}
    (hSw : x₁.zSw = x₂.zSw) (hBl : x₁.zBl = x₂.zBl) (hLdr : x₁.zLdr = x₂.zLdr) :
    IsCutSetFeasible N Λ x₁ ↔ IsCutSetFeasible N Λ x₂ := by
  simp only [isCutSetFeasible_iff, isCycleCutFeasible_iff, isLinearLeaderLbCutFeasible_iff,
    isLinearLeaderUbCutFeasible_iff, hSw, hBl, hLdr]

private lemma binary_fun_eq_of_decide_eq {α : Type*} {f₁ f₂ : α → ℝ} {s : Finset α}
    (hbin₁ : ∀ a ∈ s, Optimization.IsBinary (f₁ a))
    (hbin₂ : ∀ a ∈ s, Optimization.IsBinary (f₂ a))
    (hzero₁ : ∀ a ∉ s, f₁ a = 0) (hzero₂ : ∀ a ∉ s, f₂ a = 0)
    (hdec : ∀ a : s, decide (f₁ a.1 = 1) = decide (f₂ a.1 = 1)) : f₁ = f₂ := by
  ext a; by_cases ha : a ∈ s
  · have hiff : f₁ a = 1 ↔ f₂ a = 1 := by
      have := congrArg (· = true) (hdec ⟨a, ha⟩); simpa using this
    rcases hbin₁ a ha with h0 | h1 <;> rcases hbin₂ a ha with h0' | h1'
    · rw [h0, h0']
    · exact absurd hiff (by simp [h0, h1'])
    · exact absurd hiff (by simp [h1, h0'])
    · rw [h1, h1']
  · rw [hzero₁ a ha, hzero₂ a ha]

/-- **Finite Convergence and Global Optimality**: under `[IsSwitchNetwork N]`, closed domain
constraint `C4`, continuous objective `obj`, and existence of at least one monolithic-feasible
solution, `cuttingPlaneSeq` terminates in at most
`2 ^ (N.switches.card + Fintype.card B + N.providers.card)` iterations at a monolithic-feasible
global minimizer of `obj`, and remains constant at that solution for all subsequent iterations. -/
theorem finite_convergence_and_global_optimality (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype N.graph.edgeSet]
    {C4 : GridDecision V B → Prop} (hC4 : IsClosed {x : GridDecision V B | C4 x})
    {obj : GridDecision V B → ℝ} (hobj : Continuous obj)
    (hmono : ∃ x : GridDecision V B, IsMonolithicFeasible N C4 x) :
    ∃ τ ≤ 2 ^ (N.switches.card + Fintype.card B + N.providers.card),
      IsMonolithicFeasible N C4 (cuttingPlaneSeq N C4 obj τ).2 ∧
        IsMinOn obj {x : GridDecision V B | IsMonolithicFeasible N C4 x}
          (cuttingPlaneSeq N C4 obj τ).2 ∧
        ∀ k ≥ τ, cuttingPlaneSeq N C4 obj k = cuttingPlaneSeq N C4 obj τ := by
  classical
  let seq := cuttingPlaneSeq N C4 obj
  let M : ℕ := 2 ^ (N.switches.card + Fintype.card B + N.providers.card)
  let Key := (N.switches → Bool) × (B → Bool) × (N.providers → Bool)
  let keyOf : GridDecision V B → Key := fun x ↦ (fun e ↦ decide (x.zSw e.1 = 1),
    fun ℓ ↦ decide (x.zBl ℓ = 1), fun g ↦ decide (x.zLdr g.1 = 1))
  have hkey_eq : ∀ {x₁ x₂ : GridDecision V B}, IsBinaryDecision N x₁ → IsBinaryDecision N x₂ →
      keyOf x₁ = keyOf x₂ → x₁.zSw = x₂.zSw ∧ x₁.zBl = x₂.zBl ∧ x₁.zLdr = x₂.zLdr := by
    intro x₁ x₂ hbin₁ hbin₂ hkeq; rw [isBinaryDecision_iff] at hbin₁ hbin₂
    exact ⟨binary_fun_eq_of_decide_eq hbin₁.1 hbin₂.1 hbin₁.2.1 hbin₂.2.1
      (congrFun (congrArg Prod.fst hkeq)),
      binary_fun_eq_of_decide_eq (fun _ _ ↦ hbin₁.2.2.1 _) (fun _ _ ↦ hbin₂.2.2.1 _)
        (fun _ h ↦ (h (Finset.mem_univ _)).elim) (fun _ h ↦ (h (Finset.mem_univ _)).elim)
        (fun ℓ ↦ congrFun (congrArg (Prod.fst ∘ Prod.snd) hkeq) ℓ.1),
      binary_fun_eq_of_decide_eq hbin₁.2.2.2.1 hbin₂.2.2.2.1 hbin₁.2.2.2.2.1 hbin₂.2.2.2.2.1
        (congrFun (congrArg (Prod.snd ∘ Prod.snd) hkeq))⟩
  have hne_of_lt : ∀ {i j : ℕ}, j ≤ M → i < j →
      (∀ τ ≤ M, ¬ IsMonolithicFeasible N C4 (seq τ).2) → keyOf (seq i).2 ≠ keyOf (seq j).2 := by
    intro i j hj hlt hall hij
    obtain ⟨hpres_i, hiter_i, -⟩ := cuttingPlaneSeq_invariant N hC4 hobj hmono i
    obtain ⟨-, hiter_j, -⟩ := cuttingPlaneSeq_invariant N hC4 hobj hmono j
    have hstep := (nextCutSet_preserves_and_eliminates (C4 := C4) N hpres_i).2
      ⟨hiter_i.1, hall i (hlt.le.trans hj)⟩
    rw [← cuttingPlaneStep_fst_eq N C4 obj, ← cuttingPlaneSeq_succ] at hstep
    have hmc := cuttingPlaneSeq_cutSet_mono N C4 obj hlt
    have hsat := isCutSetFeasible_mono_cutSet hmc.1 hmc.2.1 hmc.2.2 hiter_j.2
    have hrel_i := hiter_i.1; have hrel_j := hiter_j.1; rw [isRelaxedFeasible_iff] at hrel_i hrel_j
    obtain ⟨hSw, hBl, hLdr⟩ := hkey_eq hrel_i.2.2.2.2.2.2 hrel_j.2.2.2.2.2.2 hij
    rw [← isCutSetFeasible_congr_discrete N (seq (i + 1)).1 hSw hBl hLdr] at hsat; exact hstep hsat
  have hτ : ∃ τ ≤ M, IsMonolithicFeasible N C4 (seq τ).2 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun i : Fin (M + 1) ↦ keyOf (seq i.1).2) := fun i j hij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact absurd hij (hne_of_lt (Nat.le_of_lt_succ j.2) hlt hall)
      · exact Fin.ext heq
      · exact absurd hij.symm (hne_of_lt (Nat.le_of_lt_succ i.2) hgt hall)
    have hcard_le := Fintype.card_le_of_injective _ hinj
    have hcard_key : Fintype.card Key = M := by
      dsimp only [Key, M]; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
        ← pow_add, ← pow_add, add_assoc]
    rw [Fintype.card_fin, hcard_key] at hcard_le; omega
  obtain ⟨τ, hτ_le, hτ_mono⟩ := hτ
  obtain ⟨hpres_τ, -, hmin_τ⟩ := cuttingPlaneSeq_invariant N hC4 hobj hmono τ
  refine ⟨τ, hτ_le, hτ_mono, hmin_τ.of_subset fun _ hx ↦
    hpres_τ.isIterationFeasible_of_isMonolithicFeasible N hx, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    change cuttingPlaneStep N C4 obj (cuttingPlaneSeq N C4 obj k) = cuttingPlaneSeq N C4 obj τ
    rw [ih, cuttingPlaneStep_of_isMonolithicFeasible N obj hτ_mono]

end CuttingPlaneAlgorithm

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def twoSwitchLineNetwork : SwitchNetwork (Fin 3) (Fin 3) where
  graph := ⊤; switches := {s(0, 1), s(0, 2)}; blockOf u := u
  edgeDir e := if e = s(0, 1) then (0, 1) else if e = s(0, 2) then (0, 2) else (1, 2)
  role _ := .intermediary; demand _ := 0; genMin _ := 0; genMax _ := 0; flowMax _ := 0; kappa := 1

private def sharpUbDecision : GridDecision (Fin 3) (Fin 3) where
  zSw e := if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) then 1 else 0
  zBl _ := 1; zLdr _ := 0; rGen _ := 0; rFlow _ := 0

/-- **Sharpness Witness for `linear_ub_cut_iff_nonlinear`**: when a component `C = {0}` has
fewer candidate leaders than `kappa` and two external switches are closed, the nonlinear upper
leader cut holds while the linearized upper leader cut fails (`0 ≤ 1 + (0 - 1) * 2 = -1`). -/
theorem exists_linear_ub_cut_gap_of_card_lt_kappa :
    ∃ (N : SwitchNetwork (Fin 3) (Fin 3)) (C : Finset (Fin 3)) (x : GridDecision (Fin 3) (Fin 3)),
      (∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e)) ∧
      (∀ ℓ : Fin 3, Optimization.IsBinary (x.zBl ℓ)) ∧
      (∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) ∧
      ((N.ccCandidateLeaders C).card : ℝ) < N.kappa ∧
      IsNonlinearLeaderUbCutFeasible N C ∅ x ∧ ¬ IsLinearLeaderUbCutFeasible N C ∅ x := by
  classical
  have hc : twoSwitchLineNetwork.ccCandidateLeaders {0} = ∅ := by
    ext g; rw [twoSwitchLineNetwork.mem_ccCandidateLeaders_iff]; simp [twoSwitchLineNetwork]
  have hex_eq : twoSwitchLineNetwork.ccExternalSwitches {0} = {s(0, 1), s(0, 2)} := by
    ext e; rw [twoSwitchLineNetwork.mem_ccExternalSwitches_iff]
    simp only [twoSwitchLineNetwork, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨he, _⟩ ↦ he, fun h ↦ h.elim
      (fun h1 ↦ ⟨Or.inl h1, ⟨0, by simp [h1], by simp⟩, ⟨1, by simp [h1], by decide⟩⟩)
      (fun h2 ↦ ⟨Or.inr h2, ⟨0, by simp [h2], by simp⟩, ⟨2, by simp [h2], by decide⟩⟩)⟩
  refine ⟨twoSwitchLineNetwork, {0}, sharpUbDecision, fun e he ↦ ?_,
    fun _ ↦ by simp [sharpUbDecision], fun g hg ↦ False.elim (by
      rw [twoSwitchLineNetwork.mem_providers_iff] at hg; simp [twoSwitchLineNetwork] at hg),
    by rw [hc, Finset.card_empty]; simp [twoSwitchLineNetwork],
    by rw [isNonlinearLeaderUbCutFeasible_iff, hc, leaderPhi_apply, prod_eq_zero_of_exists_eq_zero
      _ _ ⟨s(0, 1), by rw [hex_eq]; simp, by simp [sharpUbDecision]⟩, zero_mul, zero_mul]; simp,
    ?_⟩
  · rcases Finset.mem_insert.mp (by simpa [twoSwitchLineNetwork] using he :
      e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3)))) with rfl | he'
    · simp [sharpUbDecision]
    · rw [Finset.mem_singleton.mp he']; simp [sharpUbDecision]
  · have hbl_eq : twoSwitchLineNetwork.ccBlockSet {0} = {0} := by
      ext ℓ; simp [twoSwitchLineNetwork, eq_comm]
    rw [isLinearLeaderUbCutFeasible_iff, hc, hex_eq, hbl_eq]
    simp [Finset.sum_pair (by decide : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 3))),
      twoSwitchLineNetwork, sharpUbDecision]

end Witnesses

end Papers.arxiv_2604_27180
