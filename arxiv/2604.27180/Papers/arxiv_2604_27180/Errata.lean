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

public import Papers.arxiv_2604_27180.CuttingPlane

import Mathlib.Tactic.Linarith

/-!
# Formalization Notes: Sharpness Witnesses, Coloring MIP Counterexample, and Repairs

This module formalizes sharpness witnesses, counterexamples on genuine switching networks, and
repaired formulations for Nguyen, Nagarajan, Ferrando, Bent, and Fobes (`arXiv:2604.27180v2`)
in Lean with standard axioms:

1. **Sharpness of the candidate-leader lower bound in Lemma 1** (Section 5.4, exact linearization
   of the upper-bound leader allocation cut): Lemma 1 of `arXiv:2604.27180v2` explicitly assumes
   `N.kappa ≤ (N.ccCandidateLeaders C).card`. Without this hypothesis, the linearized upper cut
   `IsLinearLeaderUbCutFeasible` is strictly stronger than `IsNonlinearLeaderUbCutFeasible` and can
   reject genuinely `IsMonolithicFeasible` solutions. We exhibit a 3-node, 3-block sharpness
   witness `erratumOneGrid` / `erratumOneDecision` (`erratumOne_counterexample`) and record the
   exact equivalence under `N.kappa ≤ (N.ccCandidateLeaders C).card` (`erratumOne_sharp_repair`).
2. **Global coloring synchronization across disconnected components** (Section 4.4, coloring-based
   leader MIP equations): because the literal coloring-participation and synchronization
   inequalities quantify globally over all switches in `N.switches` without restricting to the
   connected component of each block or switch pair, a disconnected multi-microgrid partition
   forces remote coloring indicators `y^ℓ_{ab} = 1`, driving virtual flow `ξ^ℓ_{ℓℓ'} = 0` across
   disconnected components and contradicting virtual flow balance. We exhibit a 4-node, 4-block
   two-microgrid counterexample `multiMicrogrid` / `xMulti` (`erratumTwo_counterexample`), together
   with a component-restricted coloring formulation `IsComponentColoringLeaderMIP` and the sharp
   Section 5 connected-component repair (`erratumTwo_repair_via_cc_bounds`).

## Main declarations

* `erratumOneGrid`, `erratumOneDecision`, `erratumOne_counterexample`, `erratumOne_sharp_repair`:
  sharpness witness for `N.kappa ≤ (N.ccCandidateLeaders C).card` and exact linearization
  equivalence.
* `multiMicrogrid`, `xMulti`, `erratumTwo_counterexample`: 2-microgrid counterexample to
  `IsColoringLeaderMIP`.
* `SwitchNetwork.ccBlocksOf`, `SwitchNetwork.ccSwitchesOf`, `IsComponentColoringLeaderMIP`,
  `erratumTwo_componentColoring_feasible`, `erratumTwo_ccLowerBound_of_componentColoring`,
  `erratumTwo_repair_via_cc_bounds`: component-restricted coloring MIP and connected-component
  repair theorems.

## Source correspondence

* Section 5.3–5.4 (Leader Allocation Cuts and Exact Linearization): `erratumOne_counterexample` and
  `erratumOne_sharp_repair`.
* Section 4.4 (Coloring-Based Leader Detection and Virtual Flow Verification):
  `erratumTwo_counterexample`, `IsComponentColoringLeaderMIP`,
  `erratumTwo_componentColoring_feasible`, `erratumTwo_ccLowerBound_of_componentColoring`, and
  `erratumTwo_repair_via_cc_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27180

/-! ### Erratum 1: Linearized Upper-Bound Leader Allocation Cut Gap -/

section ErratumOne

/-- Genuine 3-node, 3-block path switching network `1 - 0 - 2` with intermediary node `0`,
provider `1`, consumer `2` (demand `1`), switches `{s(0, 1), s(0, 2)}`, and `kappa = 1`. -/
def erratumOneGrid : SwitchNetwork (Fin 3) (Fin 3) where
  graph := SimpleGraph.fromEdgeSet ({s(0, 1), s(0, 2)} : Set (Sym2 (Fin 3)))
  switches := {s(0, 1), s(0, 2)}
  blockOf u := u
  edgeDir e := if e = s(0, 1) then (1, 0) else (0, 2)
  role u := if u = 0 then .intermediary else if u = 1 then .provider else .consumer
  demand u := if u = 2 then 1 else 0
  genMin _ := 0
  genMax u := if u = 1 then 2 else 0
  flowMax _ := 2
  kappa := 1

instance instDecidableRelErratumOneGridAdj : DecidableRel erratumOneGrid.graph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) ∧ u ≠ v)
    (by simp [erratumOneGrid, SimpleGraph.fromEdgeSet_adj])

private lemma erratumOneGrid_adj_iff {u v : Fin 3} :
    erratumOneGrid.graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) ∧ u ≠ v := by
  simp [erratumOneGrid, SimpleGraph.fromEdgeSet_adj]

private lemma erratumOneGrid_edgeFinset :
    erratumOneGrid.graph.edgeFinset = ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, erratumOneGrid_adj_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.left, fun h ↦ ⟨h, fun huv ↦ ?_⟩⟩
    subst huv
    revert h; fin_cases u <;> decide

instance instIsSwitchNetworkErratumOneGrid : IsSwitchNetwork erratumOneGrid where
  switches_subset := by
    intro e he
    rw [Finset.mem_coe] at he
    rw [← SimpleGraph.mem_edgeFinset, erratumOneGrid_edgeFinset]
    simpa [erratumOneGrid] using he
  fixed_within_block := by
    intro u v hadj hnot
    rw [erratumOneGrid_adj_iff] at hadj
    exact (hnot (by simpa [erratumOneGrid] using hadj.1)).elim
  block_connected ℓ := ⟨ℓ, rfl, fun v hv ↦ by subst hv; rfl⟩
  edgeDir_mk := by
    intro e he
    rw [← SimpleGraph.mem_edgeFinset, erratumOneGrid_edgeFinset] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [erratumOneGrid, Sym2.eq_swap]
    · rw [Finset.mem_singleton.mp he']; simp [erratumOneGrid]
  genMin_le_genMax u _ := by fin_cases u <;> simp [erratumOneGrid]
  flowMax_nonneg _ := by simp [erratumOneGrid]
  one_le_kappa := by simp [erratumOneGrid]

/-- Monolithic-feasible decision vector on `erratumOneGrid` closing `{s(0, 1), s(0, 2)}`,
activating all three blocks, designating provider `1` as the single leader, generating `1`, and
routing unit flow `1 → 0 → 2`. -/
def erratumOneDecision : GridDecision (Fin 3) (Fin 3) where
  zSw e := if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) then 1 else 0
  zBl _ := 1
  zLdr v := if v = 1 then 1 else 0
  rGen v := if v = 1 then 1 else 0
  rFlow e := if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) then 1 else 0

private lemma erratumOne_activeGraph_eq :
    erratumOneGrid.activeGraph erratumOneDecision.zSw = erratumOneGrid.graph := by
  ext u v
  rw [erratumOneGrid.activeGraph_adj]
  refine ⟨And.left, fun h ↦ ⟨h, Or.inr ?_⟩⟩
  rw [erratumOneGrid_adj_iff] at h
  dsimp only [erratumOneDecision]
  split_ifs with h'
  · rfl
  · exact (h' h.1).elim

private lemma erratumOne_isMonolithicFeasible :
    IsMonolithicFeasible erratumOneGrid (fun _ ↦ True) erratumOneDecision := by
  have hconn : erratumOneGrid.graph.Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v ↦ by
      fin_cases v
      · exact .refl _
      · exact SimpleGraph.Adj.reachable (erratumOneGrid_adj_iff.mpr ⟨by simp, by decide⟩)
      · exact SimpleGraph.Adj.reachable (erratumOneGrid_adj_iff.mpr ⟨by simp, by decide⟩)⟩
  have hmcf : IsMcfRadial erratumOneGrid erratumOneDecision.zSw := by
    rw [isMcfRadial_iff_isAcyclic, erratumOne_activeGraph_eq]
    refine SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp ?_
    rw [hconn.cyclomaticNumber_eq, erratumOneGrid_edgeFinset,
      Finset.card_pair (by decide : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 3)))]
    simp
  have hcons : IsBlockConsistent erratumOneGrid erratumOneDecision :=
    fun e he _ _ _ _ ↦ by
      dsimp only [erratumOneDecision]
      split_ifs <;> norm_num
  have hprov : erratumOneGrid.providers = {1} := by
    ext g
    rw [erratumOneGrid.mem_providers_iff]
    fin_cases g <;> simp [erratumOneGrid]
  have hcc : IsCCLeaderBounded erratumOneGrid erratumOneDecision := by
    intro c
    have hc0 : c = (erratumOneGrid.activeGraph erratumOneDecision.zSw).connectedComponentMk 0 := by
      obtain ⟨u, rfl⟩ := c.exists_rep
      apply SimpleGraph.ConnectedComponent.sound
      rw [erratumOne_activeGraph_eq]
      exact hconn.preconnected u 0
    rw [hc0, ccActivation_mk erratumOneGrid hcons 0]
    have hp : erratumOneGrid.ccProviders erratumOneDecision.zSw
        ((erratumOneGrid.activeGraph erratumOneDecision.zSw).connectedComponentMk 0) = {1} := by
      ext g
      rw [SwitchNetwork.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g <;> dsimp
      · simp [erratumOneGrid]
      · simp only [Finset.mem_singleton, iff_true]
        refine ⟨rfl, ?_⟩
        rw [SimpleGraph.ConnectedComponent.eq, erratumOne_activeGraph_eq]
        exact (erratumOneGrid_adj_iff (u := 0) (v := 1) |>.mpr
          ⟨by simp, by decide⟩).symm.reachable
      · simp [erratumOneGrid]
    rw [hp]
    simp [erratumOneDecision, erratumOneGrid]
  have hbin : IsBinaryDecision erratumOneGrid erratumOneDecision := by
    rw [isBinaryDecision_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e _
      dsimp only [erratumOneDecision]
      split_ifs <;> simp [Optimization.isBinary_iff]
    · intro e he
      have he' : e ∉ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
        simpa [erratumOneGrid] using he
      dsimp only [erratumOneDecision]
      split_ifs with h'
      · exact (he' h').elim
      · rfl
    · intro _; simp [erratumOneDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov, Finset.mem_singleton] at hg; subst hg
      simp [erratumOneDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov, Finset.mem_singleton] at hg; simp [erratumOneDecision, hg]
    · intro g hg; rw [hprov, Finset.mem_singleton] at hg; simp [erratumOneDecision, hg]
    · intro e he
      rw [erratumOneGrid_edgeFinset] at he
      dsimp only [erratumOneDecision]
      split_ifs with h'
      · exact (he h').elim
      · rfl
  have hres : IsResourceBalanced erratumOneGrid erratumOneDecision := by
    intro ℓ
    rw [erratumOneGrid.blockNetOutflow_def, erratumOneGrid_edgeFinset]
    have hne : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 3)) := by decide
    have hb0 : erratumOneGrid.blockProviders 0 = ∅ := by
      ext g; rw [erratumOneGrid.mem_blockProviders_iff]; fin_cases g <;> simp [erratumOneGrid]
    have hb1 : erratumOneGrid.blockProviders 1 = {1} := by
      ext g; rw [erratumOneGrid.mem_blockProviders_iff]; fin_cases g <;> simp [erratumOneGrid]
    have hb2 : erratumOneGrid.blockProviders 2 = ∅ := by
      ext g; rw [erratumOneGrid.mem_blockProviders_iff]; fin_cases g <;> simp [erratumOneGrid]
    have hc0 : erratumOneGrid.blockConsumers 0 = ∅ := by
      ext g; rw [erratumOneGrid.mem_blockConsumers_iff]; fin_cases g <;> simp [erratumOneGrid]
    have hc1 : erratumOneGrid.blockConsumers 1 = ∅ := by
      ext g; rw [erratumOneGrid.mem_blockConsumers_iff]; fin_cases g <;> simp [erratumOneGrid]
    have hc2 : erratumOneGrid.blockConsumers 2 = {2} := by
      ext g; rw [erratumOneGrid.mem_blockConsumers_iff]; fin_cases g <;> simp [erratumOneGrid]
    fin_cases ℓ <;> dsimp
    · rw [Finset.sum_pair hne, hb0, hc0]
      simp [erratumOneGrid, erratumOneDecision]
    · rw [Finset.sum_pair hne, hb1, hc1]
      simp [erratumOneGrid, erratumOneDecision]
    · rw [Finset.sum_pair hne, hb2, hc2]
      simp [erratumOneGrid, erratumOneDecision]
  have hgen : IsGenCapacityFeasible erratumOneGrid erratumOneDecision := by
    rw [isGenCapacityFeasible_iff_providers]
    intro g hg
    rw [hprov, Finset.mem_singleton] at hg; subst hg
    simp [erratumOneGrid, erratumOneDecision]
  have hflow : IsFlowLimitFeasible erratumOneGrid erratumOneDecision := by
    rw [isFlowLimitFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun e _ ↦ ?_⟩
    · rw [erratumOneGrid.mem_fixedEdges_iff, ← SimpleGraph.mem_edgeFinset,
        erratumOneGrid_edgeFinset] at he
      exact (he.2 (by simpa [erratumOneGrid] using he.1)).elim
    · dsimp only [erratumOneGrid, erratumOneDecision]
      split_ifs <;> norm_num
  rw [isMonolithicFeasible_iff, isRelaxedFeasible_iff]
  exact ⟨hmcf, hcc, hres, hgen, hflow, hcons,
    isBlockLeaderLimit_of_isCCLeaderBounded erratumOneGrid hbin hcons hcc, trivial, hbin⟩

/-- Counterexample on `erratumOneGrid` with `erratumOneDecision`: `erratumOneGrid` satisfies
`IsSwitchNetwork` and `erratumOneDecision` is `IsMonolithicFeasible`, yet for `C = {0}` and
`S_in = ∅`, `(erratumOneGrid.ccCandidateLeaders C).card < erratumOneGrid.kappa`, the nonlinear
leader cut holds, while the linearized upper leader cut (and hence the combined linearized leader
cut) rejects `erratumOneDecision`. -/
theorem erratumOne_counterexample :
    IsSwitchNetwork erratumOneGrid ∧
    IsMonolithicFeasible erratumOneGrid (fun _ ↦ True) erratumOneDecision ∧
    (erratumOneGrid.ccCandidateLeaders {0}).card < erratumOneGrid.kappa ∧
    IsNonlinearLeaderCutFeasible erratumOneGrid {0} ∅ erratumOneDecision ∧
    ¬ IsLinearLeaderUbCutFeasible erratumOneGrid {0} ∅ erratumOneDecision ∧
    ¬ IsLinearLeaderCutFeasible erratumOneGrid {0} ∅ erratumOneDecision := by
  have hcand : erratumOneGrid.ccCandidateLeaders {0} = ∅ := by
    ext g
    rw [erratumOneGrid.mem_ccCandidateLeaders_iff]
    fin_cases g <;> simp [erratumOneGrid]
  have hex : erratumOneGrid.ccExternalSwitches {0} = {s(0, 1), s(0, 2)} := by
    ext e
    rw [erratumOneGrid.mem_ccExternalSwitches_iff]
    simp only [erratumOneGrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.left, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨Or.inl rfl, ⟨0, by simp, by simp⟩, ⟨1, by simp, by decide⟩⟩
    · exact ⟨Or.inr rfl, ⟨0, by simp, by simp⟩, ⟨2, by simp, by decide⟩⟩
  have hbl : erratumOneGrid.ccBlockSet {0} = {0} := by
    ext ℓ
    rw [erratumOneGrid.mem_ccBlockSet_iff]
    simp [erratumOneGrid, eq_comm]
  have hphi : leaderPhi erratumOneGrid {0} ∅ erratumOneDecision = 0 := by
    rw [leaderPhi_apply, hex, Finset.prod_pair (by decide : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 3)))]
    simp [erratumOneDecision]
  have hnl : IsNonlinearLeaderCutFeasible erratumOneGrid {0} ∅ erratumOneDecision := by
    rw [isNonlinearLeaderCutFeasible_iff, isNonlinearLeaderLbCutFeasible_iff,
      isNonlinearLeaderUbCutFeasible_iff, hphi, hcand]
    simp
  have hnub : ¬ IsLinearLeaderUbCutFeasible erratumOneGrid {0} ∅ erratumOneDecision := by
    rw [isLinearLeaderUbCutFeasible_iff, hcand, hex, hbl,
      Finset.sum_pair (by decide : s(0, 1) ≠ (s(0, 2) : Sym2 (Fin 3)))]
    simp [erratumOneGrid, erratumOneDecision]
  refine ⟨instIsSwitchNetworkErratumOneGrid, erratumOne_isMonolithicFeasible, ?_, hnl, hnub, ?_⟩
  · rw [hcand, Finset.card_empty]
    simp [erratumOneGrid]
  · rw [isLinearLeaderCutFeasible_iff]
    exact fun h ↦ hnub h.2

/-- Sharp equivalence for linearized leader allocation cuts: when
`N.kappa ≤ (N.ccCandidateLeaders C).card` holds (in addition to `S_in ⊆ N.switches` and binary
decision variables), the linearized and nonlinear leader allocation cuts are equivalent. -/
theorem erratumOne_sharp_repair {V B : Type*} (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] (C : Finset V) {S_in : Finset (Sym2 V)} (hSin : S_in ⊆ N.switches)
    (hkap : N.kappa ≤ (N.ccCandidateLeaders C).card) {x : GridDecision V B}
    (hzSw : ∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e))
    (hzBl : ∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ))
    (hzLdr : ∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) :
    IsLinearLeaderCutFeasible N C S_in x ↔ IsNonlinearLeaderCutFeasible N C S_in x :=
  exact_linearization N C hSin (Nat.cast_le.mpr hkap) hzSw hzBl hzLdr

end ErratumOne

/-! ### Erratum 2: Global Coloring Synchronization on Multi-Microgrid Partitions -/

section ErratumTwo

/-- Genuine 4-node, 4-block switching network consisting of two disconnected microgrid pairs
`0 - 1` and `2 - 3`, with providers `0, 2`, consumers `1, 3` (unit demand), switches
`{s(0, 1), s(2, 3)}`, and `kappa = 1`. -/
def multiMicrogrid : SwitchNetwork (Fin 4) (Fin 4) where
  graph := SimpleGraph.fromEdgeSet ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4)))
  switches := {s(0, 1), s(2, 3)}
  blockOf u := u
  edgeDir e := if e = s(0, 1) then (0, 1) else (2, 3)
  role u := if u = 0 ∨ u = 2 then .provider else .consumer
  demand u := if u = 1 ∨ u = 3 then 1 else 0
  genMin _ := 0
  genMax u := if u = 0 ∨ u = 2 then 2 else 0
  flowMax _ := 2
  kappa := 1

instance instDecidableRelMultiMicrogridAdj : DecidableRel multiMicrogrid.graph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) ∧ u ≠ v)
    (by simp [multiMicrogrid, SimpleGraph.fromEdgeSet_adj])

private lemma multiMicrogrid_adj_iff {u v : Fin 4} :
    multiMicrogrid.graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) ∧ u ≠ v := by
  simp [multiMicrogrid, SimpleGraph.fromEdgeSet_adj]

private lemma multiMicrogrid_edgeFinset :
    multiMicrogrid.graph.edgeFinset = ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, multiMicrogrid_adj_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.left, fun h ↦ ⟨h, fun huv ↦ ?_⟩⟩
    subst huv
    revert h; fin_cases u <;> decide

instance instIsSwitchNetworkMultiMicrogrid : IsSwitchNetwork multiMicrogrid where
  switches_subset := by
    intro e he
    rw [Finset.mem_coe] at he
    rw [← SimpleGraph.mem_edgeFinset, multiMicrogrid_edgeFinset]
    simpa [multiMicrogrid] using he
  fixed_within_block := by
    intro u v hadj hnot
    rw [multiMicrogrid_adj_iff] at hadj
    exact (hnot (by simpa [multiMicrogrid] using hadj.1)).elim
  block_connected ℓ := ⟨ℓ, rfl, fun v hv ↦ by subst hv; rfl⟩
  edgeDir_mk := by
    intro e he
    rw [← SimpleGraph.mem_edgeFinset, multiMicrogrid_edgeFinset] at he
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [multiMicrogrid]
    · rw [Finset.mem_singleton.mp he']; simp [multiMicrogrid]
  genMin_le_genMax u _ := by fin_cases u <;> simp [multiMicrogrid]
  flowMax_nonneg _ := by simp [multiMicrogrid]
  one_le_kappa := by simp [multiMicrogrid]

/-- Valid two-microgrid partition decision on `multiMicrogrid`: both switches closed, all blocks
active, providers `0` and `2` designated as leaders, unit generation at `0` and `2`, and unit flow
across each switch (`0 → 1` and `2 → 3`). -/
def xMulti : GridDecision (Fin 4) (Fin 4) where
  zSw e := if e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) then 1 else 0
  zBl _ := 1
  zLdr v := if v = 0 ∨ v = 2 then 1 else 0
  rGen v := if v = 0 ∨ v = 2 then 1 else 0
  rFlow e := if e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) then 1 else 0

private lemma multiMicrogrid_activeGraph_eq :
    multiMicrogrid.activeGraph xMulti.zSw = multiMicrogrid.graph := by
  ext u v
  rw [multiMicrogrid.activeGraph_adj]
  refine ⟨And.left, fun h ↦ ⟨h, Or.inr ?_⟩⟩
  rw [multiMicrogrid_adj_iff] at h
  dsimp only [xMulti]
  split_ifs with h'
  · rfl
  · exact (h' h.1).elim

private lemma multiMicrogrid_adj_unique {a b c : Fin 4}
    (hab : multiMicrogrid.graph.Adj b a) (hbc : multiMicrogrid.graph.Adj b c) : a = c := by
  rw [multiMicrogrid_adj_iff] at hab hbc
  fin_cases b <;> fin_cases a <;> fin_cases c <;> simp_all [Sym2.eq_swap]

private lemma multiMicrogrid_isAcyclic : multiMicrogrid.graph.IsAcyclic := by
  intro v w hw
  cases w with
  | nil => exact hw.ne_nil rfl
  | @cons _ u x hadj1 q =>
    cases q with
    | nil => exact hadj1.ne rfl
    | @cons _ y _ hadj2 q' =>
      have hvx : v = y := multiMicrogrid_adj_unique hadj1.symm hadj2
      have hdup := hw.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hdup
      exact hdup.1 (Or.inl (by subst hvx; exact Sym2.eq_swap))

private lemma multiMicrogrid_isMonolithicFeasible :
    IsMonolithicFeasible multiMicrogrid (fun _ ↦ True) xMulti := by
  have hmcf : IsMcfRadial multiMicrogrid xMulti.zSw := by
    rw [isMcfRadial_iff_isAcyclic, multiMicrogrid_activeGraph_eq]
    exact multiMicrogrid_isAcyclic
  have hcons : IsBlockConsistent multiMicrogrid xMulti := fun e _ _ _ _ _ ↦ by
    dsimp only [xMulti]
    split_ifs <;> norm_num
  have hprov : multiMicrogrid.providers = {0, 2} := by
    ext g
    rw [multiMicrogrid.mem_providers_iff]
    fin_cases g <;> simp [multiMicrogrid]
  have hadj01 : multiMicrogrid.graph.Adj 0 1 :=
    multiMicrogrid_adj_iff.mpr ⟨by simp, by decide⟩
  have hadj23 : multiMicrogrid.graph.Adj 2 3 :=
    multiMicrogrid_adj_iff.mpr ⟨by simp, by decide⟩
  have hnreach : ∀ u v : Fin 4,
      multiMicrogrid.graph.Reachable u v → (u ≤ 1 ↔ v ≤ 1) := by
    intro u v h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact Iff.rfl
    | @cons a b _ hab _ ih =>
      have hsame : a ≤ 1 ↔ b ≤ 1 := by
        rw [multiMicrogrid_adj_iff] at hab
        fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
      exact hsame.trans ih
  have hcc : IsCCLeaderBounded multiMicrogrid xMulti := by
    have hp0 : multiMicrogrid.ccProviders xMulti.zSw
        ((multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 0) = {0} := by
      ext g
      rw [SwitchNetwork.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g <;> dsimp
      · simp [multiMicrogrid]
      · simp [multiMicrogrid]
      · have hne20 : (2 : Fin 4) ≠ 0 := by decide
        simp only [Finset.mem_singleton, hne20, iff_false, not_and]
        intro _ h
        exact absurd ((hnreach 2 0 (by
          rw [← multiMicrogrid_activeGraph_eq]
          exact SimpleGraph.ConnectedComponent.exact h)).mpr (by decide)) (by decide)
      · simp [multiMicrogrid]
    have hp2 : multiMicrogrid.ccProviders xMulti.zSw
        ((multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 2) = {2} := by
      ext g
      rw [SwitchNetwork.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g <;> dsimp
      · have hne02 : (0 : Fin 4) ≠ 2 := by decide
        simp only [Finset.mem_singleton, hne02, iff_false, not_and]
        intro _ h
        exact absurd ((hnreach 0 2 (by
          rw [← multiMicrogrid_activeGraph_eq]
          exact SimpleGraph.ConnectedComponent.exact h)).mp (by decide)) (by decide)
      · simp [multiMicrogrid]
      · simp [multiMicrogrid]
      · simp [multiMicrogrid]
    have hc1 : (multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 1 =
        (multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 0 := by
      apply SimpleGraph.ConnectedComponent.sound
      rw [multiMicrogrid_activeGraph_eq]
      exact hadj01.symm.reachable
    have hc3 : (multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 3 =
        (multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk 2 := by
      apply SimpleGraph.ConnectedComponent.sound
      rw [multiMicrogrid_activeGraph_eq]
      exact hadj23.symm.reachable
    intro c
    obtain ⟨u, hu⟩ := c.exists_rep
    have hc_eq : c = (multiMicrogrid.activeGraph xMulti.zSw).connectedComponentMk u := hu.symm
    rw [hc_eq, ccActivation_mk multiMicrogrid hcons u]
    fin_cases u <;> dsimp
    · rw [hp0, Finset.sum_singleton]; dsimp only [xMulti, multiMicrogrid]; norm_num
    · rw [hc1, hp0, Finset.sum_singleton]; dsimp only [xMulti, multiMicrogrid]; norm_num
    · rw [hp2, Finset.sum_singleton]; dsimp only [xMulti, multiMicrogrid]; norm_num
    · rw [hc3, hp2, Finset.sum_singleton]; dsimp only [xMulti, multiMicrogrid]; norm_num
  have hbin : IsBinaryDecision multiMicrogrid xMulti := by
    rw [isBinaryDecision_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e _
      dsimp only [xMulti]
      split_ifs <;> simp [Optimization.isBinary_iff]
    · intro e he
      have he' : e ∉ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
        simpa [multiMicrogrid] using he
      dsimp only [xMulti]
      split_ifs with h'
      · exact (he' h').elim
      · rfl
    · intro _; simp [xMulti, Optimization.isBinary_iff]
    · intro g hg
      rw [hprov, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [xMulti, Optimization.isBinary_iff]
    · intro g hg
      rw [hprov, Finset.mem_insert, Finset.mem_singleton] at hg
      push Not at hg
      simp [xMulti, hg.1, hg.2]
    · intro g hg
      rw [hprov, Finset.mem_insert, Finset.mem_singleton] at hg
      push Not at hg
      simp [xMulti, hg.1, hg.2]
    · intro e he
      rw [multiMicrogrid_edgeFinset] at he
      dsimp only [xMulti]
      split_ifs with h'
      · exact (he h').elim
      · rfl
  have hres : IsResourceBalanced multiMicrogrid xMulti := by
    intro ℓ
    rw [multiMicrogrid.blockNetOutflow_def, multiMicrogrid_edgeFinset]
    have hne : s(0, 1) ≠ (s(2, 3) : Sym2 (Fin 4)) := by decide
    have hp0 : multiMicrogrid.blockProviders 0 = {0} := by
      ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hp1 : multiMicrogrid.blockProviders 1 = ∅ := by
      ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hp2 : multiMicrogrid.blockProviders 2 = {2} := by
      ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hp3 : multiMicrogrid.blockProviders 3 = ∅ := by
      ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hc0 : multiMicrogrid.blockConsumers 0 = ∅ := by
      ext g; rw [multiMicrogrid.mem_blockConsumers_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hc1 : multiMicrogrid.blockConsumers 1 = {1} := by
      ext g; rw [multiMicrogrid.mem_blockConsumers_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hc2 : multiMicrogrid.blockConsumers 2 = ∅ := by
      ext g; rw [multiMicrogrid.mem_blockConsumers_iff]; fin_cases g <;> simp [multiMicrogrid]
    have hc3 : multiMicrogrid.blockConsumers 3 = {3} := by
      ext g; rw [multiMicrogrid.mem_blockConsumers_iff]; fin_cases g <;> simp [multiMicrogrid]
    fin_cases ℓ <;> dsimp
    · rw [Finset.sum_pair hne, hp0, hc0]
      simp only [multiMicrogrid, xMulti, Finset.sum_singleton, Finset.sum_empty]
      norm_num
    · rw [Finset.sum_pair hne, hp1, hc1]
      simp only [multiMicrogrid, xMulti, Finset.sum_singleton, Finset.sum_empty]
      norm_num
    · rw [Finset.sum_pair hne, hp2, hc2]
      simp only [multiMicrogrid, xMulti, Finset.sum_singleton, Finset.sum_empty]
      norm_num
    · rw [Finset.sum_pair hne, hp3, hc3]
      simp only [multiMicrogrid, xMulti, Finset.sum_singleton, Finset.sum_empty]
      norm_num
  have hgen : IsGenCapacityFeasible multiMicrogrid xMulti := by
    rw [isGenCapacityFeasible_iff_providers]
    intro g hg
    rw [hprov, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp [multiMicrogrid, xMulti]
  have hflow : IsFlowLimitFeasible multiMicrogrid xMulti := by
    rw [isFlowLimitFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun e _ ↦ ?_⟩
    · rw [multiMicrogrid.mem_fixedEdges_iff, ← SimpleGraph.mem_edgeFinset,
        multiMicrogrid_edgeFinset] at he
      exact (he.2 (by simpa [multiMicrogrid] using he.1)).elim
    · dsimp only [multiMicrogrid, xMulti]
      split_ifs <;> norm_num
  rw [isMonolithicFeasible_iff, isRelaxedFeasible_iff]
  exact ⟨hmcf, hcc, hres, hgen, hflow, hcons,
    isBlockLeaderLimit_of_isCCLeaderBounded multiMicrogrid hbin hcons hcc, trivial, hbin⟩

/-- Counterexample for global coloring synchronization: `multiMicrogrid` is a genuine
`IsSwitchNetwork` and `xMulti` is `IsMonolithicFeasible` (a valid two-microgrid partition), yet
no auxiliary variables `(y, xi, eta)` can satisfy `IsColoringLeaderMIP`. -/
theorem erratumTwo_counterexample :
    IsSwitchNetwork multiMicrogrid ∧
    IsMonolithicFeasible multiMicrogrid (fun _ ↦ True) xMulti ∧
    ¬ ∃ (y : Fin 4 → Sym2 (Fin 4) → ℝ) (xi : Fin 4 → Fin 4 → ℝ)
        (eta : Fin 4 → Sym2 (Fin 4) → ℝ),
      IsColoringLeaderMIP multiMicrogrid xMulti y xi eta := by
  refine ⟨instIsSwitchNetworkMultiMicrogrid, multiMicrogrid_isMonolithicFeasible, ?_⟩
  rintro ⟨y, xi, eta, hmip⟩
  rw [isColoringLeaderMIP_iff] at hmip
  rcases hmip with ⟨hy_bin, hxi_bd, hy_zSw, -, hpart, hsync, -, -, -, hdist, hvirt⟩
  have h01_sw : s(0, 1) ∈ multiMicrogrid.switches := by simp [multiMicrogrid]
  have h23_sw : s(2, 3) ∈ multiMicrogrid.switches := by simp [multiMicrogrid]
  have hp0 : multiMicrogrid.blockProviders 0 = {0} := by
    ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
  have hy01 : y 0 s(0, 1) = 1 := by
    have hle := (Finset.single_le_sum (fun ℓ _ ↦ (hy_bin ℓ s(0, 1) h01_sw).nonneg)
      (Finset.mem_univ 0)).trans (hy_zSw s(0, 1) h01_sw)
    have hge := (hpart 0 s(0, 1) h01_sw).2
    rw [hp0, Finset.sum_singleton] at hge
    simp only [xMulti, multiMicrogrid, Finset.mem_insert, Finset.mem_singleton, true_or,
      ↓reduceIte, sub_self, add_zero, Nat.cast_one, one_mul] at hle hge
    linarith
  have hy23 : y 0 s(2, 3) = 1 := by
    have hle := (Finset.single_le_sum (fun ℓ _ ↦ (hy_bin ℓ s(2, 3) h23_sw).nonneg)
      (Finset.mem_univ 0)).trans (hy_zSw s(2, 3) h23_sw)
    have hge := (hsync 0 s(2, 3) h23_sw s(0, 1) h01_sw (by decide)).1
    simp only [xMulti, Finset.mem_insert, Finset.mem_singleton, or_true, true_or, ↓reduceIte,
      sub_self, add_zero, sub_zero] at hle hge
    linarith
  have h23_inc2 : s(2, 3) ∈ multiMicrogrid.incidentSwitches 2 := by
    rw [multiMicrogrid.mem_incidentSwitches_iff]
    exact ⟨h23_sw, 2, Sym2.mem_mk_left 2 3, rfl⟩
  have h23_inc3 : s(2, 3) ∈ multiMicrogrid.incidentSwitches 3 := by
    rw [multiMicrogrid.mem_incidentSwitches_iff]
    exact ⟨h23_sw, 3, Sym2.mem_mk_right 2 3, rfl⟩
  have hxi2_0 : xi 0 2 = 0 := by
    have hnonneg := (hxi_bd 0 2 (by decide)).1
    have hle := hvirt 0 2 (by decide) s(2, 3) h23_inc2
    linarith
  have hxi3_0 : xi 0 3 = 0 := by
    have hnonneg := (hxi_bd 0 3 (by decide)).1
    have hle := hvirt 0 3 (by decide) s(2, 3) h23_inc3
    linarith
  have hbal2 := hdist 0 2 (by decide)
  have hbal3 := hdist 0 3 (by decide)
  have hsum_zero :
      ∑ e ∈ multiMicrogrid.incidentSwitches 0,
        (((if multiMicrogrid.blockOf (multiMicrogrid.edgeDir e).1 = 2 then eta 0 e else 0) -
          (if multiMicrogrid.blockOf (multiMicrogrid.edgeDir e).2 = 2 then eta 0 e else 0)) +
         ((if multiMicrogrid.blockOf (multiMicrogrid.edgeDir e).1 = 3 then eta 0 e else 0) -
          (if multiMicrogrid.blockOf (multiMicrogrid.edgeDir e).2 = 3 then eta 0 e else 0))) =
      0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he_sw : e = s(0, 1) ∨ e = s(2, 3) := by
      have hmem := (multiMicrogrid.mem_incidentSwitches_iff.mp he).1
      simpa [multiMicrogrid] using hmem
    rcases he_sw with rfl | rfl <;> simp [multiMicrogrid]
  rw [Finset.sum_add_distrib] at hsum_zero
  linarith [hbal2, hbal3, hsum_zero, hxi2_0, hxi3_0]

namespace SwitchNetwork

/-- Finset of base blocks reachable from block `ℓ` in `N.blockSwitchGraph zSw`. -/
noncomputable def ccBlocksOf {V B : Type*} (N : SwitchNetwork V B) [Fintype B] (zSw : Sym2 V → ℝ)
    (ℓ : B) : Finset B := by
  classical exact Finset.univ.filter (fun ℓ' : B ↦ (N.blockSwitchGraph zSw).Reachable ℓ ℓ')

/-- Definitional unfolding lemma for `SwitchNetwork.ccBlocksOf`. -/
theorem ccBlocksOf_def {V B : Type*} (N : SwitchNetwork V B) [Fintype B] (zSw : Sym2 V → ℝ)
    (ℓ : B) [DecidablePred fun ℓ' : B ↦ (N.blockSwitchGraph zSw).Reachable ℓ ℓ'] :
    N.ccBlocksOf zSw ℓ =
      Finset.univ.filter (fun ℓ' : B ↦ (N.blockSwitchGraph zSw).Reachable ℓ ℓ') := by
  classical
  dsimp only [ccBlocksOf]
  exact Finset.filter_congr_decidable ..

/-- Membership characterization for `SwitchNetwork.ccBlocksOf`. -/
@[simp, grind =]
theorem mem_ccBlocksOf_iff {V B : Type*} (N : SwitchNetwork V B) [Fintype B] {zSw : Sym2 V → ℝ}
    {ℓ ℓ' : B} :
    ℓ' ∈ N.ccBlocksOf zSw ℓ ↔ (N.blockSwitchGraph zSw).Reachable ℓ ℓ' := by
  classical
  rw [ccBlocksOf_def, Finset.mem_filter]
  simp

/-- Finset of controllable switches belonging to the connected component of block `ℓ` in
`N.blockSwitchGraph zSw`. -/
noncomputable def ccSwitchesOf {V B : Type*} (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ)
    (ℓ : B) : Finset (Sym2 V) := by
  classical
  exact N.switches.filter (fun e ↦ ∃ u ∈ e, (N.blockSwitchGraph zSw).Reachable ℓ (N.blockOf u))

/-- Definitional unfolding lemma for `SwitchNetwork.ccSwitchesOf`. -/
theorem ccSwitchesOf_def {V B : Type*} (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (ℓ : B)
    [DecidablePred fun e : Sym2 V ↦
      ∃ u ∈ e, (N.blockSwitchGraph zSw).Reachable ℓ (N.blockOf u)] :
    N.ccSwitchesOf zSw ℓ = N.switches.filter
      (fun e ↦ ∃ u ∈ e, (N.blockSwitchGraph zSw).Reachable ℓ (N.blockOf u)) := by
  classical
  dsimp only [ccSwitchesOf]
  exact Finset.filter_congr_decidable ..

/-- Membership characterization for `SwitchNetwork.ccSwitchesOf`. -/
@[simp, grind =]
theorem mem_ccSwitchesOf_iff {V B : Type*} (N : SwitchNetwork V B) {zSw : Sym2 V → ℝ}
    {ℓ : B} {e : Sym2 V} :
    e ∈ N.ccSwitchesOf zSw ℓ ↔
      e ∈ N.switches ∧ ∃ u ∈ e, (N.blockSwitchGraph zSw).Reachable ℓ (N.blockOf u) := by
  classical
  rw [ccSwitchesOf_def, Finset.mem_filter]

end SwitchNetwork

/-- Component-restricted coloring-based leader MIP formulation, restricting coloring
participation, coloring synchronization, virtual flow balance, and switch flow restriction to
the active connected component of each block. -/
noncomputable def IsComponentColoringLeaderMIP {V B : Type*} (N : SwitchNetwork V B)
    [Fintype V] [Fintype B] [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) : Prop :=
  (∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
  (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
  (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
  (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
  (∀ ℓ : B, ∀ e ∈ N.switches,
    (∀ u ∈ e, ¬ (N.blockSwitchGraph x.zSw).Reachable ℓ (N.blockOf u)) → y ℓ e = 0) ∧
  (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
    y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
      ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
  (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
    (∃ u ∈ e₁, ∃ v ∈ e₂, (N.activeGraph x.zSw).Reachable u v) →
    y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
      y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
  (∀ ℓ : B,
    x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
      ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
  (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
    -(x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ≤ eta ℓ e ∧
      eta ℓ e ≤ x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ∧
  (∀ ℓ : B,
    (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
      ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
        (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
      ∑ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, xi ℓ ℓ' =
        ((N.ccBlocksOf x.zSw ℓ).card : ℝ) - 1) ∧
  (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ,
    (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
      ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
        (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
      xi ℓ ℓ' = -1) ∧
  (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, ∀ e ∈ N.incidentSwitches ℓ',
    y ℓ e ≤ 1 - xi ℓ ℓ')

/-- Definitional unfolding lemma for `IsComponentColoringLeaderMIP`. -/
theorem isComponentColoringLeaderMIP_def {V B : Type*} (N : SwitchNetwork V B)
    [Fintype V] [Fintype B] [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) :
    IsComponentColoringLeaderMIP N x y xi eta =
      ((∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
      (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        (∀ u ∈ e, ¬ (N.blockSwitchGraph x.zSw).Reachable ℓ (N.blockOf u)) → y ℓ e = 0) ∧
      (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
        y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
      (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
        (∃ u ∈ e₁, ∃ v ∈ e₂, (N.activeGraph x.zSw).Reachable u v) →
        y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
          y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
      (∀ ℓ : B,
        x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
          ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
      (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
        -(x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ≤ eta ℓ e ∧
          eta ℓ e ≤ x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ∧
      (∀ ℓ : B,
        (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
          ∑ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, xi ℓ ℓ' =
            ((N.ccBlocksOf x.zSw ℓ).card : ℝ) - 1) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ,
        (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
          xi ℓ ℓ' = -1) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, ∀ e ∈ N.incidentSwitches ℓ',
        y ℓ e ≤ 1 - xi ℓ ℓ')) :=
  rfl

/-- Characterization of `IsComponentColoringLeaderMIP`. -/
@[simp, grind =]
theorem isComponentColoringLeaderMIP_iff {V B : Type*} (N : SwitchNetwork V B)
    [Fintype V] [Fintype B] [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) :
    IsComponentColoringLeaderMIP N x y xi eta ↔
      (∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
      (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        (∀ u ∈ e, ¬ (N.blockSwitchGraph x.zSw).Reachable ℓ (N.blockOf u)) → y ℓ e = 0) ∧
      (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
        y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
      (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
        (∃ u ∈ e₁, ∃ v ∈ e₂, (N.activeGraph x.zSw).Reachable u v) →
        y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
          y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
      (∀ ℓ : B,
        x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
          ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
      (∀ ℓ : B, ∀ e ∈ N.ccSwitchesOf x.zSw ℓ,
        -(x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ≤ eta ℓ e ∧
          eta ℓ e ≤ x.zSw e * ((N.ccSwitchesOf x.zSw ℓ).card : ℝ)) ∧
      (∀ ℓ : B,
        (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
          ∑ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, xi ℓ ℓ' =
            ((N.ccBlocksOf x.zSw ℓ).card : ℝ) - 1) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ,
        (∑ e ∈ N.ccSwitchesOf x.zSw ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
          xi ℓ ℓ' = -1) ∧
      (∀ ℓ : B, ∀ ℓ' ∈ (N.ccBlocksOf x.zSw ℓ).erase ℓ, ∀ e ∈ N.incidentSwitches ℓ',
        y ℓ e ≤ 1 - xi ℓ ℓ') :=
  Iff.rfl

private lemma multiMicrogrid_blockSwitchGraph_adj_iff {ℓ₁ ℓ₂ : Fin 4} :
    (multiMicrogrid.blockSwitchGraph xMulti.zSw).Adj ℓ₁ ℓ₂ ↔
      (ℓ₁ = 0 ∧ ℓ₂ = 1) ∨ (ℓ₁ = 1 ∧ ℓ₂ = 0) ∨ (ℓ₁ = 2 ∧ ℓ₂ = 3) ∨ (ℓ₁ = 3 ∧ ℓ₂ = 2) := by
  rw [multiMicrogrid.blockSwitchGraph_adj]
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> simp [multiMicrogrid, xMulti]

private lemma multiMicrogrid_blockSwitchGraph_reachable_iff {ℓ₁ ℓ₂ : Fin 4} :
    (multiMicrogrid.blockSwitchGraph xMulti.zSw).Reachable ℓ₁ ℓ₂ ↔ (ℓ₁ ≤ 1 ↔ ℓ₂ ≤ 1) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | @cons a b _ hab _ ih =>
      rw [multiMicrogrid_blockSwitchGraph_adj_iff] at hab
      have hsame : a ≤ 1 ↔ b ≤ 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact hsame.trans ih
  · intro h
    fin_cases ℓ₁ <;> fin_cases ℓ₂
    · exact .refl _
    · exact SimpleGraph.Adj.reachable
        (multiMicrogrid_blockSwitchGraph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩))
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exact SimpleGraph.Adj.reachable
        (multiMicrogrid_blockSwitchGraph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact .refl _
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exact .refl _
    · exact SimpleGraph.Adj.reachable
        (multiMicrogrid_blockSwitchGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exact SimpleGraph.Adj.reachable
        (multiMicrogrid_blockSwitchGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact .refl _

/-- **Component-Restricted Coloring Feasibility Witness**: the two-microgrid partition
`(multiMicrogrid, xMulti)` has an explicit feasible assignment `(y₀, xi₀, eta₀)` under
`IsComponentColoringLeaderMIP`. -/
theorem erratumTwo_componentColoring_feasible :
    ∃ (y : Fin 4 → Sym2 (Fin 4) → ℝ) (xi : Fin 4 → Fin 4 → ℝ)
      (eta : Fin 4 → Sym2 (Fin 4) → ℝ),
      IsComponentColoringLeaderMIP multiMicrogrid xMulti y xi eta := by
  let y₀ : Fin 4 → Sym2 (Fin 4) → ℝ := fun ℓ e ↦
    if (ℓ = 0 ∧ e = s(0, 1)) ∨ (ℓ = 2 ∧ e = s(2, 3)) then 1 else 0
  let xi₀ : Fin 4 → Fin 4 → ℝ := fun ℓ ℓ' ↦
    if (ℓ = 1 ∧ ℓ' = 0) ∨ (ℓ = 3 ∧ ℓ' = 2) then 1 else 0
  let eta₀ : Fin 4 → Sym2 (Fin 4) → ℝ := fun ℓ e ↦
    if (ℓ = 0 ∧ e = s(0, 1)) ∨ (ℓ = 2 ∧ e = s(2, 3)) then 1 else 0
  have hccBlocks0 : multiMicrogrid.ccBlocksOf xMulti.zSw 0 = {0, 1} := by
    ext ℓ'; rw [multiMicrogrid.mem_ccBlocksOf_iff, multiMicrogrid_blockSwitchGraph_reachable_iff]
    fin_cases ℓ' <;> decide
  have hccBlocks1 : multiMicrogrid.ccBlocksOf xMulti.zSw 1 = {0, 1} := by
    ext ℓ'; rw [multiMicrogrid.mem_ccBlocksOf_iff, multiMicrogrid_blockSwitchGraph_reachable_iff]
    fin_cases ℓ' <;> decide
  have hccBlocks2 : multiMicrogrid.ccBlocksOf xMulti.zSw 2 = {2, 3} := by
    ext ℓ'; rw [multiMicrogrid.mem_ccBlocksOf_iff, multiMicrogrid_blockSwitchGraph_reachable_iff]
    fin_cases ℓ' <;> decide
  have hccBlocks3 : multiMicrogrid.ccBlocksOf xMulti.zSw 3 = {2, 3} := by
    ext ℓ'; rw [multiMicrogrid.mem_ccBlocksOf_iff, multiMicrogrid_blockSwitchGraph_reachable_iff]
    fin_cases ℓ' <;> decide
  have hsw_iff : ∀ e : Sym2 (Fin 4),
      e ∈ multiMicrogrid.switches ↔ e = s(0, 1) ∨ e = s(2, 3) := fun e ↦ by
    simp [multiMicrogrid]
  have hccSw0 : multiMicrogrid.ccSwitchesOf xMulti.zSw 0 = {s(0, 1)} := by
    ext e; rw [multiMicrogrid.mem_ccSwitchesOf_iff, hsw_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, u, hu, huR⟩
      · exact rfl
      · exfalso
        rw [multiMicrogrid_blockSwitchGraph_reachable_iff] at huR
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> revert huR <;> decide
    · intro h; subst h
      exact ⟨Or.inl rfl, 0, Sym2.mem_mk_left 0 1,
        multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide)⟩
  have hccSw1 : multiMicrogrid.ccSwitchesOf xMulti.zSw 1 = {s(0, 1)} := by
    ext e; rw [multiMicrogrid.mem_ccSwitchesOf_iff, hsw_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, u, hu, huR⟩
      · exact rfl
      · exfalso
        rw [multiMicrogrid_blockSwitchGraph_reachable_iff] at huR
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> revert huR <;> decide
    · intro h; subst h
      exact ⟨Or.inl rfl, 0, Sym2.mem_mk_left 0 1,
        multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide)⟩
  have hccSw2 : multiMicrogrid.ccSwitchesOf xMulti.zSw 2 = {s(2, 3)} := by
    ext e; rw [multiMicrogrid.mem_ccSwitchesOf_iff, hsw_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, u, hu, huR⟩
      · exfalso
        rw [multiMicrogrid_blockSwitchGraph_reachable_iff] at huR
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> revert huR <;> decide
      · exact rfl
    · intro h; subst h
      exact ⟨Or.inr rfl, 2, Sym2.mem_mk_left 2 3,
        multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide)⟩
  have hccSw3 : multiMicrogrid.ccSwitchesOf xMulti.zSw 3 = {s(2, 3)} := by
    ext e; rw [multiMicrogrid.mem_ccSwitchesOf_iff, hsw_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, u, hu, huR⟩
      · exfalso
        rw [multiMicrogrid_blockSwitchGraph_reachable_iff] at huR
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> revert huR <;> decide
      · exact rfl
    · intro h; subst h
      exact ⟨Or.inr rfl, 2, Sym2.mem_mk_left 2 3,
        multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide)⟩
  have hp0 : multiMicrogrid.blockProviders 0 = {0} := by
    ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
  have hp1 : multiMicrogrid.blockProviders 1 = ∅ := by
    ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
  have hp2 : multiMicrogrid.blockProviders 2 = {2} := by
    ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
  have hp3 : multiMicrogrid.blockProviders 3 = ∅ := by
    ext g; rw [multiMicrogrid.mem_blockProviders_iff]; fin_cases g <;> simp [multiMicrogrid]
  have hinc0 : multiMicrogrid.incidentSwitches 0 = {s(0, 1)} := by
    ext e; rw [multiMicrogrid.mem_incidentSwitches_iff]
    simp only [multiMicrogrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inl rfl, 0, Sym2.mem_mk_left 0 1, rfl⟩⟩
    rintro ⟨rfl | rfl, u, hu, hu0⟩
    · exact rfl
    · exfalso; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp at hu0
  have hinc1 : multiMicrogrid.incidentSwitches 1 = {s(0, 1)} := by
    ext e; rw [multiMicrogrid.mem_incidentSwitches_iff]
    simp only [multiMicrogrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inl rfl, 1, Sym2.mem_mk_right 0 1, rfl⟩⟩
    rintro ⟨rfl | rfl, u, hu, hu1⟩
    · exact rfl
    · exfalso; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp at hu1
  have hinc2 : multiMicrogrid.incidentSwitches 2 = {s(2, 3)} := by
    ext e; rw [multiMicrogrid.mem_incidentSwitches_iff]
    simp only [multiMicrogrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inr rfl, 2, Sym2.mem_mk_left 2 3, rfl⟩⟩
    rintro ⟨rfl | rfl, u, hu, hu2⟩
    · exfalso; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp at hu2
    · exact rfl
  have hinc3 : multiMicrogrid.incidentSwitches 3 = {s(2, 3)} := by
    ext e; rw [multiMicrogrid.mem_incidentSwitches_iff]
    simp only [multiMicrogrid, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨Or.inr rfl, 3, Sym2.mem_mk_right 2 3, rfl⟩⟩
    rintro ⟨rfl | rfl, u, hu, hu3⟩
    · exfalso; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp at hu3
    · exact rfl
  refine ⟨y₀, xi₀, eta₀, ?_⟩
  rw [isComponentColoringLeaderMIP_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ e _; dsimp only [y₀]; split_ifs <;> simp [Optimization.isBinary_iff]
  · intro ℓ ℓ' _; dsimp only [xi₀]; split_ifs <;> norm_num
  · intro e he
    have he' : e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      simpa [multiMicrogrid] using he
    have hne : s(0, 1) ≠ (s(2, 3) : Sym2 (Fin 4)) := by decide
    rcases Finset.mem_insert.mp he' with rfl | he''
    · simp [y₀, xMulti, hne]
    · obtain rfl := Finset.mem_singleton.mp he''
      simp [y₀, xMulti, hne.symm]
  · intro ℓ e _
    fin_cases ℓ <;> dsimp
    · rw [hp0, Finset.sum_singleton]; dsimp only [y₀, xMulti]; split_ifs <;> simp_all
    · rw [hp1, Finset.sum_empty]; dsimp only [y₀]; split_ifs with h <;> simp_all
    · rw [hp2, Finset.sum_singleton]; dsimp only [y₀, xMulti]; split_ifs <;> simp_all
    · rw [hp3, Finset.sum_empty]; dsimp only [y₀]; split_ifs with h <;> simp_all
  · intro ℓ e he hnot
    have he' : e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      simpa [multiMicrogrid] using he
    rcases Finset.mem_insert.mp he' with rfl | he''
    · fin_cases ℓ <;> dsimp at hnot ⊢
      · exfalso; exact hnot 0 (Sym2.mem_mk_left 0 1)
          (multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide))
      · simp [y₀]
      · simp [y₀]
      · simp [y₀]
    · obtain rfl := Finset.mem_singleton.mp he''
      fin_cases ℓ <;> dsimp at hnot ⊢
      · simp [y₀]
      · simp [y₀]
      · exfalso; exact hnot 2 (Sym2.mem_mk_left 2 3)
          (multiMicrogrid_blockSwitchGraph_reachable_iff.mpr (by decide))
      · simp [y₀]
  · intro ℓ e he
    fin_cases ℓ <;> dsimp at he ⊢
    · rw [hccSw0, Finset.mem_singleton] at he; subst he
      rw [hp0, Finset.sum_singleton]; dsimp only [y₀, xMulti, multiMicrogrid]; norm_num
    · rw [hccSw1, Finset.mem_singleton] at he; subst he
      rw [hp1, Finset.sum_empty]; dsimp only [y₀, xMulti, multiMicrogrid]; norm_num
    · rw [hccSw2, Finset.mem_singleton] at he; subst he
      rw [hp2, Finset.sum_singleton]; dsimp only [y₀, xMulti, multiMicrogrid]; norm_num
    · rw [hccSw3, Finset.mem_singleton] at he; subst he
      rw [hp3, Finset.sum_empty]; dsimp only [y₀, xMulti, multiMicrogrid]; norm_num
  · intro ℓ' e₁ he₁ e₂ he₂ hne ⟨u, hu₁, v, hu₂, hreach⟩
    exfalso
    rw [multiMicrogrid.activeGraph_reachable_iff_blockSwitchGraph_reachable,
      multiMicrogrid_blockSwitchGraph_reachable_iff] at hreach
    have h1 : e₁ ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      simpa [multiMicrogrid] using he₁
    have h2 : e₂ ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      simpa [multiMicrogrid] using he₂
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact hne rfl
    · rw [Finset.mem_singleton.mp h2'] at hu₂
      rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hu₂ with rfl | rfl <;> revert hreach <;> decide
    · rw [Finset.mem_singleton.mp h1'] at hu₁
      rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hu₂ with rfl | rfl <;> revert hreach <;> decide
    · exact hne ((Finset.mem_singleton.mp h1').trans (Finset.mem_singleton.mp h2').symm)
  · intro ℓ
    fin_cases ℓ <;> dsimp
    · rw [hp0, hinc0, Finset.sum_singleton, Finset.sum_singleton]
      simp [xMulti, y₀]
    · rw [hp1, hinc1, Finset.sum_singleton, Finset.sum_empty]
      simp [xMulti, y₀]
    · rw [hp2, hinc2, Finset.sum_singleton, Finset.sum_singleton]
      simp [xMulti, y₀]
    · rw [hp3, hinc3, Finset.sum_singleton, Finset.sum_empty]
      simp [xMulti, y₀]
  · intro ℓ e he
    fin_cases ℓ <;> dsimp at he ⊢
    · rw [hccSw0, Finset.mem_singleton] at he; subst he; rw [hccSw0]; simp [xMulti, eta₀]
    · rw [hccSw1, Finset.mem_singleton] at he; subst he; rw [hccSw1]; simp [xMulti, eta₀]
    · rw [hccSw2, Finset.mem_singleton] at he; subst he; rw [hccSw2]; simp [xMulti, eta₀]
    · rw [hccSw3, Finset.mem_singleton] at he; subst he; rw [hccSw3]; simp [xMulti, eta₀]
  · intro ℓ
    fin_cases ℓ <;> dsimp
    · rw [hccSw0, hccBlocks0, Finset.sum_singleton]
      have her : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
      rw [her, Finset.sum_singleton, Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)]
      simp [multiMicrogrid, eta₀, xi₀]; norm_num
    · rw [hccSw1, hccBlocks1, Finset.sum_singleton]
      have her : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
      rw [her, Finset.sum_singleton, Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)]
      simp [multiMicrogrid, eta₀, xi₀]; norm_num
    · rw [hccSw2, hccBlocks2, Finset.sum_singleton]
      have her : ({2, 3} : Finset (Fin 4)).erase 2 = {3} := by decide
      rw [her, Finset.sum_singleton, Finset.card_pair (by decide : (2 : Fin 4) ≠ 3)]
      simp [multiMicrogrid, eta₀, xi₀]; norm_num
    · rw [hccSw3, hccBlocks3, Finset.sum_singleton]
      have her : ({2, 3} : Finset (Fin 4)).erase 3 = {2} := by decide
      rw [her, Finset.sum_singleton, Finset.card_pair (by decide : (2 : Fin 4) ≠ 3)]
      simp [multiMicrogrid, eta₀, xi₀]; norm_num
  · intro ℓ ℓ' hℓ'
    fin_cases ℓ <;> dsimp at hℓ' ⊢
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 0).erase 0 = {1} := by
        rw [hccBlocks0]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hccSw0, Finset.sum_singleton]; simp [multiMicrogrid, eta₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 1).erase 1 = {0} := by
        rw [hccBlocks1]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hccSw1, Finset.sum_singleton]; simp [multiMicrogrid, eta₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 2).erase 2 = {3} := by
        rw [hccBlocks2]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hccSw2, Finset.sum_singleton]; simp [multiMicrogrid, eta₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 3).erase 3 = {2} := by
        rw [hccBlocks3]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hccSw3, Finset.sum_singleton]; simp [multiMicrogrid, eta₀, xi₀]
  · intro ℓ ℓ' hℓ' e he
    fin_cases ℓ <;> dsimp at hℓ' ⊢
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 0).erase 0 = {1} := by
        rw [hccBlocks0]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hinc1, Finset.mem_singleton] at he; subst he; simp [y₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 1).erase 1 = {0} := by
        rw [hccBlocks1]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hinc0, Finset.mem_singleton] at he; subst he; simp [y₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 2).erase 2 = {3} := by
        rw [hccBlocks2]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hinc3, Finset.mem_singleton] at he; subst he; simp [y₀, xi₀]
    · have her : (multiMicrogrid.ccBlocksOf xMulti.zSw 3).erase 3 = {2} := by
        rw [hccBlocks3]; decide
      rw [her, Finset.mem_singleton] at hℓ'; subst hℓ'
      rw [hinc2, Finset.mem_singleton] at he; subst he; simp [y₀, xi₀]

/-- Any decision satisfying `IsComponentColoringLeaderMIP` together with `IsBinaryDecision` and
`IsBlockConsistent` satisfies the connected-component leader lower bound
`ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g` on every connected component `c`. -/
theorem erratumTwo_ccLowerBound_of_componentColoring {V B : Type*} (N : SwitchNetwork V B)
    [IsSwitchNetwork N] [Fintype V] [Fintype B] [DecidableEq B]
    [Fintype N.graph.edgeSet] {x : GridDecision V B} (hbin : IsBinaryDecision N x)
    (hcons : IsBlockConsistent N x) {y : B → Sym2 V → ℝ} {xi : B → B → ℝ}
    {eta : B → Sym2 V → ℝ} (hmip : IsComponentColoringLeaderMIP N x y xi eta) :
    ∀ c : (N.activeGraph x.zSw).ConnectedComponent,
      ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g := by
  classical
  rw [isBinaryDecision_iff] at hbin
  rw [isComponentColoringLeaderMIP_iff] at hmip
  rcases hmip with ⟨hy_bin, -, hy_zSw, hy_ldr, hy_zero, -, -, hbl_act, -, -, -, -⟩
  intro c
  rcases hbin.2.2.1 (N.blockOf c.exists_rep.choose) with hact0 | hact1
  · have hcc0 : ccActivation N x c = 0 := by rw [ccActivation_def]; exact hact0
    rw [hcc0]
    refine Finset.sum_nonneg fun g hg ↦ ?_
    rw [N.mem_ccProviders_iff] at hg
    exact (hbin.2.2.2.1 g (N.mem_providers_iff.mpr hg.1)).nonneg
  · have hcc1 : ccActivation N x c = 1 := by rw [ccActivation_def]; exact hact1
    rw [hcc1]
    by_contra hlt
    push Not at hlt
    have hall0 : ∀ g ∈ N.ccProviders x.zSw c, x.zLdr g = 0 := by
      intro g hg
      have hg_bin : Optimization.IsBinary (x.zLdr g) :=
        hbin.2.2.2.1 g (N.mem_providers_iff.mpr ((N.mem_ccProviders_iff).mp hg).1)
      rcases hg_bin with h0 | h1
      · exact h0
      · exfalso
        have hle := Finset.single_le_sum (f := x.zLdr) (fun g' hg' ↦
          (hbin.2.2.2.1 g' (N.mem_providers_iff.mpr ((N.mem_ccProviders_iff).mp hg').1)).nonneg) hg
        linarith
    have hsum_cc0 : ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g = 0 := Finset.sum_eq_zero hall0
    obtain ⟨u, hu⟩ := c.exists_rep
    let ℓ := N.blockOf u
    have hu_supp : u ∈ c.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hu
    have hzBl1 : x.zBl ℓ = 1 := by
      rw [← ccActivation_eq_zBl_of_mem_supp N hcons hu_supp]
      exact hcc1
    have hblock_sub : ∀ ℓ' : B, (N.blockSwitchGraph x.zSw).Reachable ℓ ℓ' →
        N.blockProviders ℓ' ⊆ N.ccProviders x.zSw c := by
      intro ℓ' hreach g hg
      rw [N.mem_blockProviders_iff] at hg
      rw [N.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      refine ⟨hg.2, ?_⟩
      have hru : (N.activeGraph x.zSw).Reachable u g :=
        (N.activeGraph_reachable_iff_blockSwitchGraph_reachable x.zSw).mpr (hg.1 ▸ hreach)
      exact (SimpleGraph.ConnectedComponent.sound hru.symm).trans hu
    have hsum_ℓ0 : ∑ g ∈ N.blockProviders ℓ, x.zLdr g = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      exact hall0 g (hblock_sub ℓ (.refl ℓ) hg)
    have hy_all0 : ∀ e ∈ N.incidentSwitches ℓ, ∀ ℓ' : B, y ℓ' e = 0 := by
      intro e he ℓ'
      obtain ⟨hsw, w, hw_e, hw_bl⟩ := (N.mem_incidentSwitches_iff).mp he
      rcases hbin.1 e hsw with hz0 | hz1
      · have hle := (Finset.single_le_sum (fun ℓ'' _ ↦ (hy_bin ℓ'' e hsw).nonneg)
          (Finset.mem_univ ℓ')).trans (hy_zSw e hsw)
        rw [hz0] at hle
        exact (hy_bin ℓ' e hsw).eq_zero_of_ne_one (by linarith)
      · by_cases hreach : ∃ a ∈ e, (N.blockSwitchGraph x.zSw).Reachable ℓ' (N.blockOf a)
        · obtain ⟨a, ha_e, ha_r⟩ := hreach
          have hwa : (N.activeGraph x.zSw).Reachable w a := by
            by_cases hwa_eq : w = a
            · subst hwa_eq; exact .refl _
            · induction e using Sym2.ind with
              | _ x₁ x₂ =>
                have hadj : (N.activeGraph x.zSw).Adj w a := by
                  have he_eq : s(w, a) = s(x₁, x₂) := by
                    rcases Sym2.mem_iff.mp hw_e with rfl | rfl <;>
                      rcases Sym2.mem_iff.mp ha_e with rfl | rfl
                    · exact absurd rfl hwa_eq
                    · rfl
                    · exact Sym2.eq_swap
                    · exact absurd rfl hwa_eq
                  rw [N.activeGraph_adj]
                  refine ⟨IsSwitchNetwork.switches_subset (N := N) (Finset.mem_coe.mpr
                    (he_eq ▸ hsw)), Or.inr (he_eq ▸ hz1)⟩
                exact hadj.reachable
          have hwa_bl : (N.blockSwitchGraph x.zSw).Reachable ℓ (N.blockOf a) := by
            rw [← hw_bl, ← N.activeGraph_reachable_iff_blockSwitchGraph_reachable x.zSw]
            exact hwa
          have hℓ'r : (N.blockSwitchGraph x.zSw).Reachable ℓ ℓ' := hwa_bl.trans ha_r.symm
          have hsum_ℓ'0 : ∑ g ∈ N.blockProviders ℓ', x.zLdr g = 0 :=
            Finset.sum_eq_zero fun g hg ↦ hall0 g (hblock_sub ℓ' hℓ'r hg)
          have hle := hy_ldr ℓ' e hsw
          rw [hsum_ℓ'0] at hle
          exact (hy_bin ℓ' e hsw).eq_zero_of_ne_one (by linarith)
        · push Not at hreach
          exact hy_zero ℓ' e hsw hreach
    have hact_le := hbl_act ℓ
    have hsy0 : ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e = 0 :=
      Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun ℓ' _ ↦ hy_all0 e he ℓ'
    rw [hzBl1, hsum_ℓ0, hsy0, add_zero] at hact_le
    linarith

/-- Sharp repair via connected-component leader bounds:
1. The two-microgrid partition `(multiMicrogrid, xMulti)` directly satisfies `IsCCLeaderBounded`
   (and `IsMonolithicFeasible`).
2. For any switching network `N` with `[IsSwitchNetwork N]` and any decision `x` satisfying
   `IsBinaryDecision`, `IsBlockConsistent`, and `IsBlockLeaderLimit`, the full connected-component
   leader constraint `IsCCLeaderBounded N x` holds if and only if every active connected component
   satisfies the nonlinear leader allocation cut. -/
theorem erratumTwo_repair_via_cc_bounds :
    (IsCCLeaderBounded multiMicrogrid xMulti ∧
      IsMonolithicFeasible multiMicrogrid (fun _ ↦ True) xMulti) ∧
    ∀ {V B : Type*} (N : SwitchNetwork V B) [IsSwitchNetwork N] [Fintype V] [DecidableEq V]
      [DecidableEq B] [Fintype N.graph.edgeSet] {x : GridDecision V B},
      IsBinaryDecision N x → IsBlockConsistent N x → IsBlockLeaderLimit N x →
      (IsCCLeaderBounded N x ↔
        ∀ (c : (N.activeGraph x.zSw).ConnectedComponent) [Fintype c.supp],
          ccActivation N x c = 1 →
          IsNonlinearLeaderCutFeasible N c.supp.toFinset
            (N.ccActiveInternalSwitches x.zSw c.supp.toFinset) x) := by
  classical
  refine ⟨⟨?_, multiMicrogrid_isMonolithicFeasible⟩, ?_⟩
  · have hm := multiMicrogrid_isMonolithicFeasible
    rw [isMonolithicFeasible_iff] at hm
    exact hm.2.1
  · intro V B N _ _ _ _ _ x hbin hcons hbl
    constructor
    · intro hcc c _ _
      exact isNonlinearLeaderCutFeasible_of_cc N c hbin hcc
    · intro hcut c
      have hbin' := hbin
      rw [isBinaryDecision_iff] at hbin'
      rcases hbin'.2.2.1 (N.blockOf c.exists_rep.choose) with hact0 | hact1
      · have hcc0 : ccActivation N x c = 0 := by rw [ccActivation_def]; exact hact0
        exact isCCLeaderBounded_on_cc_of_ccActivation_eq_zero N hbin hcons hbl c hcc0
      · have hcc1 : ccActivation N x c = 1 := by rw [ccActivation_def]; exact hact1
        have _ : Fintype c.supp := inferInstance
        have hnl := hcut c hcc1
        rw [isNonlinearLeaderCutFeasible_iff, isNonlinearLeaderLbCutFeasible_iff,
          isNonlinearLeaderUbCutFeasible_iff,
          leaderPhi_eq_one_of_ccActivation_eq_one N hbin hcons c hcc1,
          N.ccCandidateLeaders_supp_eq_ccProviders x.zSw c, mul_one, add_sub_cancel] at hnl
        rw [hcc1, mul_one]
        exact hnl

end ErratumTwo

end Papers.arxiv_2604_27180
