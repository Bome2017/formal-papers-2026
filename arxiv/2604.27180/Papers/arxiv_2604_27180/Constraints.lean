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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Combinatorial.SpanningTreeFlow
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2604_27180.Network

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Partitioning Constraints, Feasible Regions, and Topological Attainment

This module formalizes the optimal network partitioning problem, constraint families, structural
equivalences, and compactness/attainment properties from Sections 3 and 4 of Nguyen, Nagarajan,
Ferrando, Bent, and Fobes (`arXiv:2604.27180`).

## Main declarations

* **Section 4.1 (Multi-commodity flow radiality)**: `activeEdgeStatus`, `IsMcfRadialOnCC`,
  `IsMcfRadial`, `isMcfRadialOnCC_iff_isTree`, `isMcfRadial_iff_isAcyclic`, and
  `fixedGraph_isAcyclic_of_isMcfRadial`.
* **Sections 4.2–4.4 (Resource, flow, block, and leader constraints)**: `IsResourceBalanced`,
  `IsGenCapacityFeasible`, `isGenCapacityFeasible_iff_providers`, `IsFlowLimitFeasible`,
  `IsBlockConsistent`, `zBl_eq_of_activeGraph_reachable`, `ccActivation`, `ccActivation_mk`,
  `SwitchNetwork.ccProviders`, `IsCCLeaderBounded`, `IsBlockLeaderLimit`, and
  `IsColoringLeaderMIP`.
* **Section 3 (Variable domains, feasible regions, and attainment)**: `IsBinaryDecision`,
  `isBlockLeaderLimit_of_isCCLeaderBounded`, `IsRelaxedFeasible`, `IsMonolithicFeasible`,
  `GridDecision.toProd`, `instTopologicalSpaceGridDecision`, `instT2SpaceGridDecision`,
  continuity of all coordinate projections, `isCompact_setOf_isRelaxedFeasible`, and
  `exists_isMinOn_of_subset_relaxedFeasible`.

## Source correspondence

* Section 3 (Optimal Network Partitioning Problem): `IsBinaryDecision`, `IsRelaxedFeasible`,
  `IsMonolithicFeasible`, `isCompact_setOf_isRelaxedFeasible`, and
  `exists_isMinOn_of_subset_relaxedFeasible`.
* Section 4.1 (Network Configuration Constraints): `activeEdgeStatus`, `IsMcfRadialOnCC`,
  `IsMcfRadial`, `isMcfRadialOnCC_iff_isTree`, `isMcfRadial_iff_isAcyclic`, and
  `fixedGraph_isAcyclic_of_isMcfRadial`.
* Section 4.2 (Resource Allocation Constraints): `IsResourceBalanced`, `IsGenCapacityFeasible`,
  and `IsFlowLimitFeasible`.
* Section 4.3 (Block Status Constraints): `IsBlockConsistent` and
  `zBl_eq_of_activeGraph_reachable`.
* Section 4.4 (Leader Constraints in Subnetworks): `ccActivation`, `SwitchNetwork.ccProviders`,
  `IsCCLeaderBounded`, `IsColoringLeaderMIP`, `IsBlockLeaderLimit`, and
  `isBlockLeaderLimit_of_isCCLeaderBounded`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27180

/-! ### Section 4.1: Multi-Commodity Flow Radiality -/

section Radiality

variable {V B : Type*}

/-- Undirected active edge status `β_e ∈ {0, 1}` under switch decision `zSw`: `1` on fixed
edges, and `1` (resp. `0`) on switches with `zSw e = 1` (resp. `zSw e ≠ 1`). -/
noncomputable def activeEdgeStatus (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ := by
  classical exact if e ∈ N.switches then (if zSw e = 1 then 1 else 0) else 1

/-- Definitional unfolding lemma for `activeEdgeStatus`. -/
theorem activeEdgeStatus_def (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (e : Sym2 V)
    [Decidable (e ∈ N.switches)] [Decidable (zSw e = 1)] :
    activeEdgeStatus N zSw e = if e ∈ N.switches then (if zSw e = 1 then 1 else 0) else 1 := by
  classical
  dsimp only [activeEdgeStatus]
  exact ite_congr (propext Iff.rfl)
    (fun _ ↦ ite_congr (propext Iff.rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ ↦ rfl)

/-- Pointwise evaluation of `activeEdgeStatus`. -/
@[simp, grind =]
theorem activeEdgeStatus_apply (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (e : Sym2 V)
    [Decidable (e ∈ N.switches)] [Decidable (zSw e = 1)] :
    activeEdgeStatus N zSw e = if e ∈ N.switches then (if zSw e = 1 then 1 else 0) else 1 :=
  activeEdgeStatus_def N zSw e

/-- Every value of `activeEdgeStatus` is `0` or `1`. -/
theorem activeEdgeStatus_eq_zero_or_one (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ)
    (e : Sym2 V) : activeEdgeStatus N zSw e = 0 ∨ activeEdgeStatus N zSw e = 1 := by
  classical
  rw [activeEdgeStatus_def]
  split_ifs <;> simp

/-- `activeEdgeStatus N zSw e` equals `1` iff `e ∉ N.switches ∨ zSw e = 1`. -/
theorem activeEdgeStatus_eq_one_iff (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (e : Sym2 V) :
    activeEdgeStatus N zSw e = 1 ↔ e ∉ N.switches ∨ zSw e = 1 := by
  classical
  rw [activeEdgeStatus_def]
  split_ifs <;> simp [*]

/-- `activeEdgeStatus N zSw e` equals `0` iff `e ∈ N.switches ∧ zSw e ≠ 1`. -/
theorem activeEdgeStatus_eq_zero_iff (N : SwitchNetwork V B) (zSw : Sym2 V → ℝ) (e : Sym2 V) :
    activeEdgeStatus N zSw e = 0 ↔ e ∈ N.switches ∧ zSw e ≠ 1 := by
  classical
  rw [activeEdgeStatus_def]
  split_ifs <;> simp [*]

/-- For an edge of `N.graph`, `activeEdgeStatus N zSw s(u, v) = 1` iff `(u, v)` is adjacent in
`N.activeGraph zSw`. -/
theorem activeEdgeStatus_eq_one_iff_activeGraph_adj (N : SwitchNetwork V B) [IsSwitchNetwork N]
    (zSw : Sym2 V → ℝ) {u v : V} (huv : N.graph.Adj u v) :
    activeEdgeStatus N zSw s(u, v) = 1 ↔ (N.activeGraph zSw).Adj u v := by
  rw [activeEdgeStatus_eq_one_iff, N.activeGraph_adj zSw]
  exact ⟨fun h ↦ ⟨huv, h⟩, fun h ↦ h.2⟩

/-- Multi-commodity flow radiality constraint on a connected component `c` of `N.activeGraph zSw`,
modeling flow conservation, flow limits, spanning-tree arc count, directional edge status, and
binary arc indicators on the induced graph `N.graph.induce c.supp`. -/
noncomputable def IsMcfRadialOnCC (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) (c : (N.activeGraph zSw).ConnectedComponent) : Prop := by
  classical
  let G_c : SimpleGraph c.supp := N.graph.induce c.supp
  exact ∃ (i_r : c.supp) (f : {k : c.supp // k ≠ i_r} → G_c.Dart → ℝ) (lam : G_c.Dart → ℝ),
    (∀ k i, G_c.dartNetInflow (f k) i =
      if i = i_r then -1 else if i = k.1 then 1 else 0) ∧
    (∀ k d, 0 ≤ f k d ∧ f k d ≤ lam d) ∧
    (∑ d : G_c.Dart, lam d = (Fintype.card c.supp : ℝ) - 1) ∧
    (∀ d : G_c.Dart, lam d + lam d.symm = activeEdgeStatus N zSw (d.edge.map Subtype.val)) ∧
    (∀ d : G_c.Dart, Optimization.IsBinary (lam d))

/-- Definitional unfolding lemma for `IsMcfRadialOnCC`. -/
theorem isMcfRadialOnCC_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) (c : (N.activeGraph zSw).ConnectedComponent)
    [Fintype c.supp] [Fintype (N.graph.induce c.supp).Dart] :
    IsMcfRadialOnCC N zSw c =
      ∃ (i_r : c.supp)
        (f : {k : c.supp // k ≠ i_r} → (N.graph.induce c.supp).Dart → ℝ)
        (lam : (N.graph.induce c.supp).Dart → ℝ),
        (∀ k i, (N.graph.induce c.supp).dartNetInflow (f k) i =
          if i = i_r then -1 else if i = k.1 then 1 else 0) ∧
        (∀ k d, 0 ≤ f k d ∧ f k d ≤ lam d) ∧
        (∑ d : (N.graph.induce c.supp).Dart, lam d = (Fintype.card c.supp : ℝ) - 1) ∧
        (∀ d : (N.graph.induce c.supp).Dart,
          lam d + lam d.symm = activeEdgeStatus N zSw (d.edge.map Subtype.val)) ∧
        (∀ d : (N.graph.induce c.supp).Dart, Optimization.IsBinary (lam d)) := by
  classical
  dsimp only [IsMcfRadialOnCC]
  convert rfl

/-- Characterization of `IsMcfRadialOnCC`. -/
theorem isMcfRadialOnCC_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) (c : (N.activeGraph zSw).ConnectedComponent)
    [Fintype c.supp] [Fintype (N.graph.induce c.supp).Dart] :
    IsMcfRadialOnCC N zSw c ↔
      ∃ (i_r : c.supp)
        (f : {k : c.supp // k ≠ i_r} → (N.graph.induce c.supp).Dart → ℝ)
        (lam : (N.graph.induce c.supp).Dart → ℝ),
        (∀ k i, (N.graph.induce c.supp).dartNetInflow (f k) i =
          if i = i_r then -1 else if i = k.1 then 1 else 0) ∧
        (∀ k d, 0 ≤ f k d ∧ f k d ≤ lam d) ∧
        (∑ d : (N.graph.induce c.supp).Dart, lam d = (Fintype.card c.supp : ℝ) - 1) ∧
        (∀ d : (N.graph.induce c.supp).Dart,
          lam d + lam d.symm = activeEdgeStatus N zSw (d.edge.map Subtype.val)) ∧
        (∀ d : (N.graph.induce c.supp).Dart, Optimization.IsBinary (lam d)) := by
  rw [isMcfRadialOnCC_def]

/-- Multi-commodity flow radiality for all connected components of `N.activeGraph zSw`. -/
def IsMcfRadial (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) : Prop :=
  ∀ c : (N.activeGraph zSw).ConnectedComponent, IsMcfRadialOnCC N zSw c

/-- Definitional unfolding lemma for `IsMcfRadial`. -/
theorem isMcfRadial_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) :
    IsMcfRadial N zSw =
      ∀ c : (N.activeGraph zSw).ConnectedComponent, IsMcfRadialOnCC N zSw c :=
  rfl

/-- Characterization of `IsMcfRadial`. -/
@[simp, grind =]
theorem isMcfRadial_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    (zSw : Sym2 V → ℝ) :
    IsMcfRadial N zSw ↔
      ∀ c : (N.activeGraph zSw).ConnectedComponent, IsMcfRadialOnCC N zSw c :=
  Iff.rfl

private lemma dartNetInflow_single_dart {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    [Fintype G.Dart] (d₀ : G.Dart) (i : W) :
    G.dartNetInflow (fun d ↦ if d = d₀ then (1 : ℝ) else 0) i =
      (if i = d₀.snd then 1 else 0) - (if i = d₀.fst then 1 else 0) := by
  rw [SimpleGraph.dartNetInflow_def]
  have hin : (∑ d : G.Dart, if d.snd = i then (if d = d₀ then (1 : ℝ) else 0) else 0) =
      if i = d₀.snd then 1 else 0 := by
    rw [Finset.sum_eq_single d₀]
    · by_cases hi : i = d₀.snd <;> simp [hi, eq_comm]
    · intro d _ hd; split_ifs <;> simp_all
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hout : (∑ d : G.Dart, if d.fst = i then (if d = d₀ then (1 : ℝ) else 0) else 0) =
      if i = d₀.fst then 1 else 0 := by
    rw [Finset.sum_eq_single d₀]
    · by_cases hi : i = d₀.fst <;> simp [hi, eq_comm]
    · intro d _ hd; split_ifs <;> simp_all
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hin, hout]

private lemma dartNetInflow_walkDartIndicator {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    [Fintype G.Dart] :
    ∀ {a b : W} (q : G.Walk a b), q.darts.Nodup →
      ∀ i : W, G.dartNetInflow (fun d ↦ if d ∈ q.darts then (1 : ℝ) else 0) i =
        (if i = b then 1 else 0) - (if i = a then 1 else 0)
  | a, _, .nil, _, i => by
    simp only [SimpleGraph.Walk.darts_nil, List.not_mem_nil, ↓reduceIte, sub_self]
    exact SimpleGraph.dartNetInflow_zero G i
  | a, b, .cons hadj q', hnodup, i => by
    let d₀ : G.Dart := ⟨(a, _), hadj⟩
    have hnodup' : q'.darts.Nodup := (List.nodup_cons.mp hnodup).2
    have hd₀_not : d₀ ∉ q'.darts := (List.nodup_cons.mp hnodup).1
    have hsplit : (fun d : G.Dart ↦ if d ∈ (SimpleGraph.Walk.cons hadj q').darts then (1 : ℝ)
        else 0) =
        (fun d : G.Dart ↦ if d = d₀ then (1 : ℝ) else 0) +
          (fun d : G.Dart ↦ if d ∈ q'.darts then (1 : ℝ) else 0) := by
      ext d
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons, Pi.add_apply]
      by_cases h1 : d = d₀
      · subst h1; simp [d₀, hd₀_not]
      · dsimp only [d₀] at *
        by_cases h2 : d ∈ q'.darts <;> simp [h1, h2]
    rw [hsplit, SimpleGraph.dartNetInflow_add, dartNetInflow_single_dart,
      dartNetInflow_walkDartIndicator q' hnodup' i]
    dsimp only [d₀]
    abel

private lemma start_mem_edgeSide_of_mem_darts {W : Type*} [Fintype W] {H : SimpleGraph W} :
    ∀ {s t : W} {p : H.Walk s t}, p.IsPath →
      ∀ {d : H.Dart}, d ∈ p.darts → s ∈ H.edgeSide d.fst d.snd
  | _, _, .nil, _, _, hd => by simp at hd
  | s, t, .cons (v := x) hadj q, hp, d, hd => by
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hdq
    · exact H.self_mem_edgeSide s x
    · have hs_not : s ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hfst_ne : s ≠ d.fst := fun h ↦
        hs_not (h ▸ q.dart_fst_mem_support_of_mem_darts hdq)
      have hsnd_ne : s ≠ d.snd := fun h ↦
        hs_not (h ▸ q.dart_snd_mem_support_of_mem_darts hdq)
      have hne : s(s, x) ≠ s(d.fst, d.snd) := by
        intro heq
        have hmem : s ∈ s(d.fst, d.snd) := heq ▸ Sym2.mem_mk_left s x
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact hfst_ne rfl
        · exact hsnd_ne rfl
      exact (hadj.mem_edgeSide_iff hne).mpr
        (start_mem_edgeSide_of_mem_darts hp.of_cons hdq)

/-- **MCF Radiality Equivalences on a Connected Component**: `IsMcfRadialOnCC N zSw c` holds
if and only if the active subgraph induced on `c` is a tree. -/
theorem isMcfRadialOnCC_iff_isTree (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] (zSw : Sym2 V → ℝ)
    (c : (N.activeGraph zSw).ConnectedComponent) :
    IsMcfRadialOnCC N zSw c ↔ c.toSimpleGraph.IsTree := by
  classical
  let G_c : SimpleGraph c.supp := N.graph.induce c.supp
  have h_le : c.toSimpleGraph ≤ G_c := by
    intro u v huv
    exact (N.activeGraph_le_graph zSw) huv
  have h_edge_eq : ∀ d : G_c.Dart,
      activeEdgeStatus N zSw (d.edge.map Subtype.val) =
        if c.toSimpleGraph.Adj d.fst d.snd then 1 else 0 := by
    intro d
    have hG : N.graph.Adj d.fst.1 d.snd.1 := d.adj
    have hmap : d.edge.map Subtype.val = s(d.fst.1, d.snd.1) := rfl
    rw [hmap]
    by_cases hadj : c.toSimpleGraph.Adj d.fst d.snd
    · simp only [hadj, ↓reduceIte]
      exact (activeEdgeStatus_eq_one_iff_activeGraph_adj N zSw hG).mpr hadj
    · simp only [hadj, ↓reduceIte]
      have hne1 : activeEdgeStatus N zSw s(d.fst.1, d.snd.1) ≠ 1 :=
        mt (activeEdgeStatus_eq_one_iff_activeGraph_adj N zSw hG).mp hadj
      exact (activeEdgeStatus_eq_zero_or_one N zSw _).resolve_right hne1
  have hdart_equiv : {d : G_c.Dart // c.toSimpleGraph.Adj d.fst d.snd} ≃ c.toSimpleGraph.Dart :=
    { toFun := fun d ↦ ⟨d.1.toProd, d.2⟩
      invFun := fun d ↦ ⟨⟨d.toProd, h_le d.adj⟩, d.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_act : ∑ d : G_c.Dart, activeEdgeStatus N zSw (d.edge.map Subtype.val) =
      ((2 * c.toSimpleGraph.edgeFinset.card : ℕ) : ℝ) := by
    simp_rw [h_edge_eq]
    have hfilt : (∑ d : G_c.Dart, if c.toSimpleGraph.Adj d.fst d.snd then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun d : G_c.Dart ↦ c.toSimpleGraph.Adj d.fst d.snd)).card : ℝ) := by
      simp
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr hdart_equiv,
      SimpleGraph.dart_card_eq_twice_card_edges]
  rw [isMcfRadialOnCC_iff]
  constructor
  · rintro ⟨i_r, f, lam, -, -, hsum, hdir, -⟩
    have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
    have hsymm : ∑ d : G_c.Dart, lam d.symm = ∑ d : G_c.Dart, lam d :=
      Fintype.sum_equiv ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
        SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩ _ _ fun _ ↦ rfl
    have hsum_dir : ∑ d : G_c.Dart, (lam d + lam d.symm) =
        2 * ((Fintype.card c.supp : ℝ) - 1) := by
      rw [Finset.sum_add_distrib, hsymm, ← two_mul, hsum]
    have hdir_sum : ∑ d : G_c.Dart, (lam d + lam d.symm) =
        ∑ d : G_c.Dart, activeEdgeStatus N zSw (d.edge.map Subtype.val) :=
      Finset.sum_congr rfl fun d _ ↦ hdir d
    rw [hsum_dir, hsum_act] at hdir_sum
    have hcard_pos : 1 ≤ Fintype.card c.supp :=
      Fintype.card_pos_iff.mpr hconn.nonempty
    have hcast_eq : ((2 * c.toSimpleGraph.edgeFinset.card : ℕ) : ℝ) =
        ((2 * (Fintype.card c.supp - 1) : ℕ) : ℝ) := by
      rw [← hdir_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hcard_pos, Nat.cast_one]
    have hcard_eq : c.toSimpleGraph.edgeFinset.card = Fintype.card c.supp - 1 := by
      have h2 := Nat.cast_injective (R := ℝ) hcast_eq
      omega
    change c.toSimpleGraph.edgeFinset.card = Fintype.card c - 1 at hcard_eq
    change 1 ≤ Fintype.card c at hcard_pos
    have hcyc0 : c.toSimpleGraph.cyclomaticNumber = 0 := by
      rw [hconn.cyclomaticNumber_eq, hcard_eq]
      omega
    have hacyc : c.toSimpleGraph.IsAcyclic :=
      SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcyc0
    exact ⟨hconn, hacyc⟩
  · intro hTree
    obtain ⟨r, hr⟩ := c.exists_rep
    let i_r : c.supp := ⟨r, hr⟩
    let lam : G_c.Dart → ℝ := fun d ↦
      if c.toSimpleGraph.Adj d.fst d.snd ∧ i_r ∈ c.toSimpleGraph.edgeSide d.fst d.snd
      then 1 else 0
    let f : {k : c.supp // k ≠ i_r} → G_c.Dart → ℝ := fun k d ↦
      if d ∈ ((hTree.uniquePath i_r k.1).mapLe h_le).darts then 1 else 0
    have hdir : ∀ d : G_c.Dart,
        lam d + lam d.symm = activeEdgeStatus N zSw (d.edge.map Subtype.val) := by
      intro d
      rw [h_edge_eq d]
      by_cases hadj : c.toSimpleGraph.Adj d.fst d.snd
      · have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hadj
        have hcompl := hbr.compl_edgeSide hTree.connected.preconnected
        dsimp only [lam]
        by_cases hside : i_r ∈ c.toSimpleGraph.edgeSide d.fst d.snd
        · have hnside : i_r ∉ c.toSimpleGraph.edgeSide d.snd d.fst := by
            rw [← hcompl, Finset.mem_compl]; exact not_not.mpr hside
          simp [hadj, hadj.symm, hside, hnside]
        · have hside' : i_r ∈ c.toSimpleGraph.edgeSide d.snd d.fst := by
            rw [← hcompl, Finset.mem_compl]; exact hside
          simp [hadj, hadj.symm, hside, hside']
      · have hadj' : ¬c.toSimpleGraph.Adj d.snd d.fst := fun h ↦ hadj h.symm
        dsimp only [lam]
        simp [hadj, hadj']
    refine ⟨i_r, f, lam, ?_, ?_, ?_, hdir, ?_⟩
    · intro k i
      have hpath : ((hTree.uniquePath i_r k.1).mapLe h_le).IsPath :=
        (hTree.uniquePath_isPath i_r k.1).mapLe h_le
      have hfl := dartNetInflow_walkDartIndicator ((hTree.uniquePath i_r k.1).mapLe h_le)
        (SimpleGraph.Walk.darts_nodup_of_support_nodup hpath.support_nodup) i
      rw [hfl]
      by_cases hir : i = i_r
      · subst hir; simp [k.2.symm]
      · by_cases hik : i = k.1
        · subst hik; simp [hir]
        · simp [hir, hik]
    · intro k d
      refine ⟨by dsimp only [f]; split_ifs <;> norm_num, ?_⟩
      dsimp only [f]
      split_ifs with hd
      · rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd
        obtain ⟨d', hd'mem, hd'eq⟩ := hd
        have hfst : d'.fst = d.fst := congrArg (Prod.fst ∘ SimpleGraph.Dart.toProd) hd'eq
        have hsnd : d'.snd = d.snd := congrArg (Prod.snd ∘ SimpleGraph.Dart.toProd) hd'eq
        have hadj : c.toSimpleGraph.Adj d.fst d.snd := hfst ▸ hsnd ▸ d'.adj
        have hside : i_r ∈ c.toSimpleGraph.edgeSide d.fst d.snd := by
          have hs := start_mem_edgeSide_of_mem_darts (hTree.uniquePath_isPath i_r k.1) hd'mem
          rwa [hfst, hsnd] at hs
        dsimp only [lam]
        simp [hadj, hside]
      · dsimp only [lam]; split_ifs <;> norm_num
    · have hsymm : ∑ d : G_c.Dart, lam d.symm = ∑ d : G_c.Dart, lam d :=
        Fintype.sum_equiv ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
          SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩ _ _ fun _ ↦ rfl
      have hcyc0 : c.toSimpleGraph.cyclomaticNumber = 0 := hTree.cyclomaticNumber_eq_zero
      rw [hTree.connected.cyclomaticNumber_eq] at hcyc0
      have hcard_pos : 1 ≤ Fintype.card c.supp := Fintype.card_pos_iff.mpr hTree.connected.nonempty
      have hle_verts := hTree.connected.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_coe_set_eq, ← c.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card] at hle_verts
      have hcard_eq_types : Fintype.card c = Fintype.card c.supp :=
        Fintype.card_congr (Equiv.refl _)
      have hcard_eq : c.toSimpleGraph.edgeFinset.card = Fintype.card c.supp - 1 := by
        omega
      have h2sum : 2 * ∑ d : G_c.Dart, lam d = 2 * ((Fintype.card c.supp : ℝ) - 1) := by
        rw [two_mul]
        calc
          ∑ d : G_c.Dart, lam d + ∑ d : G_c.Dart, lam d
            = ∑ d : G_c.Dart, lam d + ∑ d : G_c.Dart, lam d.symm := by rw [hsymm]
          _ = ∑ d : G_c.Dart, (lam d + lam d.symm) := (Finset.sum_add_distrib).symm
          _ = ∑ d : G_c.Dart, activeEdgeStatus N zSw (d.edge.map Subtype.val) :=
              Finset.sum_congr rfl fun d _ ↦ hdir d
          _ = ((2 * c.toSimpleGraph.edgeFinset.card : ℕ) : ℝ) := hsum_act
          _ = 2 * ((Fintype.card c.supp : ℝ) - 1) := by
              rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hcard_pos, Nat.cast_one]
      linarith
    · intro d
      dsimp only [lam]
      exact Optimization.isBinary_ite _

/-- **Global MCF Radiality Equivalence**: `IsMcfRadial N zSw` holds if and only if
`N.activeGraph zSw` is acyclic. -/
theorem isMcfRadial_iff_isAcyclic (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] (zSw : Sym2 V → ℝ) :
    IsMcfRadial N zSw ↔ (N.activeGraph zSw).IsAcyclic := by
  simp_rw [isMcfRadial_iff, isMcfRadialOnCC_iff_isTree]
  constructor
  · intro hTree v w hw
    let c := (N.activeGraph zSw).connectedComponentMk v
    have hsupp : ∀ x ∈ w.support, x ∈ c.supp := fun x hx ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.sound (w.takeUntil x hx).reachable.symm
    let w' : c.toSimpleGraph.Walk ⟨v, w.start_mem_support |> hsupp v⟩
        ⟨v, w.end_mem_support |> hsupp v⟩ := w.induce c.supp hsupp
    have hw' : w'.IsCycle := by
      have hmap : w'.map (SimpleGraph.Embedding.induce (G := N.activeGraph zSw) c.supp).toHom = w :=
        SimpleGraph.Walk.map_induce w hsupp
      exact SimpleGraph.Walk.IsCycle.of_map (hmap.symm ▸ hw)
    exact (hTree c).isAcyclic w' hw'
  · intro hacyc c
    exact hacyc.isTree_connectedComponent c

/-- Under `IsMcfRadial N zSw`, the fixed-edge subgraph obtained by deleting all switches from
`N.graph` is acyclic. -/
theorem fixedGraph_isAcyclic_of_isMcfRadial (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq V] {zSw : Sym2 V → ℝ} (h : IsMcfRadial N zSw) :
    (N.graph.deleteEdges (N.switches : Set (Sym2 V))).IsAcyclic :=
  ((isMcfRadial_iff_isAcyclic N zSw).mp h).anti (N.deleteEdges_switches_le_activeGraph zSw)

end Radiality

/-! ### Sections 4.2–4.4: Resource, Flow, Block Status, and Leader Constraints -/

section OperationalConstraints

variable {V B : Type*}

/-- Block-level resource balance constraint: net outflow from each base block `ℓ` equals generated
resources minus active consumer demand. -/
def IsResourceBalanced (N : SwitchNetwork V B) [Fintype V] [Fintype N.graph.edgeSet]
    [DecidableEq B] (x : GridDecision V B) : Prop :=
  ∀ ℓ : B, N.blockNetOutflow x.rFlow ℓ =
    ∑ g ∈ N.blockProviders ℓ, x.rGen g - x.zBl ℓ * ∑ m ∈ N.blockConsumers ℓ, N.demand m

/-- Definitional unfolding lemma for `IsResourceBalanced`. -/
theorem isResourceBalanced_def (N : SwitchNetwork V B) [Fintype V] [Fintype N.graph.edgeSet]
    [DecidableEq B] (x : GridDecision V B) :
    IsResourceBalanced N x =
      (∀ ℓ : B, N.blockNetOutflow x.rFlow ℓ =
        ∑ g ∈ N.blockProviders ℓ, x.rGen g - x.zBl ℓ * ∑ m ∈ N.blockConsumers ℓ, N.demand m) :=
  rfl

/-- Characterization of `IsResourceBalanced`. -/
@[simp, grind =]
theorem isResourceBalanced_iff (N : SwitchNetwork V B) [Fintype V] [Fintype N.graph.edgeSet]
    [DecidableEq B] (x : GridDecision V B) :
    IsResourceBalanced N x ↔
      ∀ ℓ : B, N.blockNetOutflow x.rFlow ℓ =
        ∑ g ∈ N.blockProviders ℓ, x.rGen g - x.zBl ℓ * ∑ m ∈ N.blockConsumers ℓ, N.demand m :=
  Iff.rfl

/-- Generation capacity constraint: each provider `g ∈ P_ℓ` generates between
`zBl ℓ * genMin g` and `zBl ℓ * genMax g`. -/
def IsGenCapacityFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) : Prop :=
  ∀ ℓ : B, ∀ g ∈ N.blockProviders ℓ,
    x.zBl ℓ * N.genMin g ≤ x.rGen g ∧ x.rGen g ≤ x.zBl ℓ * N.genMax g

/-- Definitional unfolding lemma for `IsGenCapacityFeasible`. -/
theorem isGenCapacityFeasible_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) :
    IsGenCapacityFeasible N x =
      (∀ ℓ : B, ∀ g ∈ N.blockProviders ℓ,
        x.zBl ℓ * N.genMin g ≤ x.rGen g ∧ x.rGen g ≤ x.zBl ℓ * N.genMax g) :=
  rfl

/-- Characterization of `IsGenCapacityFeasible`. -/
@[simp, grind =]
theorem isGenCapacityFeasible_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) :
    IsGenCapacityFeasible N x ↔
      ∀ ℓ : B, ∀ g ∈ N.blockProviders ℓ,
        x.zBl ℓ * N.genMin g ≤ x.rGen g ∧ x.rGen g ≤ x.zBl ℓ * N.genMax g :=
  Iff.rfl

/-- Equivalent global-provider formulation of `IsGenCapacityFeasible`. -/
theorem isGenCapacityFeasible_iff_providers (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) :
    IsGenCapacityFeasible N x ↔
      ∀ g ∈ N.providers,
        x.zBl (N.blockOf g) * N.genMin g ≤ x.rGen g ∧
          x.rGen g ≤ x.zBl (N.blockOf g) * N.genMax g := by
  simp only [isGenCapacityFeasible_iff, SwitchNetwork.mem_blockProviders_iff,
    SwitchNetwork.mem_providers_iff]
  constructor
  · intro h g hg
    exact h (N.blockOf g) g ⟨rfl, hg⟩
  · rintro h ℓ g ⟨rfl, hg⟩
    exact h g hg

/-- Edge flow capacity constraints: fixed lines obey `|rFlow e| ≤ flowMax e`, and controllable
switches obey `|rFlow e| ≤ zSw e * flowMax e`. -/
def IsFlowLimitFeasible (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (x : GridDecision V B) : Prop :=
  (∀ e ∈ N.fixedEdges, |x.rFlow e| ≤ N.flowMax e) ∧
    (∀ e ∈ N.switches, |x.rFlow e| ≤ x.zSw e * N.flowMax e)

/-- Definitional unfolding lemma for `IsFlowLimitFeasible`. -/
theorem isFlowLimitFeasible_def (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (x : GridDecision V B) :
    IsFlowLimitFeasible N x =
      ((∀ e ∈ N.fixedEdges, |x.rFlow e| ≤ N.flowMax e) ∧
        (∀ e ∈ N.switches, |x.rFlow e| ≤ x.zSw e * N.flowMax e)) :=
  rfl

/-- Characterization of `IsFlowLimitFeasible`. -/
@[simp, grind =]
theorem isFlowLimitFeasible_iff (N : SwitchNetwork V B) [Fintype N.graph.edgeSet] [DecidableEq V]
    (x : GridDecision V B) :
    IsFlowLimitFeasible N x ↔
      (∀ e ∈ N.fixedEdges, |x.rFlow e| ≤ N.flowMax e) ∧
        (∀ e ∈ N.switches, |x.rFlow e| ≤ x.zSw e * N.flowMax e) :=
  Iff.rfl

/-- Block status consistency constraint: closing a switch forces both endpoint base blocks to share
the same activation state. -/
def IsBlockConsistent (N : SwitchNetwork V B) (x : GridDecision V B) : Prop :=
  ∀ e ∈ N.switches, ∀ u ∈ e, ∀ v ∈ e, |x.zBl (N.blockOf u) - x.zBl (N.blockOf v)| ≤ 1 - x.zSw e

/-- Definitional unfolding lemma for `IsBlockConsistent`. -/
theorem isBlockConsistent_def (N : SwitchNetwork V B) (x : GridDecision V B) :
    IsBlockConsistent N x =
      (∀ e ∈ N.switches, ∀ u ∈ e, ∀ v ∈ e,
        |x.zBl (N.blockOf u) - x.zBl (N.blockOf v)| ≤ 1 - x.zSw e) :=
  rfl

/-- Characterization of `IsBlockConsistent`. -/
@[simp, grind =]
theorem isBlockConsistent_iff (N : SwitchNetwork V B) (x : GridDecision V B) :
    IsBlockConsistent N x ↔
      ∀ e ∈ N.switches, ∀ u ∈ e, ∀ v ∈ e,
        |x.zBl (N.blockOf u) - x.zBl (N.blockOf v)| ≤ 1 - x.zSw e :=
  Iff.rfl

/-- Under `IsBlockConsistent N x`, any two vertices reachable in `N.activeGraph x.zSw` have
equal block activation values `x.zBl (N.blockOf _)`. -/
theorem zBl_eq_of_activeGraph_reachable (N : SwitchNetwork V B) [IsSwitchNetwork N]
    {x : GridDecision V B} (hc : IsBlockConsistent N x) {u v : V}
    (hr : (N.activeGraph x.zSw).Reachable u v) :
    x.zBl (N.blockOf u) = x.zBl (N.blockOf v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b d hadj _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨hG, hcond⟩ := (N.activeGraph_adj x.zSw).mp hadj
    rcases hcond with hnot | hz
    · exact congrArg x.zBl (IsSwitchNetwork.fixed_within_block hG hnot)
    · by_cases hsw : s(a, b) ∈ N.switches
      · have hle := hc s(a, b) hsw a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b)
        rw [hz, sub_self] at hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      · exact congrArg x.zBl (IsSwitchNetwork.fixed_within_block hG hsw)

/-- Activation state `z_c^{CC}` of a connected component `c` of `N.activeGraph x.zSw`, evaluated
at a canonical representative vertex of `c`. -/
noncomputable def ccActivation (N : SwitchNetwork V B) (x : GridDecision V B)
    (c : (N.activeGraph x.zSw).ConnectedComponent) : ℝ :=
  x.zBl (N.blockOf c.exists_rep.choose)

/-- Definitional unfolding lemma for `ccActivation`. -/
theorem ccActivation_def (N : SwitchNetwork V B) (x : GridDecision V B)
    (c : (N.activeGraph x.zSw).ConnectedComponent) :
    ccActivation N x c = x.zBl (N.blockOf c.exists_rep.choose) :=
  rfl

/-- Under `IsBlockConsistent N x`, evaluating `ccActivation` at the connected component of `v`
recovers `x.zBl (N.blockOf v)`. -/
theorem ccActivation_mk (N : SwitchNetwork V B) [IsSwitchNetwork N] {x : GridDecision V B}
    (hc : IsBlockConsistent N x) (v : V) :
    ccActivation N x ((N.activeGraph x.zSw).connectedComponentMk v) = x.zBl (N.blockOf v) := by
  rw [ccActivation_def]
  have hr : (N.activeGraph x.zSw).Reachable
      ((N.activeGraph x.zSw).connectedComponentMk v).exists_rep.choose v :=
    SimpleGraph.ConnectedComponent.exact
      ((N.activeGraph x.zSw).connectedComponentMk v).exists_rep.choose_spec
  exact zBl_eq_of_activeGraph_reachable N hc hr

/-- Under `IsBlockConsistent N x`, `ccActivation N x c` agrees with `x.zBl (N.blockOf v)` for any
vertex `v ∈ c.supp`. -/
theorem ccActivation_eq_zBl_of_mem_supp (N : SwitchNetwork V B) [IsSwitchNetwork N]
    {x : GridDecision V B} (hc : IsBlockConsistent N x)
    {c : (N.activeGraph x.zSw).ConnectedComponent} {v : V} (hv : v ∈ c.supp) :
    ccActivation N x c = x.zBl (N.blockOf v) := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
  rw [← hv]
  exact ccActivation_mk N hc v

namespace SwitchNetwork

/-- Finset of resource provider vertices belonging to connected component `c` of
`N.activeGraph zSw`. -/
noncomputable def ccProviders (N : SwitchNetwork V B) [Fintype V] (zSw : Sym2 V → ℝ)
    (c : (N.activeGraph zSw).ConnectedComponent) : Finset V := by
  classical exact N.providers.filter (fun g ↦ g ∈ c.supp)

/-- Definitional unfolding lemma for `SwitchNetwork.ccProviders`. -/
theorem ccProviders_def (N : SwitchNetwork V B) [Fintype V] (zSw : Sym2 V → ℝ)
    (c : (N.activeGraph zSw).ConnectedComponent) [DecidablePred (· ∈ c.supp)] :
    N.ccProviders zSw c = N.providers.filter (fun g ↦ g ∈ c.supp) := by
  classical
  dsimp only [ccProviders]
  exact Finset.filter_congr_decidable ..

/-- Membership characterization for `SwitchNetwork.ccProviders`. -/
@[simp, grind =]
theorem mem_ccProviders_iff (N : SwitchNetwork V B) [Fintype V] {zSw : Sym2 V → ℝ}
    {c : (N.activeGraph zSw).ConnectedComponent} {g : V} :
    g ∈ N.ccProviders zSw c ↔ N.role g = .provider ∧ g ∈ c.supp := by
  classical
  rw [ccProviders_def, Finset.mem_filter, mem_providers_iff]

end SwitchNetwork

/-- Connected-component leader count bounds: every active connected component contains between `1`
and `N.kappa` leaders, and inactive components contain `0`. -/
def IsCCLeaderBounded (N : SwitchNetwork V B) [Fintype V] (x : GridDecision V B) : Prop :=
  ∀ c : (N.activeGraph x.zSw).ConnectedComponent,
    ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ∧
      ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ≤ (N.kappa : ℝ) * ccActivation N x c

/-- Definitional unfolding lemma for `IsCCLeaderBounded`. -/
theorem isCCLeaderBounded_def (N : SwitchNetwork V B) [Fintype V] (x : GridDecision V B) :
    IsCCLeaderBounded N x =
      (∀ c : (N.activeGraph x.zSw).ConnectedComponent,
        ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ∧
          ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ≤ (N.kappa : ℝ) * ccActivation N x c) :=
  rfl

/-- Characterization of `IsCCLeaderBounded`. -/
@[simp, grind =]
theorem isCCLeaderBounded_iff (N : SwitchNetwork V B) [Fintype V] (x : GridDecision V B) :
    IsCCLeaderBounded N x ↔
      ∀ c : (N.activeGraph x.zSw).ConnectedComponent,
        ccActivation N x c ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ∧
          ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g ≤ (N.kappa : ℝ) * ccActivation N x c :=
  Iff.rfl

/-- Block-level leader bounds: isolated active blocks must independently satisfy between `1` and
`N.kappa` leaders. -/
def IsBlockLeaderLimit (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) : Prop :=
  ∀ ℓ : B,
    x.zBl ℓ - ∑ e ∈ N.incidentSwitches ℓ, x.zSw e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
      ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * x.zBl ℓ

/-- Definitional unfolding lemma for `IsBlockLeaderLimit`. -/
theorem isBlockLeaderLimit_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) :
    IsBlockLeaderLimit N x =
      (∀ ℓ : B,
        x.zBl ℓ - ∑ e ∈ N.incidentSwitches ℓ, x.zSw e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * x.zBl ℓ) :=
  rfl

/-- Characterization of `IsBlockLeaderLimit`. -/
@[simp, grind =]
theorem isBlockLeaderLimit_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq B]
    (x : GridDecision V B) :
    IsBlockLeaderLimit N x ↔
      ∀ ℓ : B,
        x.zBl ℓ - ∑ e ∈ N.incidentSwitches ℓ, x.zSw e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * x.zBl ℓ :=
  Iff.rfl

/-- Coloring-based MIP leader formulation with auxiliary switch-coloring indicators `y`, virtual
block flows `xi ∈ [0, 1]`, and switch flows `eta`. -/
def IsColoringLeaderMIP (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) : Prop :=
  (∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
  (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
  (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
  (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
  (∀ ℓ : B, ∀ e ∈ N.switches,
    y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
      ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
  (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
    y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
      y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
  (∀ ℓ : B,
    x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
      ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
  (∀ ℓ : B, ∀ e ∈ N.switches,
    -(x.zSw e * (N.switches.card : ℝ)) ≤ eta ℓ e ∧
      eta ℓ e ≤ x.zSw e * (N.switches.card : ℝ)) ∧
  (∀ ℓ : B,
    (∑ e ∈ N.incidentSwitches ℓ,
      ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
        (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
      ∑ ℓ' ∈ Finset.univ.erase ℓ, xi ℓ ℓ' = (Fintype.card B : ℝ) - 1) ∧
  (∀ ℓ ℓ' : B, ℓ' ≠ ℓ →
    (∑ e ∈ N.incidentSwitches ℓ,
      ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
        (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
      xi ℓ ℓ' = -1) ∧
  (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → ∀ e ∈ N.incidentSwitches ℓ', y ℓ e ≤ 1 - xi ℓ ℓ')

/-- Definitional unfolding lemma for `IsColoringLeaderMIP`. -/
theorem isColoringLeaderMIP_def (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) :
    IsColoringLeaderMIP N x y xi eta =
      ((∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
      (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
      (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
        y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
          y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
      (∀ ℓ : B,
        x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
          ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        -(x.zSw e * (N.switches.card : ℝ)) ≤ eta ℓ e ∧
          eta ℓ e ≤ x.zSw e * (N.switches.card : ℝ)) ∧
      (∀ ℓ : B,
        (∑ e ∈ N.incidentSwitches ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
          ∑ ℓ' ∈ Finset.univ.erase ℓ, xi ℓ ℓ' = (Fintype.card B : ℝ) - 1) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ →
        (∑ e ∈ N.incidentSwitches ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
          xi ℓ ℓ' = -1) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → ∀ e ∈ N.incidentSwitches ℓ', y ℓ e ≤ 1 - xi ℓ ℓ')) :=
  rfl

/-- Characterization of `IsColoringLeaderMIP`. -/
@[simp, grind =]
theorem isColoringLeaderMIP_iff (N : SwitchNetwork V B) [Fintype V] [Fintype B]
    [DecidableEq B] (x : GridDecision V B)
    (y : B → Sym2 V → ℝ) (xi : B → B → ℝ) (eta : B → Sym2 V → ℝ) :
    IsColoringLeaderMIP N x y xi eta ↔
      (∀ ℓ : B, ∀ e ∈ N.switches, Optimization.IsBinary (y ℓ e)) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → 0 ≤ xi ℓ ℓ' ∧ xi ℓ ℓ' ≤ 1) ∧
      (∀ e ∈ N.switches, ∑ ℓ : B, y ℓ e ≤ x.zSw e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches, y ℓ e ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        y ℓ e - (1 - x.zSw e) ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g ∧
          ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * (y ℓ e + (1 - x.zSw e))) ∧
      (∀ ℓ' : B, ∀ e₁ ∈ N.switches, ∀ e₂ ∈ N.switches, e₁ ≠ e₂ →
        y ℓ' e₂ - ((1 - x.zSw e₂) + (1 - x.zSw e₁)) ≤ y ℓ' e₁ ∧
          y ℓ' e₁ ≤ y ℓ' e₂ + ((1 - x.zSw e₂) + (1 - x.zSw e₁))) ∧
      (∀ ℓ : B,
        x.zBl ℓ ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g +
          ∑ e ∈ N.incidentSwitches ℓ, ∑ ℓ' : B, y ℓ' e) ∧
      (∀ ℓ : B, ∀ e ∈ N.switches,
        -(x.zSw e * (N.switches.card : ℝ)) ≤ eta ℓ e ∧
          eta ℓ e ≤ x.zSw e * (N.switches.card : ℝ)) ∧
      (∀ ℓ : B,
        (∑ e ∈ N.incidentSwitches ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ then eta ℓ e else 0))) +
          ∑ ℓ' ∈ Finset.univ.erase ℓ, xi ℓ ℓ' = (Fintype.card B : ℝ) - 1) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ →
        (∑ e ∈ N.incidentSwitches ℓ,
          ((if N.blockOf (N.edgeDir e).1 = ℓ' then eta ℓ e else 0) -
            (if N.blockOf (N.edgeDir e).2 = ℓ' then eta ℓ e else 0))) -
          xi ℓ ℓ' = -1) ∧
      (∀ ℓ ℓ' : B, ℓ' ≠ ℓ → ∀ e ∈ N.incidentSwitches ℓ', y ℓ e ≤ 1 - xi ℓ ℓ') :=
  Iff.rfl

end OperationalConstraints

/-! ### Section 3: Variable Domains, Feasible Regions, and Attainment -/

section FeasibleRegions

variable {V B : Type*}

/-- Variable domain and canonical off-support conditions (`C^5`): binary values on `N.switches`,
`B`, and `N.providers`, and zero values outside `N.switches`, `N.providers`, and
`N.graph.edgeFinset` for `zSw`, `zLdr`, `rGen`, and `rFlow`. -/
def IsBinaryDecision (N : SwitchNetwork V B) [Fintype V]
    [Fintype N.graph.edgeSet] (x : GridDecision V B) : Prop :=
  (∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e)) ∧
  (∀ e ∉ N.switches, x.zSw e = 0) ∧
  (∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ)) ∧
  (∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) ∧
  (∀ g ∉ N.providers, x.zLdr g = 0) ∧
  (∀ g ∉ N.providers, x.rGen g = 0) ∧
  (∀ e ∉ N.graph.edgeFinset, x.rFlow e = 0)

/-- Definitional unfolding lemma for `IsBinaryDecision`. -/
theorem isBinaryDecision_def (N : SwitchNetwork V B) [Fintype V]
    [Fintype N.graph.edgeSet] (x : GridDecision V B) :
    IsBinaryDecision N x =
      ((∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e)) ∧
      (∀ e ∉ N.switches, x.zSw e = 0) ∧
      (∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ)) ∧
      (∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) ∧
      (∀ g ∉ N.providers, x.zLdr g = 0) ∧
      (∀ g ∉ N.providers, x.rGen g = 0) ∧
      (∀ e ∉ N.graph.edgeFinset, x.rFlow e = 0)) :=
  rfl

/-- Characterization of `IsBinaryDecision`. -/
@[simp, grind =]
theorem isBinaryDecision_iff (N : SwitchNetwork V B) [Fintype V]
    [Fintype N.graph.edgeSet] (x : GridDecision V B) :
    IsBinaryDecision N x ↔
      (∀ e ∈ N.switches, Optimization.IsBinary (x.zSw e)) ∧
      (∀ e ∉ N.switches, x.zSw e = 0) ∧
      (∀ ℓ : B, Optimization.IsBinary (x.zBl ℓ)) ∧
      (∀ g ∈ N.providers, Optimization.IsBinary (x.zLdr g)) ∧
      (∀ g ∉ N.providers, x.zLdr g = 0) ∧
      (∀ g ∉ N.providers, x.rGen g = 0) ∧
      (∀ e ∉ N.graph.edgeFinset, x.rFlow e = 0) :=
  Iff.rfl

/-- Under `IsBinaryDecision`, `IsBlockConsistent`, and `IsCCLeaderBounded`, the block-level
leader limit `IsBlockLeaderLimit` holds for every base block. -/
theorem isBlockLeaderLimit_of_isCCLeaderBounded (N : SwitchNetwork V B) [IsSwitchNetwork N]
    [Fintype V] [DecidableEq B] [Fintype N.graph.edgeSet]
    {x : GridDecision V B} (hbin : IsBinaryDecision N x) (hcons : IsBlockConsistent N x)
    (hcc : IsCCLeaderBounded N x) :
    IsBlockLeaderLimit N x := by
  intro ℓ
  obtain ⟨v, hv_block, _⟩ := IsSwitchNetwork.block_connected (N := N) ℓ
  let c := (N.activeGraph x.zSw).connectedComponentMk v
  have hact : ccActivation N x c = x.zBl ℓ := by
    rw [← hv_block]
    exact ccActivation_mk N hcons v
  have hsub : N.blockProviders ℓ ⊆ N.ccProviders x.zSw c := by
    intro g hg
    rw [SwitchNetwork.mem_blockProviders_iff] at hg
    rw [SwitchNetwork.mem_ccProviders_iff]
    refine ⟨hg.2, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound
      ((N.activeGraph_reachable_iff_blockSwitchGraph_reachable x.zSw).mpr
        (by rw [hg.1, hv_block]))
  have hzLdr_nonneg : ∀ g ∈ N.ccProviders x.zSw c, 0 ≤ x.zLdr g := by
    intro g hg
    rw [SwitchNetwork.mem_ccProviders_iff] at hg
    exact (hbin.2.2.2.1 g (N.mem_providers_iff.mpr hg.1)).nonneg
  have hub : ∑ g ∈ N.blockProviders ℓ, x.zLdr g ≤ (N.kappa : ℝ) * x.zBl ℓ := by
    calc
      ∑ g ∈ N.blockProviders ℓ, x.zLdr g
        ≤ ∑ g ∈ N.ccProviders x.zSw c, x.zLdr g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun g hg _ ↦ hzLdr_nonneg g hg
      _ ≤ (N.kappa : ℝ) * ccActivation N x c := (hcc c).2
      _ = (N.kappa : ℝ) * x.zBl ℓ := by rw [hact]
  refine ⟨?_, hub⟩
  by_cases hsum0 : ∑ e ∈ N.incidentSwitches ℓ, x.zSw e = 0
  · have hopen : ∀ e ∈ N.incidentSwitches ℓ, x.zSw e = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum0
      · exact hsum0
      · intro e he
        exact (hbin.1 e (N.mem_incidentSwitches_iff.mp he).1).nonneg
    have hsup : N.ccProviders x.zSw c ⊆ N.blockProviders ℓ := by
      intro g hg
      rw [SwitchNetwork.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff] at hg
      have hr : (N.blockSwitchGraph x.zSw).Reachable ℓ (N.blockOf g) := by
        rw [← hv_block, ← N.activeGraph_reachable_iff_blockSwitchGraph_reachable x.zSw]
        exact (SimpleGraph.ConnectedComponent.exact hg.2).symm
      have hbl_eq : N.blockOf g = ℓ := by
        obtain ⟨w⟩ := hr
        cases w with
        | nil => rfl
        | @cons a b _ hadj _ =>
          exfalso
          obtain ⟨-, u, w', hsw, hz, hu, hw'⟩ := (N.blockSwitchGraph_adj x.zSw).mp hadj
          have hinc : s(u, w') ∈ N.incidentSwitches ℓ := by
            rw [N.mem_incidentSwitches_iff]
            exact ⟨hsw, u, Sym2.mem_mk_left u w', hu⟩
          have hz0 : x.zSw s(u, w') = 0 := hopen s(u, w') hinc
          linarith
      exact N.mem_blockProviders_iff.mpr ⟨hbl_eq, hg.1⟩
    have hpeq : N.ccProviders x.zSw c = N.blockProviders ℓ := Finset.Subset.antisymm hsup hsub
    rw [hsum0, sub_zero, ← hact, ← hpeq]
    exact (hcc c).1
  · have hex : ∃ e ∈ N.incidentSwitches ℓ, x.zSw e ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum0 (Finset.sum_eq_zero hall)
    obtain ⟨e₀, he₀, hz0⟩ := hex
    have hz1 : x.zSw e₀ = 1 :=
      (hbin.1 e₀ (N.mem_incidentSwitches_iff.mp he₀).1).eq_one_of_ne_zero hz0
    have h1_le : 1 ≤ ∑ e ∈ N.incidentSwitches ℓ, x.zSw e := by
      have hle := Finset.single_le_sum (f := x.zSw) (fun e he ↦
        (hbin.1 e (N.mem_incidentSwitches_iff.mp he).1).nonneg) he₀
      linarith
    have hzBl_le : x.zBl ℓ ≤ 1 := (hbin.2.2.1 ℓ).le_one
    have hsum_nonneg : 0 ≤ ∑ g ∈ N.blockProviders ℓ, x.zLdr g := by
      refine Finset.sum_nonneg fun g hg ↦ ?_
      exact (hbin.2.2.2.1 g (N.mem_providers_iff.mpr
        (N.mem_blockProviders_iff.mp hg).2)).nonneg
    linarith

/-- Relaxed feasible region `Ξ_relax`, retaining resource balance, generation capacities,
flow limits, block consistency, block leader limits, domain-specific constraints `C4`, and
binary/support domains `C5`. -/
def IsRelaxedFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
    [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop) (x : GridDecision V B) : Prop :=
  IsResourceBalanced N x ∧ IsGenCapacityFeasible N x ∧ IsFlowLimitFeasible N x ∧
    IsBlockConsistent N x ∧ IsBlockLeaderLimit N x ∧ C4 x ∧ IsBinaryDecision N x

/-- Definitional unfolding lemma for `IsRelaxedFeasible`. -/
theorem isRelaxedFeasible_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
    [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop) (x : GridDecision V B) :
    IsRelaxedFeasible N C4 x =
      (IsResourceBalanced N x ∧ IsGenCapacityFeasible N x ∧ IsFlowLimitFeasible N x ∧
        IsBlockConsistent N x ∧ IsBlockLeaderLimit N x ∧ C4 x ∧ IsBinaryDecision N x) :=
  rfl

/-- Characterization of `IsRelaxedFeasible`. -/
@[simp, grind =]
theorem isRelaxedFeasible_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
    [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop) (x : GridDecision V B) :
    IsRelaxedFeasible N C4 x ↔
      IsResourceBalanced N x ∧ IsGenCapacityFeasible N x ∧ IsFlowLimitFeasible N x ∧
        IsBlockConsistent N x ∧ IsBlockLeaderLimit N x ∧ C4 x ∧ IsBinaryDecision N x :=
  Iff.rfl

/-- Full monolithic feasible region `Ξ`, adjoining MCF radiality and connected-component leader
bounds to `IsRelaxedFeasible`. -/
def IsMonolithicFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V] [DecidableEq B]
    [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop) (x : GridDecision V B) : Prop :=
  IsMcfRadial N x.zSw ∧ IsCCLeaderBounded N x ∧ IsRelaxedFeasible N C4 x

/-- Definitional unfolding lemma for `IsMonolithicFeasible`. -/
theorem isMonolithicFeasible_def (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop)
    (x : GridDecision V B) :
    IsMonolithicFeasible N C4 x =
      (IsMcfRadial N x.zSw ∧ IsCCLeaderBounded N x ∧ IsRelaxedFeasible N C4 x) :=
  rfl

/-- Characterization of `IsMonolithicFeasible`. -/
@[simp, grind =]
theorem isMonolithicFeasible_iff (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] (C4 : GridDecision V B → Prop)
    (x : GridDecision V B) :
    IsMonolithicFeasible N C4 x ↔
      IsMcfRadial N x.zSw ∧ IsCCLeaderBounded N x ∧ IsRelaxedFeasible N C4 x :=
  Iff.rfl

/-- Every monolithic-feasible decision vector is relaxed-feasible. -/
theorem IsMonolithicFeasible.isRelaxedFeasible {N : SwitchNetwork V B} [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] {C4 : GridDecision V B → Prop}
    {x : GridDecision V B} (h : IsMonolithicFeasible N C4 x) :
    IsRelaxedFeasible N C4 x :=
  h.2.2

/-! ### Topology, Compactness, and Attainment on `GridDecision V B` -/

/-- Canonical equivalence identifying `GridDecision V B` with its five coordinate function
spaces. -/
def GridDecision.toProd :
    GridDecision V B ≃ (Sym2 V → ℝ) × (B → ℝ) × (V → ℝ) × (V → ℝ) × (Sym2 V → ℝ) where
  toFun x := (x.zSw, x.zBl, x.zLdr, x.rGen, x.rFlow)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem GridDecision.toProd_apply (x : GridDecision V B) :
    GridDecision.toProd x = (x.zSw, x.zBl, x.zLdr, x.rGen, x.rFlow) :=
  rfl

@[simp]
theorem GridDecision.toProd_symm_apply
    (p : (Sym2 V → ℝ) × (B → ℝ) × (V → ℝ) × (V → ℝ) × (Sym2 V → ℝ)) :
    GridDecision.toProd.symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ :=
  rfl

/-- Product topology on `GridDecision V B` induced by `GridDecision.toProd`. -/
instance instTopologicalSpaceGridDecision : TopologicalSpace (GridDecision V B) :=
  TopologicalSpace.induced GridDecision.toProd inferInstance

/-- Homeomorphism between `GridDecision V B` and the product of its five coordinate function
spaces. -/
def GridDecision.homeomorphProd :
    GridDecision V B ≃ₜ (Sym2 V → ℝ) × (B → ℝ) × (V → ℝ) × (V → ℝ) × (Sym2 V → ℝ) where
  toEquiv := GridDecision.toProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Hausdorff separation for `GridDecision V B`. -/
instance instT2SpaceGridDecision : T2Space (GridDecision V B) :=
  GridDecision.homeomorphProd.isEmbedding.t2Space

/-- Continuity of the switch-indicator projection `GridDecision.zSw`. -/
@[fun_prop]
theorem continuous_zSw : Continuous (GridDecision.zSw : GridDecision V B → Sym2 V → ℝ) := by
  change Continuous (Prod.fst ∘ (GridDecision.toProd : GridDecision V B → _))
  exact continuous_fst.comp continuous_induced_dom

/-- Continuity of the base-block activation projection `GridDecision.zBl`. -/
@[fun_prop]
theorem continuous_zBl : Continuous (GridDecision.zBl : GridDecision V B → B → ℝ) := by
  change Continuous (Prod.fst ∘ Prod.snd ∘ (GridDecision.toProd : GridDecision V B → _))
  exact continuous_fst.comp (continuous_snd.comp continuous_induced_dom)

/-- Continuity of the leader-indicator projection `GridDecision.zLdr`. -/
@[fun_prop]
theorem continuous_zLdr : Continuous (GridDecision.zLdr : GridDecision V B → V → ℝ) := by
  change Continuous
    (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ (GridDecision.toProd : GridDecision V B → _))
  exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_induced_dom))

/-- Continuity of the generation projection `GridDecision.rGen`. -/
@[fun_prop]
theorem continuous_rGen : Continuous (GridDecision.rGen : GridDecision V B → V → ℝ) := by
  change Continuous
    (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ (GridDecision.toProd : GridDecision V B → _))
  exact continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_induced_dom)))

/-- Continuity of the edge-flow projection `GridDecision.rFlow`. -/
@[fun_prop]
theorem continuous_rFlow : Continuous (GridDecision.rFlow : GridDecision V B → Sym2 V → ℝ) := by
  change Continuous
    (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ (GridDecision.toProd : GridDecision V B → _))
  exact continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_induced_dom)))

private lemma isClosed_isBinary_comp {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) : IsClosed {x : α | Optimization.IsBinary (f x)} := by
  have heq : {x : α | Optimization.IsBinary (f x)} = {x : α | f x = 0} ∪ {x : α | f x = 1} := by
    ext x
    simp [Optimization.isBinary_iff]
  rw [heq]
  exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Under a closed domain-specific constraint `C4`, the relaxed feasible set
`{x | IsRelaxedFeasible N C4 x}` is compact in `GridDecision V B`. -/
theorem isCompact_setOf_isRelaxedFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] {C4 : GridDecision V B → Prop}
    (hC4 : IsClosed {x : GridDecision V B | C4 x}) :
    IsCompact {x : GridDecision V B | IsRelaxedFeasible N C4 x} := by
  let K1 : Set (Sym2 V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let K2 : Set (B → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let K3 : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let K4 : Set (V → ℝ) :=
    Set.pi Set.univ fun v ↦ Set.Icc (min 0 (N.genMin v)) (max 0 (N.genMax v))
  let K5 : Set (Sym2 V → ℝ) :=
    Set.pi Set.univ fun e ↦ Set.Icc (-max (N.flowMax e) 0) (max (N.flowMax e) 0)
  have hBox : IsCompact (GridDecision.toProd ⁻¹' (K1 ×ˢ K2 ×ˢ K3 ×ˢ K4 ×ˢ K5)) :=
    (GridDecision.homeomorphProd (V := V) (B := B)).isCompact_preimage.mpr
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
              (isCompact_univ_pi fun _ ↦ isCompact_Icc)))))
  have hsub : {x : GridDecision V B | IsRelaxedFeasible N C4 x} ⊆
      GridDecision.toProd ⁻¹' (K1 ×ˢ K2 ×ˢ K3 ×ˢ K4 ×ˢ K5) := by
    intro x hx
    rcases hx with ⟨_, hgen, hflow, _, _, _, hbin⟩
    rcases hbin with ⟨hzSw_bin, hzSw_zero, hzBl_bin, hzLdr_bin, hzLdr_zero, hrGen_zero,
      hrFlow_zero⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e _
      by_cases he : e ∈ N.switches
      · exact (hzSw_bin e he).mem_Icc
      · simp [hzSw_zero e he]
    · intro ℓ _
      exact (hzBl_bin ℓ).mem_Icc
    · intro v _
      by_cases hv : v ∈ N.providers
      · exact (hzLdr_bin v hv).mem_Icc
      · simp [hzLdr_zero v hv]
    · intro v _
      change x.rGen v ∈ Set.Icc (min 0 (N.genMin v)) (max 0 (N.genMax v))
      by_cases hv : v ∈ N.providers
      · have hprov := (isGenCapacityFeasible_iff_providers N x).mp hgen v hv
        rcases hzBl_bin (N.blockOf v) with h0 | h1
        · simp only [h0, zero_mul] at hprov
          have hveq : x.rGen v = 0 := le_antisymm hprov.2 hprov.1
          rw [hveq]; exact ⟨min_le_left _ _, le_max_left _ _⟩
        · simp only [h1, one_mul] at hprov
          exact ⟨(min_le_right _ _).trans hprov.1, hprov.2.trans (le_max_right _ _)⟩
      · rw [hrGen_zero v hv]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · intro e _
      change x.rFlow e ∈ Set.Icc (-max (N.flowMax e) 0) (max (N.flowMax e) 0)
      by_cases heG : e ∈ N.graph.edgeFinset
      · have habs : |x.rFlow e| ≤ max (N.flowMax e) 0 := by
          by_cases hsw : e ∈ N.switches
          · have hbd := hflow.2 e hsw
            rcases hzSw_bin e hsw with h0 | h1
            · simp only [h0, zero_mul] at hbd; exact hbd.trans (le_max_right _ _)
            · simp only [h1, one_mul] at hbd; exact hbd.trans (le_max_left _ _)
          · exact (hflow.1 e (N.mem_fixedEdges_iff.mpr
              ⟨SimpleGraph.mem_edgeFinset.mp heG, hsw⟩)).trans (le_max_left _ _)
        exact abs_le.mp habs
      · rw [hrFlow_zero e heG]
        exact ⟨neg_nonpos.mpr (le_max_right _ _), le_max_right _ _⟩
  have hclosed : IsClosed {x : GridDecision V B | IsRelaxedFeasible N C4 x} := by
    have hcont_zSw : ∀ e, Continuous (fun x : GridDecision V B ↦ x.zSw e) := fun e ↦ by fun_prop
    have hcont_zBl : ∀ ℓ, Continuous (fun x : GridDecision V B ↦ x.zBl ℓ) := fun ℓ ↦ by fun_prop
    have hcont_zLdr : ∀ v, Continuous (fun x : GridDecision V B ↦ x.zLdr v) := fun v ↦ by fun_prop
    have hcont_rGen : ∀ v, Continuous (fun x : GridDecision V B ↦ x.rGen v) := fun v ↦ by fun_prop
    have hcont_rFlow : ∀ e, Continuous (fun x : GridDecision V B ↦ x.rFlow e) := fun e ↦ by
      fun_prop
    have hc1 : IsClosed {x : GridDecision V B | IsResourceBalanced N x} := by
      simp only [isResourceBalanced_iff, Set.ofPred_forall]
      refine isClosed_iInter fun ℓ ↦ isClosed_eq ?_ ?_
      · simp_rw [N.blockNetOutflow_def]
        refine continuous_finset_sum_real _ _ fun e _ ↦ Continuous.sub ?_ ?_
        · by_cases h1 : N.blockOf (N.edgeDir e).1 = ℓ <;>
            simp [h1, hcont_rFlow e, continuous_const]
        · by_cases h2 : N.blockOf (N.edgeDir e).2 = ℓ <;>
            simp [h2, hcont_rFlow e, continuous_const]
      · refine Continuous.sub (continuous_finset_sum_real _ _ fun g _ ↦ hcont_rGen g) ?_
        exact (hcont_zBl ℓ).mul continuous_const
    have hc2 : IsClosed {x : GridDecision V B | IsGenCapacityFeasible N x} := by
      simp only [isGenCapacityFeasible_iff, Set.ofPred_forall]
      refine isClosed_iInter fun ℓ ↦ isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        (isClosed_le ((hcont_zBl ℓ).mul continuous_const) (hcont_rGen g)).and
          (isClosed_le (hcont_rGen g) ((hcont_zBl ℓ).mul continuous_const))
    have hc3 : IsClosed {x : GridDecision V B | IsFlowLimitFeasible N x} := by
      simp only [isFlowLimitFeasible_iff]
      refine IsClosed.and ?_ ?_
      · simp only [Set.ofPred_forall]
        refine isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_abs.comp (hcont_rFlow e)) continuous_const
      · simp only [Set.ofPred_forall]
        refine isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_abs.comp (hcont_rFlow e)) ((hcont_zSw e).mul continuous_const)
    have hc4 : IsClosed {x : GridDecision V B | IsBlockConsistent N x} := by
      simp only [isBlockConsistent_iff, Set.ofPred_forall]
      refine isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun u ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
          isClosed_le
            (continuous_abs.comp ((hcont_zBl (N.blockOf u)).sub (hcont_zBl (N.blockOf v))))
            (continuous_const.sub (hcont_zSw e))
    have hc5 : IsClosed {x : GridDecision V B | IsBlockLeaderLimit N x} := by
      simp only [isBlockLeaderLimit_iff, Set.ofPred_forall]
      refine isClosed_iInter fun ℓ ↦ ?_
      refine IsClosed.and (isClosed_le ?_ ?_) (isClosed_le ?_ ?_)
      · exact (hcont_zBl ℓ).sub (continuous_finset_sum_real _ _ fun e _ ↦ hcont_zSw e)
      · exact continuous_finset_sum_real _ _ fun g _ ↦ hcont_zLdr g
      · exact continuous_finset_sum_real _ _ fun g _ ↦ hcont_zLdr g
      · exact continuous_const.mul (hcont_zBl ℓ)
    have hc7 : IsClosed {x : GridDecision V B | IsBinaryDecision N x} := by
      simp only [isBinaryDecision_iff]
      refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
        (IsClosed.and ?_ (IsClosed.and ?_ ?_))))) <;>
        simp only [Set.ofPred_forall]
      · exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ isClosed_isBinary_comp _ (hcont_zSw e)
      · exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_zSw e) continuous_const
      · exact isClosed_iInter fun ℓ ↦ isClosed_isBinary_comp _ (hcont_zBl ℓ)
      · exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
          isClosed_isBinary_comp _ (hcont_zLdr g)
      · exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_zLdr g) continuous_const
      · exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_rGen g) continuous_const
      · exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_rFlow e) continuous_const
    simp only [isRelaxedFeasible_iff]
    exact hc1.and (hc2.and (hc3.and (hc4.and (hc5.and (hC4.and hc7)))))
  exact hBox.of_isClosed_subset hclosed hsub

/-- **Weierstrass Attainment on Closed Feasible Subregions**: any nonempty closed subset `Q`
contained in `IsRelaxedFeasible N C4` attains the minimum of any continuous objective `obj`. -/
theorem exists_isMinOn_of_subset_relaxedFeasible (N : SwitchNetwork V B) [Fintype V] [DecidableEq V]
    [DecidableEq B] [Fintype N.graph.edgeSet] {C4 : GridDecision V B → Prop}
    {Q : Set (GridDecision V B)} (hQ_closed : IsClosed Q)
    (hQ_sub : Q ⊆ {x : GridDecision V B | IsRelaxedFeasible N C4 x}) (hQ_ne : Q.Nonempty)
    {obj : GridDecision V B → ℝ} (hobj : Continuous obj) :
    ∃ x ∈ Q, IsMinOn obj Q x := by
  have hQ_sub_true : Q ⊆ {x : GridDecision V B | IsRelaxedFeasible N (fun _ ↦ True) x} := by
    intro x hx
    rcases hQ_sub hx with ⟨h1, h2, h3, h4, h5, _, h7⟩
    exact ⟨h1, h2, h3, h4, h5, trivial, h7⟩
  have hK : IsCompact {x : GridDecision V B | IsRelaxedFeasible N (fun _ ↦ True) x} :=
    isCompact_setOf_isRelaxedFeasible N isClosed_univ
  exact (hK.of_isClosed_subset hQ_closed hQ_sub_true).exists_isMinOn hQ_ne hobj.continuousOn

end FeasibleRegions

/-! ### Non-vacuity and radiality separation witnesses -/

section Witnesses

private def twoBlockNetwork : SwitchNetwork (Fin 2) (Fin 2) where
  graph := ⊤
  switches := {s(0, 1)}
  blockOf u := u
  edgeDir _ := (0, 1)
  role u := if u = 0 then .provider else .consumer
  demand u := if u = 1 then 1 else 0
  genMin _ := 0
  genMax u := if u = 0 then 2 else 0
  flowMax _ := 2
  kappa := 1

private lemma twoBlockNetwork_isSwitchNetwork : IsSwitchNetwork twoBlockNetwork where
  switches_subset := by
    intro e he; simp only [Finset.mem_coe, twoBlockNetwork, Finset.mem_singleton] at he
    subst he; change s(0, 1) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet; simp
  fixed_within_block := fun u v hadj hnot ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact absurd rfl hadj | exact absurd (by simp [twoBlockNetwork, Sym2.eq_swap]) hnot
  block_connected ℓ := ⟨ℓ, rfl, fun v hv ↦ by subst hv; rfl⟩
  edgeDir_mk := fun {e} he ↦ by
    change e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      fin_cases u <;> fin_cases v <;> simp_all [twoBlockNetwork, Sym2.eq_swap]
  genMin_le_genMax u _ := by fin_cases u <;> simp [twoBlockNetwork]
  flowMax_nonneg _ := by simp [twoBlockNetwork]
  one_le_kappa := by simp [twoBlockNetwork]

private instance : IsSwitchNetwork twoBlockNetwork := twoBlockNetwork_isSwitchNetwork

private instance : DecidableRel twoBlockNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

private def twoBlockDecision : GridDecision (Fin 2) (Fin 2) where
  zSw e := if e = s(0, 1) then 1 else 0
  zBl _ := 1
  zLdr v := if v = 0 then 1 else 0
  rGen v := if v = 0 then 1 else 0
  rFlow e := if e = s(0, 1) then 1 else 0

/-- **Positive Non-Vacuity Witness on a 2-Block Network**: there exists a switching network
`(N, IsSwitchNetwork N)` and decision vector `x` satisfying `IsMonolithicFeasible` (with nonzero
flow, generation, and demand), together with `(y, xi, eta)` satisfying `IsColoringLeaderMIP`. -/
theorem exists_isMonolithicFeasible_and_coloringLeaderMIP :
    ∃ (N : SwitchNetwork (Fin 2) (Fin 2)) (_ : Fintype N.graph.edgeSet)
      (x : GridDecision (Fin 2) (Fin 2)),
      IsSwitchNetwork N ∧ IsMonolithicFeasible N (fun _ ↦ True) x ∧
      ∃ (y : Fin 2 → Sym2 (Fin 2) → ℝ) (xi : Fin 2 → Fin 2 → ℝ)
        (eta : Fin 2 → Sym2 (Fin 2) → ℝ),
        IsColoringLeaderMIP N x y xi eta := by
  have hact : twoBlockNetwork.activeGraph twoBlockDecision.zSw = ⊤ := by
    ext u v; rw [twoBlockNetwork.activeGraph_adj]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr ?_⟩⟩
    have he : s(u, v) = s(0, 1) := by
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | simp [Sym2.eq_swap]
    simp [twoBlockDecision, he]
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨0, fun v ↦ by
      fin_cases v
      · exact .refl _
      · exact SimpleGraph.Adj.reachable (by decide)⟩
  have hefin : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by decide
  have hmcf : IsMcfRadial twoBlockNetwork twoBlockDecision.zSw := by
    rw [isMcfRadial_iff_isAcyclic, hact]
    refine SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp ?_
    rw [hconn.cyclomaticNumber_eq, hefin, Finset.card_singleton]; simp
  have hcons : IsBlockConsistent twoBlockNetwork twoBlockDecision := fun e he _ _ _ _ ↦ by
    have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
    subst this; simp [twoBlockDecision]
  have hcc : IsCCLeaderBounded twoBlockNetwork twoBlockDecision := fun c ↦ by
    have hc0 : c = (twoBlockNetwork.activeGraph twoBlockDecision.zSw).connectedComponentMk 0 := by
      obtain ⟨u, rfl⟩ := c.exists_rep
      apply SimpleGraph.ConnectedComponent.sound; rw [hact]; exact hconn.preconnected u 0
    rw [hc0, ccActivation_mk twoBlockNetwork hcons 0]
    have hp : twoBlockNetwork.ccProviders twoBlockDecision.zSw
        ((twoBlockNetwork.activeGraph twoBlockDecision.zSw).connectedComponentMk 0) = {0} := by
      ext g; rw [SwitchNetwork.mem_ccProviders_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      fin_cases g <;> simp [twoBlockNetwork]
    rw [hp]; simp [twoBlockDecision, twoBlockNetwork]
  have hprov0 : twoBlockNetwork.providers = {0} := by
    ext g; rw [twoBlockNetwork.mem_providers_iff]; fin_cases g <;> simp [twoBlockNetwork]
  have hbin : IsBinaryDecision twoBlockNetwork twoBlockDecision := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
      subst this; simp [twoBlockDecision, Optimization.isBinary_iff]
    · intro e he; have : e ≠ s(0, 1) := by simpa [twoBlockNetwork] using he
      simp [twoBlockDecision, this]
    · intro _; simp [twoBlockDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov0, Finset.mem_singleton] at hg; subst hg
      simp [twoBlockDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov0, Finset.mem_singleton] at hg; simp [twoBlockDecision, hg]
    · intro g hg; rw [hprov0, Finset.mem_singleton] at hg; simp [twoBlockDecision, hg]
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      change e ∉ (⊤ : SimpleGraph (Fin 2)).edgeSet at he
      have : e ≠ s(0, 1) := fun h ↦ he (by subst h; simp)
      simp [twoBlockDecision, this]
  have hp0 : twoBlockNetwork.blockProviders 0 = {0} := by
    ext g; fin_cases g <;> simp [twoBlockNetwork]
  have hp1 : twoBlockNetwork.blockProviders 1 = ∅ := by
    ext g; fin_cases g <;> simp [twoBlockNetwork]
  have hres : IsResourceBalanced twoBlockNetwork twoBlockDecision := fun ℓ ↦ by
    rw [twoBlockNetwork.blockNetOutflow_def]
    have hed : twoBlockNetwork.graph.edgeFinset = {s(0, 1)} := hefin
    have hc0 : twoBlockNetwork.blockConsumers 0 = ∅ := by
      ext g; fin_cases g <;> simp [twoBlockNetwork]
    have hc1 : twoBlockNetwork.blockConsumers 1 = {1} := by
      ext g; fin_cases g <;> simp [twoBlockNetwork]
    fin_cases ℓ <;> dsimp
    · rw [hed, Finset.sum_singleton, hp0, hc0]; simp [twoBlockNetwork, twoBlockDecision]
    · rw [hed, Finset.sum_singleton, hp1, hc1]; simp [twoBlockNetwork, twoBlockDecision]
  have hgen : IsGenCapacityFeasible twoBlockNetwork twoBlockDecision := by
    rw [isGenCapacityFeasible_iff_providers]; intro g hg
    rw [hprov0, Finset.mem_singleton] at hg; subst hg; simp [twoBlockDecision, twoBlockNetwork]
  have hflow : IsFlowLimitFeasible twoBlockNetwork twoBlockDecision :=
    ⟨fun e he ↦ by
      rw [twoBlockNetwork.mem_fixedEdges_iff] at he
      have : e ≠ s(0, 1) := by simpa [twoBlockNetwork] using he.2
      simp [twoBlockDecision, twoBlockNetwork, this],
     fun e he ↦ by
      have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
      subst this; simp [twoBlockDecision, twoBlockNetwork]⟩
  refine ⟨twoBlockNetwork, inferInstance, twoBlockDecision, twoBlockNetwork_isSwitchNetwork,
    ⟨hmcf, hcc, hres, hgen, hflow, hcons,
      isBlockLeaderLimit_of_isCCLeaderBounded twoBlockNetwork hbin hcons hcc, trivial, hbin⟩, ?_⟩
  let y : Fin 2 → Sym2 (Fin 2) → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
  let xi : Fin 2 → Fin 2 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 0 else 1
  let eta : Fin 2 → Sym2 (Fin 2) → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
  have hinc : ∀ ℓ : Fin 2, twoBlockNetwork.incidentSwitches ℓ = {s(0, 1)} := fun ℓ ↦ by
    ext e; rw [twoBlockNetwork.mem_incidentSwitches_iff]
    simp only [twoBlockNetwork, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ℓ, ?_, rfl⟩⟩
    subst h; fin_cases ℓ <;> simp
  refine ⟨y, xi, eta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ _; fin_cases ℓ <;> simp [y, Optimization.isBinary_iff]
  · intro ℓ _ _; fin_cases ℓ <;> simp [xi]
  · intro e he; have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
    subst this; simp [y, twoBlockDecision]
  · intro ℓ _ _; fin_cases ℓ <;> simp [y, hp0, hp1, twoBlockDecision]
  · intro ℓ e he; have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
    subst this; fin_cases ℓ <;> simp [y, twoBlockDecision, twoBlockNetwork]
  · intro _ e₁ he₁ e₂ he₂ hne
    have h1 : e₁ = s(0, 1) := by simpa [twoBlockNetwork] using he₁
    have h2 : e₂ = s(0, 1) := by simpa [twoBlockNetwork] using he₂
    exact absurd (h1.trans h2.symm) hne
  · intro ℓ; fin_cases ℓ <;> simp [hp0, hp1, hinc, y, twoBlockDecision]
  · intro ℓ e he; have : e = s(0, 1) := by simpa [twoBlockNetwork] using he
    subst this; fin_cases ℓ <;> simp [eta, twoBlockDecision, twoBlockNetwork]
  · intro ℓ; fin_cases ℓ <;> dsimp <;> rw [hinc, Finset.sum_singleton] <;>
      simp [eta, xi, twoBlockNetwork] <;> norm_num
  · intro ℓ ℓ' hne; fin_cases ℓ <;> fin_cases ℓ' <;> dsimp at hne ⊢ <;>
      first
      | exact absurd rfl hne
      | (rw [hinc, Finset.sum_singleton]; simp [eta, xi, twoBlockNetwork])
  · intro ℓ ℓ' hne e _; fin_cases ℓ <;> fin_cases ℓ' <;> dsimp at hne ⊢ <;>
      first | exact absurd rfl hne | simp [y, xi]

private def triangleSwitchNetwork : SwitchNetwork (Fin 3) (Fin 3) where
  graph := ⊤; switches := (⊤ : SimpleGraph (Fin 3)).edgeFinset; blockOf u := u
  edgeDir e := if e = s(0, 1) then (0, 1) else if e = s(0, 2) then (0, 2) else
    if e = s(1, 2) then (1, 2) else (0, 0)
  role u := if u = 0 then .provider else .intermediary
  demand _ := 0; genMin _ := 0; genMax _ := 0; flowMax _ := 1; kappa := 1

private lemma triangleSwitchNetwork_isSwitchNetwork :
    IsSwitchNetwork triangleSwitchNetwork where
  switches_subset := by simp [triangleSwitchNetwork]
  fixed_within_block := fun _ _ hadj hnot ↦
    absurd (by simpa [triangleSwitchNetwork] using hadj) hnot
  block_connected ℓ := ⟨ℓ, rfl, fun v hv ↦ by subst hv; rfl⟩
  edgeDir_mk := fun {e} he ↦ by
    change e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl he | simp [triangleSwitchNetwork, Sym2.eq_swap]
  genMin_le_genMax _ _ := le_rfl
  flowMax_nonneg _ := by simp [triangleSwitchNetwork]
  one_le_kappa := by simp [triangleSwitchNetwork]

private instance : IsSwitchNetwork triangleSwitchNetwork := triangleSwitchNetwork_isSwitchNetwork

private instance : DecidableRel triangleSwitchNetwork.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj)

private def triangleCycleDecision : GridDecision (Fin 3) (Fin 3) where
  zSw e := if ¬e.IsDiag then 1 else 0; zBl _ := 1
  zLdr v := if v = 0 then 1 else 0; rGen _ := 0; rFlow _ := 0

/-- **Negative Separation Witness on `Fin 3` ($K_3$)**: closing all three switches on $K_3$
satisfies `IsRelaxedFeasible`, yet violates `IsMcfRadial` (and hence `IsMonolithicFeasible`). -/
theorem exists_isRelaxedFeasible_not_isMcfRadial_triangle :
    ∃ (N : SwitchNetwork (Fin 3) (Fin 3)) (_ : Fintype N.graph.edgeSet)
      (x : GridDecision (Fin 3) (Fin 3)),
      IsSwitchNetwork N ∧ IsRelaxedFeasible N (fun _ ↦ True) x ∧ ¬ IsMcfRadial N x.zSw := by
  have hact : triangleSwitchNetwork.activeGraph triangleCycleDecision.zSw = ⊤ := by
    ext u v; rw [triangleSwitchNetwork.activeGraph_adj]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr (by simp [triangleCycleDecision, h.ne])⟩⟩
  have hnot_mcf : ¬ IsMcfRadial triangleSwitchNetwork triangleCycleDecision.zSw := by
    rw [isMcfRadial_iff_isAcyclic, hact]; exact SimpleGraph.not_isAcyclic_top_fin_three
  have hres : IsResourceBalanced triangleSwitchNetwork triangleCycleDecision := fun ℓ ↦ by
    rw [triangleSwitchNetwork.blockNetOutflow_def]
    simp [triangleSwitchNetwork, triangleCycleDecision]
  have hgen : IsGenCapacityFeasible triangleSwitchNetwork triangleCycleDecision := fun _ _ _ ↦ by
    simp [triangleSwitchNetwork, triangleCycleDecision]
  have hflow : IsFlowLimitFeasible triangleSwitchNetwork triangleCycleDecision :=
    ⟨fun _ _ ↦ by simp [triangleSwitchNetwork, triangleCycleDecision],
     fun e he ↦ by
       have hnd : ¬e.IsDiag := by simpa [triangleSwitchNetwork] using he
       simp [triangleSwitchNetwork, triangleCycleDecision, hnd]⟩
  have hcons : IsBlockConsistent triangleSwitchNetwork triangleCycleDecision :=
    fun e he _ _ _ _ ↦ by
      have hnd : ¬e.IsDiag := by simpa [triangleSwitchNetwork] using he
      simp [triangleCycleDecision, hnd]
  have hprov0 : triangleSwitchNetwork.providers = {0} := by
    ext g; rw [triangleSwitchNetwork.mem_providers_iff]
    fin_cases g <;> simp [triangleSwitchNetwork]
  have hbl : IsBlockLeaderLimit triangleSwitchNetwork triangleCycleDecision := fun ℓ ↦ by
    have h1_le : 1 ≤ ∑ e ∈ triangleSwitchNetwork.incidentSwitches ℓ,
        triangleCycleDecision.zSw e := by
      have hne : ℓ ≠ ℓ + 1 := by fin_cases ℓ <;> decide
      have he_mem : s(ℓ, ℓ + 1) ∈ triangleSwitchNetwork.incidentSwitches ℓ := by
        rw [triangleSwitchNetwork.mem_incidentSwitches_iff]
        exact ⟨by simp [triangleSwitchNetwork, hne], ℓ, Sym2.mem_mk_left ℓ _, rfl⟩
      have hle := Finset.single_le_sum (f := triangleCycleDecision.zSw) (fun e _ ↦ by
        by_cases hd : e.IsDiag <;> simp [triangleCycleDecision, hd]) he_mem
      have h1 : triangleCycleDecision.zSw s(ℓ, ℓ + 1) = 1 := by simp [triangleCycleDecision, hne]
      linarith
    have hsum_le : ∑ g ∈ triangleSwitchNetwork.blockProviders ℓ,
        triangleCycleDecision.zLdr g ≤ 1 := by
      have hp_sub : triangleSwitchNetwork.blockProviders ℓ ⊆ {0} := fun g hg ↦ by
        rw [triangleSwitchNetwork.mem_blockProviders_iff] at hg
        fin_cases g <;> simp_all [triangleSwitchNetwork]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hp_sub fun g _ _ ↦ by
        by_cases hg0 : g = 0 <;> simp [triangleCycleDecision, hg0]).trans (by
          simp [triangleCycleDecision])
    have hsum_nonneg : 0 ≤ ∑ g ∈ triangleSwitchNetwork.blockProviders ℓ,
        triangleCycleDecision.zLdr g := Finset.sum_nonneg fun g _ ↦ by
      by_cases hg0 : g = 0 <;> simp [triangleCycleDecision, hg0]
    simp only [triangleCycleDecision, triangleSwitchNetwork, Nat.cast_one, one_mul] at *
    exact ⟨by linarith, hsum_le⟩
  have hbin : IsBinaryDecision triangleSwitchNetwork triangleCycleDecision := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; have hnd : ¬e.IsDiag := by simpa [triangleSwitchNetwork] using he
      simp [triangleCycleDecision, hnd, Optimization.isBinary_iff]
    · intro e he; have hd : e.IsDiag := by simpa [triangleSwitchNetwork] using he
      simp [triangleCycleDecision, hd]
    · intro _; simp [triangleCycleDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov0, Finset.mem_singleton] at hg; subst hg
      simp [triangleCycleDecision, Optimization.isBinary_iff]
    · intro g hg; rw [hprov0, Finset.mem_singleton] at hg; simp [triangleCycleDecision, hg]
    · intro _ _; simp [triangleCycleDecision]
    · intro _ _; simp [triangleCycleDecision]
  exact ⟨triangleSwitchNetwork, inferInstance, triangleCycleDecision,
    triangleSwitchNetwork_isSwitchNetwork,
    ⟨hres, hgen, hflow, hcons, hbl, trivial, hbin⟩, hnot_mcf⟩

end Witnesses

end Papers.arxiv_2604_27180
