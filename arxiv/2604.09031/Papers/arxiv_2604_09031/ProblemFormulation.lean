module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Donkiewicz, "Adaptive Subproblem
   Selection in Benders Decomposition for Survivable Network Design Problems", arXiv:2604.09031,
   https://arxiv.org/abs/2604.09031, DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Option

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Survivable Network Design Problem Formulation

This module formalizes the network infrastructure, instance specification, and compact
two-stage integer programming formulation for the Survivable Network Design Problem (SNDP)
with edge failure scenarios under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_09031.edgeDarts`, `sum_dart_eq_sum_edge_darts`, `card_darts_on_edge_eq_two`:
  partition of directed darts `G.Dart` by undirected edge `G.edgeSet` and two-dart fiber count.
- `Papers.arxiv_2604_09031.outflow`, `inflow`, `edgeFlow`, `sum_outflow_sub_inflow_eq_zero`:
  directed vertex outflow/inflow, undirected edge flow, and global flow telescoping identity.
- `Papers.arxiv_2604_09031.SNDPInstance`: undirected graph, modular edge capacities and costs,
  point-to-point positive demands, and failure scenarios.
- `Papers.arxiv_2604_09031.SNDPInstance.netDemand`, `failedWithBase`, `installedCap`,
  `singleEdgeFailed`, `card_option_edgeSet`: demand balance vector, augmented base scenario `S₀`,
  installed edge capacity, and single-edge failure (`N-1`) scenarios.
- `Papers.arxiv_2604_09031.SNDPInstance.compactObj`, `IsScenarioFlowFeasible`,
  `IsCompactFeasible`, `IsCompactOptimal`: compact SNDP objective and feasibility/optimality.
- `Papers.arxiv_2604_09031.exists_demand_sum_le_cut_capacity_of_isScenarioFlowFeasible`:
  cut-set capacity lower bound derived from scenario flow conservation.
- `Papers.arxiv_2604_09031.triangleSNDP`, `y_one`, `isCompactFeasible_y_one`,
  `isCompactOptimal_y_one`, `y_nonSurvivable`, `not_isCompactFeasible_y_nonSurvivable`:
  complete three-vertex triangle witness establishing satisfiability, optimality, and separation
  between base-scenario and survivable feasibility.

## Source correspondence

Formalizes Section 3 and Subsection 3.1 (`sec:problem`, Eqs. `eq:compact_obj`--`eq:vars_f`) of
`sections/3-problem-formulation.tex` in `arXiv:2604.09031`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09031

open Finset SimpleGraph

section NetworkInfrastructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of the two directed darts of `G` lying over an undirected edge `e`. -/
def edgeDarts (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) : Finset G.Dart :=
  Finset.univ.filter fun a : G.Dart ↦ a.edge = e.1

/-- Definitional unfolding of `edgeDarts`. -/
theorem edgeDarts_def (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    edgeDarts G e = Finset.univ.filter fun a : G.Dart ↦ a.edge = e.1 :=
  rfl

@[simp, grind =]
theorem mem_edgeDarts (G : SimpleGraph V) [DecidableRel G.Adj] {e : G.edgeSet} {a : G.Dart} :
    a ∈ edgeDarts G e ↔ a.edge = e.1 := by
  simp [edgeDarts]

/-- Any dart lying over `e` determines `edgeDarts G e` as the two-element set `{a, a.symm}`. -/
theorem edgeDarts_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj] {e : G.edgeSet}
    {a : G.Dart} (h : a.edge = e.1) : edgeDarts G e = {a, a.symm} := by
  rw [edgeDarts_def, ← h]
  exact SimpleGraph.Dart.edge_fiber a

/-- Each undirected edge of `G` corresponds to exactly two directed darts in `edgeDarts G e`. -/
theorem card_edgeDarts (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    (edgeDarts G e).card = 2 := by
  rw [edgeDarts_def]
  exact G.dart_edge_fiber_card e.1 e.2

/-- Each undirected edge `e : G.edgeSet` has exactly two directed darts `a : G.Dart` with
`a.edge = e.1`. -/
theorem card_darts_on_edge_eq_two (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    (Finset.univ.filter fun a : G.Dart ↦ a.edge = e.1).card = 2 :=
  G.dart_edge_fiber_card e.1 e.2

/-- Partition a sum over all directed darts `G.Dart` fiberwise by their underlying edge in
`G.edgeSet`. -/
theorem sum_dart_eq_sum_edge_darts {M : Type*} [AddCommMonoid M] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : G.Dart → M) :
    ∑ a : G.Dart, g a = ∑ e : G.edgeSet, ∑ a ∈ edgeDarts G e, g a := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset G.Dart)
    (fun a : G.Dart ↦ (⟨a.edge, a.edge_mem⟩ : G.edgeSet)) g]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp [edgeDarts, Subtype.ext_iff]

/-- Total flow leaving vertex `v` along all outgoing darts `a : G.Dart` with `a.fst = v`. -/
def outflow (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (v : V) : ℝ :=
  ∑ a : G.Dart with a.fst = v, f a

/-- Definitional unfolding of `outflow`. -/
theorem outflow_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (v : V) :
    outflow G f v = ∑ a : G.Dart with a.fst = v, f a :=
  rfl

/-- Total flow entering vertex `v` along all incoming darts `a : G.Dart` with `a.snd = v`. -/
def inflow (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (v : V) : ℝ :=
  ∑ a : G.Dart with a.snd = v, f a

/-- Definitional unfolding of `inflow`. -/
theorem inflow_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (v : V) :
    inflow G f v = ∑ a : G.Dart with a.snd = v, f a :=
  rfl

/-- Total flow carried by the two directed darts corresponding to undirected edge `e`. -/
def edgeFlow (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (e : G.edgeSet) : ℝ :=
  ∑ a : G.Dart with a.edge = e.1, f a

/-- Definitional unfolding of `edgeFlow`. -/
theorem edgeFlow_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) (e : G.edgeSet) :
    edgeFlow G f e = ∑ a : G.Dart with a.edge = e.1, f a :=
  rfl

/-- Express `edgeFlow G f e` as a sum over `edgeDarts G e`. -/
theorem edgeFlow_eq_sum_edgeDarts (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.Dart → ℝ) (e : G.edgeSet) :
    edgeFlow G f e = ∑ a ∈ edgeDarts G e, f a :=
  rfl

/-- Express `edgeFlow G f e` as the sum of flow on a dart `a` over `e` and its reversal `a.symm`. -/
theorem edgeFlow_eq_add_symm (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ)
    {e : G.edgeSet} {a : G.Dart} (h : a.edge = e.1) :
    edgeFlow G f e = f a + f a.symm := by
  rw [edgeFlow_eq_sum_edgeDarts, edgeDarts_eq_pair G h, Finset.sum_pair a.symm_ne.symm]

/-- Summing `outflow` over all vertices equals the total flow over all darts. -/
theorem sum_outflow_eq_sum_dart (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) :
    ∑ v : V, outflow G f v = ∑ a : G.Dart, f a := by
  simpa only [outflow_def] using
    Finset.sum_fiberwise (Finset.univ : Finset G.Dart) (fun a : G.Dart ↦ a.fst) f

/-- Summing `inflow` over all vertices equals the total flow over all darts. -/
theorem sum_inflow_eq_sum_dart (G : SimpleGraph V) [DecidableRel G.Adj] (f : G.Dart → ℝ) :
    ∑ v : V, inflow G f v = ∑ a : G.Dart, f a := by
  simpa only [inflow_def] using
    Finset.sum_fiberwise (Finset.univ : Finset G.Dart) (fun a : G.Dart ↦ a.snd) f

/-- Net outflow minus inflow summed over a vertex subset `U` telescopes to the net cut flow
leaving `U` minus the net cut flow entering `U`. -/
theorem sum_outflow_sub_inflow_finset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.Dart → ℝ) (U : Finset V) :
    ∑ v ∈ U, (outflow G f v - inflow G f v) =
      (∑ a : G.Dart with a.fst ∈ U ∧ a.snd ∉ U, f a) -
        (∑ a : G.Dart with a.fst ∉ U ∧ a.snd ∈ U, f a) := by
  have hout : ∑ v ∈ U, outflow G f v = ∑ a : G.Dart with a.fst ∈ U, f a := by
    simp only [outflow_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.fst ∈ U <;> simp [ha]
  have hin : ∑ v ∈ U, inflow G f v = ∑ a : G.Dart with a.snd ∈ U, f a := by
    simp only [inflow_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.snd ∈ U <;> simp [ha]
  have hout_split : (∑ a : G.Dart with a.fst ∈ U, f a) =
      (∑ a : G.Dart with a.fst ∈ U ∧ a.snd ∈ U, f a) +
        (∑ a : G.Dart with a.fst ∈ U ∧ a.snd ∉ U, f a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun a : G.Dart ↦ a.fst ∈ U)
      (fun a : G.Dart ↦ a.snd ∈ U)]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl)
      (Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl)
  have hin_split : (∑ a : G.Dart with a.snd ∈ U, f a) =
      (∑ a : G.Dart with a.fst ∈ U ∧ a.snd ∈ U, f a) +
        (∑ a : G.Dart with a.fst ∉ U ∧ a.snd ∈ U, f a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun a : G.Dart ↦ a.snd ∈ U)
      (fun a : G.Dart ↦ a.fst ∈ U)]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr (by ext a; simp [and_comm]) fun _ _ ↦ rfl)
      (Finset.sum_congr (by ext a; simp [and_comm]) fun _ _ ↦ rfl)
  rw [Finset.sum_sub_distrib, hout, hin, hout_split, hin_split]
  ring

/-- Global flow-conservation telescoping identity: summing outflow minus inflow over all
vertices equals zero for any arc flow `f : G.Dart → ℝ`. -/
theorem sum_outflow_sub_inflow_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.Dart → ℝ) :
    ∑ v : V, (outflow G f v - inflow G f v) = 0 := by
  rw [Finset.sum_sub_distrib, sum_outflow_eq_sum_dart, sum_inflow_eq_sum_dart, sub_self]

end NetworkInfrastructure

section SNDPDefinition

/-- An instance of the Survivable Network Design Problem (SNDP) with modular edge capacities,
installation costs, point-to-point demands, and edge failure scenarios. -/
structure SNDPInstance (V D S : Type*) (M : Sym2 V → Type*)
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)] where
  /-- Undirected network topology `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Capacity `u_{e,m}` provided by one module of type `m` on edge `e`. -/
  cap : ∀ e : graph.edgeSet, M e.1 → ℝ
  /-- Installation cost `c_{e,m}` of one module of type `m` on edge `e`. -/
  cost : ∀ e : graph.edgeSet, M e.1 → ℝ
  /-- Origin (source) vertex `o_d` of demand `d`. -/
  orig : D → V
  /-- Destination vertex `t_d` of demand `d`. -/
  dest : D → V
  /-- Positive demand value `b_d` for demand `d`. -/
  demand : D → ℝ
  /-- Set of failed edges `F_s ⊆ E` under failure scenario `s`. -/
  failed : S → Finset graph.edgeSet
  /-- Every module type provides strictly positive capacity. -/
  cap_pos : ∀ e m, 0 < cap e m
  /-- Every module type has nonnegative installation cost. -/
  cost_nonneg : ∀ e m, 0 ≤ cost e m
  /-- Every demand value is strictly positive. -/
  demand_pos : ∀ d, 0 < demand d
  /-- Each demand has distinct origin and destination vertices. -/
  orig_ne_dest : ∀ d, orig d ≠ dest d

namespace SNDPInstance

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- Vertex net demand `b_{d,v}` equal to `b_d` at `o_d`, `-b_d` at `t_d`, and `0` elsewhere. -/
def netDemand (inst : SNDPInstance V D S M) (d : D) (v : V) : ℝ :=
  if v = inst.orig d then inst.demand d
  else if v = inst.dest d then -inst.demand d
  else 0

/-- Definitional unfolding of `netDemand`. -/
theorem netDemand_def (inst : SNDPInstance V D S M) (d : D) (v : V) :
    inst.netDemand d v =
      if v = inst.orig d then inst.demand d
      else if v = inst.dest d then -inst.demand d
      else 0 :=
  rfl

@[simp, grind =]
theorem netDemand_orig (inst : SNDPInstance V D S M) (d : D) :
    inst.netDemand d (inst.orig d) = inst.demand d := by
  simp [netDemand]

@[simp, grind =]
theorem netDemand_dest (inst : SNDPInstance V D S M) (d : D) :
    inst.netDemand d (inst.dest d) = -inst.demand d := by
  simp [netDemand, (inst.orig_ne_dest d).symm]

/-- Value of `netDemand` at any vertex distinct from both origin and destination. -/
theorem netDemand_of_ne (inst : SNDPInstance V D S M) (d : D) {v : V}
    (ho : v ≠ inst.orig d) (ht : v ≠ inst.dest d) : inst.netDemand d v = 0 := by
  simp [netDemand, ho, ht]

/-- For every demand `d`, the net demands sum to zero over all vertices. -/
theorem sum_netDemand_eq_zero (inst : SNDPInstance V D S M) (d : D) :
    ∑ v : V, inst.netDemand d v = 0 := by
  have hsplit : ∑ v : V, inst.netDemand d v =
      inst.netDemand d (inst.orig d) +
        ∑ v ∈ Finset.univ.erase (inst.orig d), inst.netDemand d v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ inst.netDemand d v) (Finset.mem_univ _)).symm
  have hmem : inst.dest d ∈ Finset.univ.erase (inst.orig d) :=
    Finset.mem_erase.mpr ⟨(inst.orig_ne_dest d).symm, Finset.mem_univ _⟩
  have hsplit2 : ∑ v ∈ Finset.univ.erase (inst.orig d), inst.netDemand d v =
      inst.netDemand d (inst.dest d) +
        ∑ v ∈ (Finset.univ.erase (inst.orig d)).erase (inst.dest d), inst.netDemand d v :=
    (Finset.add_sum_erase _ (fun v ↦ inst.netDemand d v) hmem).symm
  have hrest : ∑ v ∈ (Finset.univ.erase (inst.orig d)).erase (inst.dest d),
      inst.netDemand d v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    exact inst.netDemand_of_ne d hv.2.1 hv.1
  rw [hsplit, hsplit2, hrest, netDemand_orig, netDemand_dest]
  ring

/-- Augmented failure map over `Option S` representing `S₀ = {s₀} ∪ S`, where `none` is the
base scenario with no failed edges and `some s` has failed edge set `inst.failed s`. -/
def failedWithBase (inst : SNDPInstance V D S M) (s : Option S) :
    Finset inst.graph.edgeSet :=
  Option.elim s ∅ inst.failed

/-- Definitional unfolding of `failedWithBase`. -/
theorem failedWithBase_def (inst : SNDPInstance V D S M) (s : Option S) :
    inst.failedWithBase s = Option.elim s ∅ inst.failed :=
  rfl

@[simp]
theorem failedWithBase_none (inst : SNDPInstance V D S M) :
    inst.failedWithBase none = ∅ :=
  rfl

@[simp]
theorem failedWithBase_some (inst : SNDPInstance V D S M) (s : S) :
    inst.failedWithBase (some s) = inst.failed s :=
  rfl

/-- Total installed capacity `∑ m, u_{e,m} * y_{e,m}` on edge `e` under integer module
installation vector `y`. -/
def installedCap (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) : ℝ :=
  ∑ m : M e.1, inst.cap e m * (y e m : ℝ)

/-- Definitional unfolding of `installedCap`. -/
theorem installedCap_def (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.installedCap y = fun e ↦ ∑ m : M e.1, inst.cap e m * (y e m : ℝ) :=
  rfl

@[simp]
theorem installedCap_apply (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) :
    inst.installedCap y e = ∑ m : M e.1, inst.cap e m * (y e m : ℝ) :=
  rfl

/-- Installed capacity on every edge is nonnegative. -/
theorem installedCap_nonneg (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) :
    0 ≤ inst.installedCap y e := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (le_of_lt (inst.cap_pos e m)) (Nat.cast_nonneg _)

end SNDPInstance

/-- The single-edge failure set `{e}` for an edge `e` in `G`. -/
def singleEdgeFailed {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : Finset G.edgeSet :=
  {e}

/-- Definitional unfolding of `singleEdgeFailed`. -/
theorem singleEdgeFailed_def {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    singleEdgeFailed G e = {e} :=
  rfl

@[simp]
theorem mem_singleEdgeFailed {V : Type*} (G : SimpleGraph V) (e e' : G.edgeSet) :
    e' ∈ singleEdgeFailed G e ↔ e' = e :=
  Finset.mem_singleton

/-- When `S = G.edgeSet`, the augmented scenario set `S₀ = Option G.edgeSet` has cardinality
`|E| + 1`. -/
theorem card_option_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Option G.edgeSet) = Fintype.card G.edgeSet + 1 :=
  Fintype.card_option

end SNDPDefinition

section CompactFormulation

namespace SNDPInstance

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- First-stage installation cost objective `∑ e, ∑ m, c_{e,m} * y_{e,m}` of the compact
SNDP formulation. -/
def compactObj (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : ℝ :=
  ∑ e : inst.graph.edgeSet, ∑ m : M e.1, inst.cost e m * (y e m : ℝ)

/-- Definitional unfolding of `compactObj`. -/
theorem compactObj_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.compactObj y = ∑ e : inst.graph.edgeSet, ∑ m : M e.1, inst.cost e m * (y e m : ℝ) :=
  rfl

/-- The compact formulation objective value is always nonnegative. -/
theorem compactObj_nonneg (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    0 ≤ inst.compactObj y := by
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (inst.cost_nonneg e m) (Nat.cast_nonneg _)

/-- Scenario flow feasibility predicate for a failure edge set `F`, capacity installation vector
`y`, and multicommodity arc flow `f`, encoding flow conservation, surviving-edge capacity limits,
zero flow on failed edges, and arc flow nonnegativity. -/
structure IsScenarioFlowFeasible (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (f : D → inst.graph.Dart → ℝ) : Prop where
  /-- Multicommodity flow conservation at every demand and vertex. -/
  flow_cons : ∀ d v, outflow inst.graph (f d) v - inflow inst.graph (f d) v = inst.netDemand d v
  /-- Aggregate edge flow respects installed capacity on every surviving edge `e ∉ F`. -/
  cap_le : ∀ e ∉ F, (∑ d : D, edgeFlow inst.graph (f d) e) ≤ inst.installedCap y e
  /-- Flow vanishes on both directed darts of every failed edge `e ∈ F`. -/
  failed_zero : ∀ d, ∀ e ∈ F, ∀ a : inst.graph.Dart, a.edge = e.1 → f d a = 0
  /-- Every commodity arc flow is nonnegative. -/
  nonneg : ∀ d a, 0 ≤ f d a

/-- Characterization of `IsScenarioFlowFeasible` as a conjunction of its four constraints. -/
theorem isScenarioFlowFeasible_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (F : Finset inst.graph.edgeSet) (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (f : D → inst.graph.Dart → ℝ) :
    inst.IsScenarioFlowFeasible F y f ↔
      (∀ d v, outflow inst.graph (f d) v - inflow inst.graph (f d) v = inst.netDemand d v) ∧
      (∀ e ∉ F, (∑ d : D, edgeFlow inst.graph (f d) e) ≤ inst.installedCap y e) ∧
      (∀ d, ∀ e ∈ F, ∀ a : inst.graph.Dart, a.edge = e.1 → f d a = 0) ∧
      (∀ d a, 0 ≤ f d a) :=
  ⟨fun h ↦ ⟨h.flow_cons, h.cap_le, h.failed_zero, h.nonneg⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Compact feasibility of a first-stage capacity vector `y`: there exists a valid routing flow
for the base scenario `none` and every failure scenario `some s`. -/
def IsCompactFeasible (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  ∀ s : Option S, ∃ f, inst.IsScenarioFlowFeasible (inst.failedWithBase s) y f

/-- Definitional unfolding of `IsCompactFeasible`. -/
theorem isCompactFeasible_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactFeasible y =
      ∀ s : Option S, ∃ f, inst.IsScenarioFlowFeasible (inst.failedWithBase s) y f :=
  rfl

/-- Equivalent characterization of `IsCompactFeasible` as a `Prop` iff. -/
theorem isCompactFeasible_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactFeasible y ↔
      ∀ s : Option S, ∃ f, inst.IsScenarioFlowFeasible (inst.failedWithBase s) y f :=
  Iff.rfl

/-- Equivalence between per-scenario feasibility `IsCompactFeasible` and existence of a joint
second-stage flow family `f : Option S → D → inst.graph.Dart → ℝ`. -/
theorem isCompactFeasible_iff_exists_flow_family (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactFeasible y ↔
      ∃ f : Option S → D → inst.graph.Dart → ℝ,
        ∀ s : Option S, inst.IsScenarioFlowFeasible (inst.failedWithBase s) y (f s) :=
  Classical.skolem

/-- Optimality in the compact SNDP formulation: `y` is compact feasible and minimizes
`compactObj` among all compact-feasible capacity installation vectors. -/
def IsCompactOptimal (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) : Prop :=
  inst.IsCompactFeasible y ∧
    ∀ y', inst.IsCompactFeasible y' → inst.compactObj y ≤ inst.compactObj y'

/-- Definitional unfolding of `IsCompactOptimal`. -/
theorem isCompactOptimal_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactOptimal y =
      (inst.IsCompactFeasible y ∧
        ∀ y', inst.IsCompactFeasible y' → inst.compactObj y ≤ inst.compactObj y') :=
  rfl

/-- Equivalent characterization of `IsCompactOptimal`. -/
theorem isCompactOptimal_iff (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    inst.IsCompactOptimal y ↔
      inst.IsCompactFeasible y ∧
        ∀ y', inst.IsCompactFeasible y' → inst.compactObj y ≤ inst.compactObj y' :=
  Iff.rfl

end SNDPInstance

/-- The undirected edges of `G` crossing the vertex cut `(U, Uᶜ)`. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet ↦ ∃ a : G.Dart, a.edge = e.1 ∧ a.fst ∈ U ∧ a.snd ∉ U

/-- Definitional unfolding of `cutEdges`. -/
theorem cutEdges_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    cutEdges G U =
      Finset.univ.filter fun e : G.edgeSet ↦ ∃ a : G.Dart, a.edge = e.1 ∧ a.fst ∈ U ∧ a.snd ∉ U :=
  rfl

@[simp, grind =]
theorem mem_cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {e : G.edgeSet} :
    e ∈ cutEdges G U ↔ ∃ a : G.Dart, a.edge = e.1 ∧ a.fst ∈ U ∧ a.snd ∉ U := by
  simp [cutEdges]

/-- Cut-set capacity lower bound: for any scenario flow-feasible pair `(y, f)` under failure set
`F` and any vertex subset `U`, the total demand originating in `U` and terminating outside `U`
cannot exceed the total installed capacity on surviving edges in `cutEdges inst.graph U \ F`. -/
theorem exists_demand_sum_le_cut_capacity_of_isScenarioFlowFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {F : Finset inst.graph.edgeSet} {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    {f : D → inst.graph.Dart → ℝ}
    (hf : inst.IsScenarioFlowFeasible F y f) (U : Finset V) :
    (∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d) ≤
      ∑ e ∈ cutEdges inst.graph U \ F, inst.installedCap y e := by
  let K : Finset D := Finset.univ.filter fun d ↦ inst.orig d ∈ U ∧ inst.dest d ∉ U
  have hdem : ∀ d ∈ K, inst.demand d = ∑ v ∈ U, inst.netDemand d v := by
    intro d hd
    obtain ⟨ho, ht⟩ := (Finset.mem_filter.mp hd).2
    have hsplit : ∑ v ∈ U, inst.netDemand d v =
        inst.netDemand d (inst.orig d) + ∑ v ∈ U.erase (inst.orig d), inst.netDemand d v :=
      (Finset.add_sum_erase U (fun v ↦ inst.netDemand d v) ho).symm
    have hzero : ∑ v ∈ U.erase (inst.orig d), inst.netDemand d v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_erase] at hv
      exact inst.netDemand_of_ne d hv.1 fun heq ↦ ht (heq ▸ hv.2)
    rw [hsplit, hzero, add_zero, inst.netDemand_orig]
  have hcut_d : ∀ d : D,
      (∑ v ∈ U, inst.netDemand d v) ≤
        ∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a := by
    intro d
    have hcons : ∑ v ∈ U, inst.netDemand d v =
        ∑ v ∈ U, (outflow inst.graph (f d) v - inflow inst.graph (f d) v) :=
      Finset.sum_congr rfl fun v _ ↦ (hf.flow_cons d v).symm
    rw [hcons, sum_outflow_sub_inflow_finset]
    have hin_nonneg : 0 ≤ ∑ a : inst.graph.Dart with a.fst ∉ U ∧ a.snd ∈ U, f d a :=
      Finset.sum_nonneg fun a _ ↦ hf.nonneg d a
    linarith
  have hK_le : ∑ d ∈ K, inst.demand d ≤
      ∑ d : D, ∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a := by
    calc ∑ d ∈ K, inst.demand d
        = ∑ d ∈ K, ∑ v ∈ U, inst.netDemand d v := Finset.sum_congr rfl hdem
      _ ≤ ∑ d ∈ K, ∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a :=
          Finset.sum_le_sum fun d _ ↦ hcut_d d
      _ ≤ ∑ d : D, ∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro d _ _
          exact Finset.sum_nonneg fun a _ ↦ hf.nonneg d a
  have hcut_edge : ∀ d : D,
      (∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a) ≤
        ∑ e ∈ cutEdges inst.graph U \ F, edgeFlow inst.graph (f d) e := by
    intro d
    have hmaps : ∀ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U),
        (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) ∈ cutEdges inst.graph U := by
      intro a ha
      rw [mem_cutEdges]
      exact ⟨a, rfl, (Finset.mem_filter.mp ha).2⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to hmaps (f d)).symm
    rw [hfib]
    have hfailed : ∑ e ∈ cutEdges inst.graph U ∩ F,
        ∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
          (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun a ha ↦ ?_
      have heF : e ∈ F := (Finset.mem_inter.mp he).2
      have hae : a.edge = e.1 := congrArg Subtype.val (Finset.mem_filter.mp ha).2
      exact hf.failed_zero d e heF a hae
    have hsurv : ∀ e ∈ cutEdges inst.graph U \ F,
        (∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
          (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a) ≤
            edgeFlow inst.graph (f d) e := by
      intro e _
      rw [edgeFlow_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ ↦ hf.nonneg d a
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ a, congrArg Subtype.val ha.2⟩
    calc ∑ e ∈ cutEdges inst.graph U,
          ∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
            (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a
        = (∑ e ∈ cutEdges inst.graph U ∩ F,
            ∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
              (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a) +
          (∑ e ∈ cutEdges inst.graph U \ F,
            ∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
              (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a) := by
          rw [← Finset.sum_filter_add_sum_filter_not (cutEdges inst.graph U) (fun e ↦ e ∈ F)]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr Finset.filter_mem_eq_inter fun _ _ ↦ rfl)
            (Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl)
      _ = ∑ e ∈ cutEdges inst.graph U \ F,
            ∑ a ∈ (Finset.univ.filter fun a : inst.graph.Dart ↦ a.fst ∈ U ∧ a.snd ∉ U) with
              (⟨a.edge, a.edge_mem⟩ : inst.graph.edgeSet) = e, f d a := by
          rw [hfailed, zero_add]
      _ ≤ ∑ e ∈ cutEdges inst.graph U \ F, edgeFlow inst.graph (f d) e :=
          Finset.sum_le_sum hsurv
  calc (∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d)
      = ∑ d ∈ K, inst.demand d := rfl
    _ ≤ ∑ d : D, ∑ a : inst.graph.Dart with a.fst ∈ U ∧ a.snd ∉ U, f d a := hK_le
    _ ≤ ∑ d : D, ∑ e ∈ cutEdges inst.graph U \ F, edgeFlow inst.graph (f d) e :=
        Finset.sum_le_sum fun d _ ↦ hcut_edge d
    _ = ∑ e ∈ cutEdges inst.graph U \ F, ∑ d : D, edgeFlow inst.graph (f d) e :=
        Finset.sum_comm
    _ ≤ ∑ e ∈ cutEdges inst.graph U \ F, inst.installedCap y e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        exact hf.cap_le e (Finset.mem_sdiff.mp he).2

/-- Cut-set capacity lower bound specialized to compact-feasible capacity vectors and any
scenario `s : Option S`. -/
theorem demand_sum_le_cut_capacity_of_isCompactFeasible
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    {inst : SNDPInstance V D S M} [DecidableRel inst.graph.Adj]
    {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    (hy : inst.IsCompactFeasible y) (s : Option S) (U : Finset V) :
    (∑ d : D with inst.orig d ∈ U ∧ inst.dest d ∉ U, inst.demand d) ≤
      ∑ e ∈ cutEdges inst.graph U \ inst.failedWithBase s, inst.installedCap y e := by
  obtain ⟨f, hf⟩ := hy s
  exact exists_demand_sum_le_cut_capacity_of_isScenarioFlowFeasible hf U

end CompactFormulation

section TriangleWitness

/-- Complete three-vertex triangle SNDP instance with one unit demand `0 → 1`, unit-capacity
unit-cost single module per edge, and all three single-edge failure scenarios. -/
def triangleSNDP :
    SNDPInstance (Fin 3) (Fin 1) (⊤ : SimpleGraph (Fin 3)).edgeSet (fun _ ↦ Unit) where
  graph := ⊤
  cap _ _ := 1
  cost _ _ := 1
  orig _ := 0
  dest _ := 1
  demand _ := 1
  failed := singleEdgeFailed ⊤
  cap_pos _ _ := zero_lt_one
  cost_nonneg _ _ := zero_le_one
  demand_pos _ := zero_lt_one
  orig_ne_dest _ := by decide

/-- Decidability of adjacency for `triangleSNDP.graph`. -/
instance instDecidableRelTriangleSNDPGraphAdj : DecidableRel triangleSNDP.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj)

private def triangleDirectEdge : triangleSNDP.graph.edgeSet :=
  ⟨s((0 : Fin 3), 1), by decide⟩

private def triangleDart01 : triangleSNDP.graph.Dart :=
  ⟨(0, 1), by decide⟩

private def triangleDart02 : triangleSNDP.graph.Dart :=
  ⟨(0, 2), by decide⟩

private def triangleDart21 : triangleSNDP.graph.Dart :=
  ⟨(2, 1), by decide⟩

private theorem triangle_sum_indicator_fst {v : Fin 3} (a₀ : triangleSNDP.graph.Dart) :
    (∑ a : triangleSNDP.graph.Dart with a.fst = v, if a = a₀ then (1 : ℝ) else 0) =
      if a₀.fst = v then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

private theorem triangle_sum_indicator_snd {v : Fin 3} (a₀ : triangleSNDP.graph.Dart) :
    (∑ a : triangleSNDP.graph.Dart with a.snd = v, if a = a₀ then (1 : ℝ) else 0) =
      if a₀.snd = v then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

private theorem triangle_sum_indicator_edge (e : triangleSNDP.graph.edgeSet)
    (a₀ : triangleSNDP.graph.Dart) :
    (∑ a : triangleSNDP.graph.Dart with a.edge = e.1, if a = a₀ then (1 : ℝ) else 0) =
      if a₀.edge = e.1 then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

private def triangleEdge02 : triangleSNDP.graph.edgeSet :=
  ⟨s((0 : Fin 3), 2), by decide⟩

private def triangleEdge12 : triangleSNDP.graph.edgeSet :=
  ⟨s((1 : Fin 3), 2), by decide⟩

private theorem triangleSNDP_installedCap
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) (e : triangleSNDP.graph.edgeSet) :
    triangleSNDP.installedCap y e = (y e () : ℝ) := by
  simp only [SNDPInstance.installedCap_apply, Fintype.univ_punit, Finset.sum_singleton]
  change 1 * (y e () : ℝ) = (y e () : ℝ)
  ring

private theorem triangleSNDP_compactObj
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) :
    triangleSNDP.compactObj y = ∑ e : triangleSNDP.graph.edgeSet, (y e () : ℝ) := by
  rw [SNDPInstance.compactObj_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  change 1 * (y e () : ℝ) = (y e () : ℝ)
  ring

private theorem triangleSNDP_failedWithBase_some (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    triangleSNDP.failedWithBase (some e) = ({⟨e.1, e.2⟩} : Finset triangleSNDP.graph.edgeSet) :=
  rfl

private theorem triangle_edge_cases (e : triangleSNDP.graph.edgeSet) :
    e = triangleDirectEdge ∨ e = triangleEdge02 ∨ e = triangleEdge12 := by
  rcases e with ⟨e1, he1⟩
  induction e1 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (⊤ : SimpleGraph (Fin 3)).ne_of_adj he1
    fin_cases u <;> fin_cases v
    · exact False.elim (huv rfl)
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inl (Subtype.ext Sym2.eq_swap)
    · exact False.elim (huv rfl)
    · exact Or.inr (Or.inr (Subtype.ext rfl))
    · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
    · exact False.elim (huv rfl)

private theorem triangle_direct_flow_feasible (F : Finset triangleSNDP.graph.edgeSet)
    (hF : triangleDirectEdge ∉ F)
    (y : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ) (hy : 1 ≤ y triangleDirectEdge ()) :
    triangleSNDP.IsScenarioFlowFeasible F y (fun _ a ↦ if a = triangleDart01 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d v
    rw [outflow_def, inflow_def, triangle_sum_indicator_fst, triangle_sum_indicator_snd]
    fin_cases v <;> simp [triangleDart01, triangleSNDP, SNDPInstance.netDemand]
  · intro e _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, edgeFlow_def]
    rw [triangle_sum_indicator_edge]
    split_ifs with he
    · have hed : e = triangleDirectEdge := Subtype.ext he.symm
      subst hed
      rw [triangleSNDP_installedCap]
      exact_mod_cast hy
    · exact triangleSNDP.installedCap_nonneg y e
  · intro d e he a ha
    split_ifs with h0
    · subst h0
      have hed : e = triangleDirectEdge := Subtype.ext ha.symm
      exact False.elim (hF (hed ▸ he))
    · rfl
  · intro d a
    split_ifs <;> norm_num

/-- Uniform single-module capacity vector on the triangle network. -/
def y_one : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ :=
  fun _ _ ↦ 1

/-- The compact objective value of `y_one` on `triangleSNDP` equals `3`. -/
theorem compactObj_y_one : triangleSNDP.compactObj y_one = 3 := by
  rw [triangleSNDP_compactObj]
  have hinner : ∀ e : triangleSNDP.graph.edgeSet, (y_one e () : ℝ) = 1 := by
    intro e
    simp [y_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card triangleSNDP.graph.edgeSet = 3 := by
    change Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [hcard]
  norm_num

/-- Installing one module per edge on the triangle network (`y_one`) is compact feasible under
all single-edge failures. -/
theorem isCompactFeasible_y_one : triangleSNDP.IsCompactFeasible y_one := by
  intro s
  rcases s with _ | e
  · refine ⟨_, triangle_direct_flow_feasible _ (by simp) y_one (le_refl 1)⟩
  · let eₛ : triangleSNDP.graph.edgeSet := ⟨e.1, e.2⟩
    by_cases he : eₛ = triangleDirectEdge
    · refine ⟨fun _ a ↦
        (if a = triangleDart02 then 1 else 0) + (if a = triangleDart21 then 1 else 0), ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro d v
        simp only [outflow_def, inflow_def, Finset.sum_add_distrib,
          triangle_sum_indicator_fst, triangle_sum_indicator_snd]
        fin_cases v <;>
          simp [triangleDart02, triangleDart21, triangleSNDP, SNDPInstance.netDemand]
      · intro e' _
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, edgeFlow_def,
          Finset.sum_add_distrib, triangle_sum_indicator_edge]
        rw [triangleSNDP_installedCap]
        simp only [y_one, Nat.cast_one]
        have hne : triangleDart02.edge ≠ triangleDart21.edge := by
          change s((0 : Fin 3), 2) ≠ s((2 : Fin 3), 1)
          decide
        split_ifs with h1 h2
        · exact False.elim (hne (h1.trans h2.symm))
        · norm_num
        · norm_num
        · norm_num
      · intro d e' he' a ha
        rw [triangleSNDP_failedWithBase_some, Finset.mem_singleton] at he'
        have he'1 : e' = triangleDirectEdge := he'.trans he
        have ha1 : a.edge = s((0 : Fin 3), 1) := ha.trans (congrArg Subtype.val he'1)
        have h02 : a ≠ triangleDart02 := by
          intro h
          subst h
          have : s((0 : Fin 3), 2) = s((0 : Fin 3), 1) := ha1
          exact absurd this (by decide)
        have h21 : a ≠ triangleDart21 := by
          intro h
          subst h
          have : s((2 : Fin 3), 1) = s((0 : Fin 3), 1) := ha1
          exact absurd this (by decide)
        simp [h02, h21]
      · intro d a
        split_ifs <;> norm_num
    · refine ⟨_, triangle_direct_flow_feasible _ ?_ y_one (le_refl 1)⟩
      rw [triangleSNDP_failedWithBase_some, Finset.mem_singleton]
      exact Ne.symm he

/-- Installing one module per edge on the triangle network (`y_one`) is compact optimal. -/
theorem isCompactOptimal_y_one : triangleSNDP.IsCompactOptimal y_one := by
  refine ⟨isCompactFeasible_y_one, fun y' hy' ↦ ?_⟩
  rw [compactObj_y_one, triangleSNDP_compactObj]
  have hle_cut : ∀ (s : (⊤ : SimpleGraph (Fin 3)).edgeSet)
      (e₀ : triangleSNDP.graph.edgeSet) (U : Finset (Fin 3)),
      cutEdges triangleSNDP.graph U \ triangleSNDP.failedWithBase (some s) ⊆ {e₀} →
      (0 : Fin 3) ∈ U → (1 : Fin 3) ∉ U → 1 ≤ (y' e₀ () : ℝ) := by
    intro s e₀ U hsub ho ht
    have hbd := demand_sum_le_cut_capacity_of_isCompactFeasible hy' (some s) U
    have hlhs : (∑ d : Fin 1 with triangleSNDP.orig d ∈ U ∧ triangleSNDP.dest d ∉ U,
        triangleSNDP.demand d) = 1 := by
      dsimp [triangleSNDP]
      simp [ho, ht]
    have hrhs : ∑ e ∈ cutEdges triangleSNDP.graph U \ triangleSNDP.failedWithBase (some s),
        triangleSNDP.installedCap y' e ≤ (y' e₀ () : ℝ) := by
      calc ∑ e ∈ cutEdges triangleSNDP.graph U \ triangleSNDP.failedWithBase (some s),
            triangleSNDP.installedCap y' e
          ≤ ∑ e ∈ ({e₀} : Finset triangleSNDP.graph.edgeSet),
              triangleSNDP.installedCap y' e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ ?_
            exact triangleSNDP.installedCap_nonneg y' e
        _ = (y' e₀ () : ℝ) := by rw [Finset.sum_singleton, triangleSNDP_installedCap]
    linarith
  have hy01 : 1 ≤ (y' triangleDirectEdge () : ℝ) := by
    refine hle_cut ⟨s(0, 2), by decide⟩ triangleDirectEdge {0} ?_ (by simp) (by decide)
    intro e he
    rw [triangleSNDP_failedWithBase_some, Finset.mem_sdiff, Finset.mem_singleton,
      mem_cutEdges] at he
    rcases triangle_edge_cases e with rfl | rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact False.elim (he.2 rfl)
    · obtain ⟨a, ha, hfst, _⟩ := he.1
      have h0 : a.fst = 0 := Finset.mem_singleton.mp hfst
      have hmem : (0 : Fin 3) ∈ s((1 : Fin 3), 2) := by
        change (0 : Fin 3) ∈ triangleEdge12.1
        rw [← h0, ← ha]
        exact Sym2.mem_mk_left a.fst a.snd
      exact False.elim (absurd hmem (by decide))
  have hy02 : 1 ≤ (y' triangleEdge02 () : ℝ) := by
    refine hle_cut ⟨s(0, 1), by decide⟩ triangleEdge02 {0} ?_ (by simp) (by decide)
    intro e he
    rw [triangleSNDP_failedWithBase_some, Finset.mem_sdiff, Finset.mem_singleton,
      mem_cutEdges] at he
    rcases triangle_edge_cases e with rfl | rfl | rfl
    · exact False.elim (he.2 rfl)
    · exact Finset.mem_singleton_self _
    · obtain ⟨a, ha, hfst, _⟩ := he.1
      have h0 : a.fst = 0 := Finset.mem_singleton.mp hfst
      have hmem : (0 : Fin 3) ∈ s((1 : Fin 3), 2) := by
        change (0 : Fin 3) ∈ triangleEdge12.1
        rw [← h0, ← ha]
        exact Sym2.mem_mk_left a.fst a.snd
      exact False.elim (absurd hmem (by decide))
  have hy12 : 1 ≤ (y' triangleEdge12 () : ℝ) := by
    refine hle_cut ⟨s(0, 1), by decide⟩ triangleEdge12 {0, 2} ?_ (by simp) (by decide)
    intro e he
    rw [triangleSNDP_failedWithBase_some, Finset.mem_sdiff, Finset.mem_singleton,
      mem_cutEdges] at he
    rcases triangle_edge_cases e with rfl | rfl | rfl
    · exact False.elim (he.2 rfl)
    · obtain ⟨a, ha, _, hsnd⟩ := he.1
      have hmem : a.snd ∈ s((0 : Fin 3), 2) := by
        change a.snd ∈ triangleEdge02.1
        rw [← ha]
        exact Sym2.mem_mk_right a.fst a.snd
      rw [Sym2.mem_iff] at hmem
      have : a.snd ∈ ({0, 2} : Finset (Fin 3)) := by
        rcases hmem with h | h <;> simp [h]
      exact False.elim (hsnd this)
    · exact Finset.mem_singleton_self _
  have huniv : (Finset.univ : Finset triangleSNDP.graph.edgeSet) =
      {triangleDirectEdge, triangleEdge02, triangleEdge12} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact triangle_edge_cases e
  have h1 : triangleDirectEdge ∉ ({triangleEdge02, triangleEdge12} :
      Finset triangleSNDP.graph.edgeSet) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by intro h; exact absurd (congrArg Subtype.val h) (by decide),
      by intro h; exact absurd (congrArg Subtype.val h) (by decide)⟩
  have h2 : triangleEdge02 ∉ ({triangleEdge12} : Finset triangleSNDP.graph.edgeSet) := by
    simp only [Finset.mem_singleton]
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  linarith

/-- Non-survivable capacity vector installing one module only on edge `s(0, 1)`. -/
def y_nonSurvivable : ∀ _e : triangleSNDP.graph.edgeSet, Unit → ℕ :=
  fun e _ ↦ if e.1 = s(0, 1) then 1 else 0

/-- `y_nonSurvivable` admits a feasible routing in the base scenario `none` (no failures). -/
theorem isScenarioFlowFeasible_base_y_nonSurvivable :
    ∃ f, triangleSNDP.IsScenarioFlowFeasible (triangleSNDP.failedWithBase none)
      y_nonSurvivable f := by
  refine ⟨_, triangle_direct_flow_feasible _ (by simp) y_nonSurvivable ?_⟩
  simp [y_nonSurvivable, triangleDirectEdge]

/-- `y_nonSurvivable` is not compact feasible because failing `s(0, 1)` cuts off demand `0 → 1`. -/
theorem not_isCompactFeasible_y_nonSurvivable :
    ¬triangleSNDP.IsCompactFeasible y_nonSurvivable := by
  intro hy
  have hbd := demand_sum_le_cut_capacity_of_isCompactFeasible
    hy (some ⟨s(0, 1), by decide⟩) ({0} : Finset (Fin 3))
  have hlhs : (∑ d : Fin 1 with triangleSNDP.orig d ∈ ({0} : Finset (Fin 3)) ∧
      triangleSNDP.dest d ∉ ({0} : Finset (Fin 3)), triangleSNDP.demand d) = 1 := by
    dsimp [triangleSNDP]
    simp
  have hrhs : ∑ e ∈ cutEdges triangleSNDP.graph {0} \
      triangleSNDP.failedWithBase (some ⟨s(0, 1), by decide⟩),
      triangleSNDP.installedCap y_nonSurvivable e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hne : e ≠ triangleDirectEdge := by
      have := (Finset.mem_sdiff.mp he).2
      rwa [triangleSNDP_failedWithBase_some, Finset.mem_singleton] at this
    have hne1 : e.1 ≠ s((0 : Fin 3), 1) := fun h ↦ hne (Subtype.ext h)
    rw [triangleSNDP_installedCap]
    simp [y_nonSurvivable, hne1]
  linarith

end TriangleWitness

end Papers.arxiv_2604_09031
