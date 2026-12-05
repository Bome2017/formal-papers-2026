module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.MasterProblem
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Elementary `ng`-Path Relaxation, Lagrangian Bound, and Greedy Pricing Heuristic

Formalization of Sections 2.2 and 2.3 together with
the Lagrangian lower bound of Mohammed Ghannam, Ambros Gleixner, Gioni
Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the
Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_15837.NonElemCycle`, `PreCycle.toNonElemCycle`,
  `le_reducedCost_of_relaxation`, `sInf_relaxation_le_reducedCost`: non-elementary cycle carrier
  and relaxation lower-bound principle.
- `Papers.arxiv_2607_15837.NgNeighborhood`, `literalNgStepMem`, `IsLiteralNgWalk`,
  `exists_counterexample_literal_ng_entry_rule`: literal entry-rule counterexample on a 4-node
  graph showing that neighborhood expansion alone does not block subcycles under the literal rule.
- `Papers.arxiv_2607_15837.ngStepMem`, `IsNgValidWalk`, `isNgValidWalk_of_nodup`,
  `isNgValidWalk_univ_iff_nodup`, `not_revisit_within_closed_neighborhood`, `initNgNeighborhood`:
  Baldacci–Mingozzi–Roberti `ng`-path memory update and soundness theorems.
- `Papers.arxiv_2607_15837.exists_subcycle_of_not_nodup`,
  `exists_elementary_subcycle_of_not_isElementary`, `expandNgNeighborhood`,
  `ngNeighborhoodPotential_lt_expand`, `ngNeighborhoodPotential_le_sq`,
  `ngNeighborhoodPotential_lt_expand_of_isNgValidWalk`: subcycle detection, neighborhood expansion,
  and finite convergence of the neighborhood refinement loop.
- `Papers.arxiv_2607_15837.CanMergeNg`, `canMergeNg_of_elementary_inter`,
  `exists_other_overlap_of_not_inter_subset`: relaxed bidirectional merge condition.
- `Papers.arxiv_2607_15837.lagrangianLowerBound`, `lagrangianLowerBound_le_mp_obj`,
  `lagrangianLowerBound_le_mp_obj_of_canonical`, `lagrangianLowerBound_le_rmp_dual`,
  `ceil_lagrangianLowerBound_le_card_of_isCyclePartition`: exact and symmetry-broken Lagrangian
  lower bounds and integer ceiling bound.
- `Papers.arxiv_2607_15837.PreCycle.removeAt`, `PreCycle.insertAfter`,
  `reducedCost_removeAt`, `travelTime_insertAfter_of_symm`, `reducedCost_insertAfter`,
  `greedy_neg_reducedCost_sound`: greedy node removal and insertion heuristics and soundness.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- `\label{ng-path}` (lines 493–528): `NonElemCycle`, `PreCycle.toNonElemCycle`,
  `le_reducedCost_of_relaxation`, `NgNeighborhood`, `literalNgStepMem`,
  `exists_counterexample_literal_ng_entry_rule`, `ngStepMem`, `IsNgValidWalk`,
  `isNgValidWalk_of_nodup`, `isNgValidWalk_univ_iff_nodup`,
  `not_revisit_within_closed_neighborhood`, `initNgNeighborhood`,
  `exists_subcycle_of_not_nodup`, `expandNgNeighborhood`, `ngNeighborhoodPotential_lt_expand`,
  `ngNeighborhoodPotential_le_sq`.
- Lagrangian bound (lines 529–533, 816–818): `lagrangianLowerBound`,
  `lagrangianLowerBound_le_mp_obj`, `lagrangianLowerBound_le_mp_obj_of_canonical`,
  `lagrangianLowerBound_le_rmp_dual`, `ceil_lagrangianLowerBound_le_card_of_isCyclePartition`.
- Bidirectional merge relaxation (lines 534–545): `CanMergeNg`,
  `canMergeNg_of_elementary_inter`, `exists_other_overlap_of_not_inter_subset`.
- `\label{greedy-heur}` (lines 546–559): `PreCycle.removeAt`, `PreCycle.insertAfter`,
  `reducedCost_of_nodes_erase`, `reducedCost_removeAt`, `travelTime_insertAfter_of_symm`,
  `reducedCost_insertAfter`, `greedy_neg_reducedCost_sound`.

## Formalization notes

Line 504 of `main.tex` states the `ng`-path memory update as adding `j` to the visited set only
when `j ∈ N(v) ∨ v ∈ N(j)`, and line 523 claims that expanding `N(s_j) ← N(s_j) ∪ S` prevents
subcycle `S` from reoccurring. `exists_counterexample_literal_ng_entry_rule` refutes this literal
rule on a 4-node graph because the entry vertex into `S` is never recorded; the standard
Baldacci–Mingozzi–Roberti rule `M ↦ insert j (M ∩ N(j))` (`ngStepMem`) repairs the claim
(`not_revisit_within_closed_neighborhood`).
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

private lemma getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) :
    l[a]'ha = l[b]'hb := by
  subst hab; rfl

/-! ### 1. Non-Elementary Cycles (`NonElemCycle`) and Relaxation Soundness -/

/-- Closed walk `(i_0, i_1, ..., i_{K-1}, i_0)` in `G` allowing repeated vertices. -/
structure NonElemCycle {V : Type*} (G : SimpleGraph V) where
  /-- Ordered nonempty list of vertices around the closed walk. -/
  verts : List V
  /-- Every closed walk visits at least one vertex. -/
  verts_ne_nil : verts ≠ []
  /-- Every cyclic step along a walk of length at least `2` traverses an edge of `G`. -/
  adj_cyclic :
    2 ≤ verts.length →
      ∀ k : Fin verts.length,
        G.Adj (verts[k.1])
          (verts[(k.1 + 1) % verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr verts_ne_nil)))

namespace NonElemCycle
variable {V : Type*} {G : SimpleGraph V}

@[ext] theorem ext {C₁ C₂ : NonElemCycle G} (h : C₁.verts = C₂.verts) : C₁ = C₂ := by
  cases C₁; cases C₂; cases h; rfl

/-- Every `NonElemCycle` vertex list has positive length. -/
theorem length_pos (C : NonElemCycle G) : 0 < C.verts.length :=
  List.length_pos_iff.mpr C.verts_ne_nil

/-- A non-elementary cycle is elementary iff it visits every vertex at most once. -/
def IsElementary (C : NonElemCycle G) : Prop := C.verts.Nodup

lemma isElementary_def (C : NonElemCycle G) : C.IsElementary = C.verts.Nodup := by rfl

@[simp, grind =] lemma isElementary_iff {C : NonElemCycle G} :
    C.IsElementary ↔ C.verts.Nodup := by rfl

/-- Finite set of distinct vertices visited by `C`. -/
def nodes [DecidableEq V] (C : NonElemCycle G) : Finset V := C.verts.toFinset

lemma nodes_def [DecidableEq V] (C : NonElemCycle G) : C.nodes = C.verts.toFinset := by rfl

/-- Every `NonElemCycle` visits at least one vertex. -/
theorem nodes_nonempty [DecidableEq V] (C : NonElemCycle G) : C.nodes.Nonempty := by
  rw [nodes_def, List.toFinset_nonempty_iff]; exact C.verts_ne_nil

/-- Symmetrized total travel time around a non-elementary cycle `C`. -/
noncomputable def travelTime (t : V → V → ℝ) (C : NonElemCycle G) : ℝ :=
  if C.verts.length ≤ 1 then 0
  else ∑ k : Fin C.verts.length,
    (t (C.verts[k.1])
        (C.verts[(k.1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) +
      t (C.verts[(k.1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos))
        (C.verts[k.1])) / 2

lemma travelTime_def (t : V → V → ℝ) (C : NonElemCycle G) :
    C.travelTime t = if C.verts.length ≤ 1 then 0 else ∑ k : Fin C.verts.length,
      (t (C.verts[k.1])
          (C.verts[(k.1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) +
        t (C.verts[(k.1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos))
          (C.verts[k.1])) / 2 := by rfl

/-- Under symmetric travel times, `C.travelTime t` is the cyclic sum of edge travel times. -/
theorem travelTime_of_symm {t : V → V → ℝ} (ht : ∀ u v, t u v = t v u) (C : NonElemCycle G) :
    C.travelTime t = if C.verts.length ≤ 1 then 0 else ∑ k : Fin C.verts.length,
      t (C.verts[k.1])
        (C.verts[(k.1 + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) := by
  rw [travelTime_def]; split_ifs with hl
  · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : (k.1 + 1) % C.verts.length < C.verts.length := Nat.mod_lt _ C.length_pos
    rw [ht (C.verts[(k.1 + 1) % C.verts.length]'hidx) (C.verts[k.1])]; ring

/-- Critical time `min_{i ∈ V(C)} q_i` of a non-elementary cycle `C`. -/
def critTime [DecidableEq V] (q : V → ℝ) (C : NonElemCycle G) : ℝ :=
  C.nodes.inf' C.nodes_nonempty q

lemma critTime_def [DecidableEq V] (q : V → ℝ) (C : NonElemCycle G) :
    C.critTime q = C.nodes.inf' C.nodes_nonempty q := by rfl

/-- Length feasibility `C.travelTime t ≤ C.critTime q` for a non-elementary cycle `C`. -/
def IsLengthFeasible [DecidableEq V] (t : V → V → ℝ) (q : V → ℝ) (C : NonElemCycle G) : Prop :=
  C.travelTime t ≤ C.critTime q

lemma isLengthFeasible_def [DecidableEq V] (t : V → V → ℝ) (q : V → ℝ) (C : NonElemCycle G) :
    C.IsLengthFeasible t q = (C.travelTime t ≤ C.critTime q) := by rfl

@[simp, grind =] lemma isLengthFeasible_iff [DecidableEq V] {t : V → V → ℝ} {q : V → ℝ}
    {C : NonElemCycle G} : C.IsLengthFeasible t q ↔ C.travelTime t ≤ C.critTime q := by rfl

/-- Pricing reduced cost `1 - ∑_{k} π(i_k)` accumulated with multiplicity along `C`. -/
def reducedCost (π : V → ℝ) (C : NonElemCycle G) : ℝ := 1 - (C.verts.map π).sum

lemma reducedCost_def (π : V → ℝ) (C : NonElemCycle G) :
    C.reducedCost π = 1 - (C.verts.map π).sum := by rfl

@[simp, grind =] lemma reducedCost_apply (π : V → ℝ) (C : NonElemCycle G) :
    C.reducedCost π = 1 - (C.verts.map π).sum := by rfl

/-- Promote an elementary `NonElemCycle G` to a rooted `PreCycle G`. -/
def toPreCycle (C : NonElemCycle G) (h : C.IsElementary) : PreCycle G :=
  ⟨C.verts, C.verts_ne_nil, h, C.adj_cyclic⟩

@[simp, grind =] lemma toPreCycle_verts (C : NonElemCycle G) (h : C.IsElementary) :
    (C.toPreCycle h).verts = C.verts := by rfl

end NonElemCycle

/-- Canonical embedding of a rooted elementary `PreCycle G` into `NonElemCycle G`. -/
def PreCycle.toNonElemCycle {V : Type*} {G : SimpleGraph V} (c : PreCycle G) : NonElemCycle G :=
  ⟨c.verts, c.verts_ne_nil, c.adj_cyclic⟩

@[simp, grind =] lemma PreCycle.toNonElemCycle_verts {V : Type*} {G : SimpleGraph V}
    (c : PreCycle G) : c.toNonElemCycle.verts = c.verts := by rfl

theorem PreCycle.toNonElemCycle_isElementary {V : Type*} {G : SimpleGraph V}
    (c : PreCycle G) : c.toNonElemCycle.IsElementary := c.nodup

@[simp, grind =] lemma PreCycle.toNonElemCycle_nodes {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (c : PreCycle G) :
    c.toNonElemCycle.nodes = (ElementaryCycle.mk c).nodes := by
  rw [NonElemCycle.nodes_def, ElementaryCycle.nodes_mk, toNonElemCycle_verts]

@[simp, grind =] lemma PreCycle.toNonElemCycle_travelTime {V : Type*} {G : SimpleGraph V}
    (t : V → V → ℝ) (c : PreCycle G) :
    c.toNonElemCycle.travelTime t = (ElementaryCycle.mk c).travelTime t := by
  rw [NonElemCycle.travelTime_def, ElementaryCycle.travelTime_mk, PreCycle.symmTravelTime_def]
  rfl

@[simp, grind =] lemma PreCycle.toNonElemCycle_critTime {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (q : V → ℝ) (c : PreCycle G) :
    c.toNonElemCycle.critTime q = (ElementaryCycle.mk c).critTime q := by
  rw [NonElemCycle.critTime_def, ElementaryCycle.critTime_def]
  congr 1; exact c.toNonElemCycle_nodes

@[grind =] lemma PreCycle.toNonElemCycle_isLengthFeasible_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} (c : PreCycle G) :
    c.toNonElemCycle.IsLengthFeasible t q ↔ (ElementaryCycle.mk c).IsLengthFeasible t q := by
  rw [NonElemCycle.isLengthFeasible_iff, ElementaryCycle.isLengthFeasible_iff,
    c.toNonElemCycle_travelTime, c.toNonElemCycle_critTime]

@[grind =] lemma PreCycle.toNonElemCycle_reducedCost {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (π : V → ℝ) (c : PreCycle G) :
    c.toNonElemCycle.reducedCost π = reducedCost π (ElementaryCycle.mk c) := by
  rw [NonElemCycle.reducedCost_apply, reducedCost_apply, ElementaryCycle.nodes_mk,
    toNonElemCycle_verts, List.sum_toFinset _ c.nodup]

section RelaxationLowerBound
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ}

/-- **Relaxation Lower-Bound Principle**: any lower bound `z` on `NonElemCycle.reducedCost π`
over a family `S` containing all length-feasible elementary cycles is a valid lower bound on
`reducedCost π C.1` for every `C : FeasibleCycle G t q`. -/
theorem le_reducedCost_of_relaxation {S : Set (NonElemCycle G)} {z : ℝ}
    (hsub : ∀ c : PreCycle G, (ElementaryCycle.mk c).IsLengthFeasible t q →
      c.toNonElemCycle ∈ S)
    (hz : ∀ C ∈ S, z ≤ C.reducedCost π) (C : FeasibleCycle G t q) :
    z ≤ reducedCost π C.1 := by
  obtain ⟨c, hc⟩ := C.1.exists_rep
  have hfeas : (ElementaryCycle.mk c).IsLengthFeasible t q := hc ▸ C.2
  rw [← hc, ← c.toNonElemCycle_reducedCost]
  exact hz c.toNonElemCycle (hsub c hfeas)

/-- Per-node relaxation lower-bound principle: if `S_s` contains all length-feasible elementary
cycles visiting `s`, then any lower bound on `S_s` bounds `reducedCost π C.1` whenever
`s ∈ C.1.nodes`. -/
theorem le_reducedCost_of_node_relaxation {s : V} {S : Set (NonElemCycle G)} {z : ℝ}
    (hsub : ∀ c : PreCycle G, (ElementaryCycle.mk c).IsLengthFeasible t q →
      s ∈ (ElementaryCycle.mk c).nodes → c.toNonElemCycle ∈ S)
    (hz : ∀ C ∈ S, z ≤ C.reducedCost π) {C : FeasibleCycle G t q} (hs : s ∈ C.1.nodes) :
    z ≤ reducedCost π C.1 := by
  obtain ⟨c, hc⟩ := C.1.exists_rep
  have hfeas : (ElementaryCycle.mk c).IsLengthFeasible t q := hc ▸ C.2
  have hs' : s ∈ (ElementaryCycle.mk c).nodes := hc ▸ hs
  rw [← hc, ← c.toNonElemCycle_reducedCost]
  exact hz c.toNonElemCycle (hsub c hfeas hs')

/-- The infimum of reduced costs over any bounded-below relaxation `S` containing all
length-feasible elementary cycles is `≤ reducedCost π C.1` for every feasible elementary cycle. -/
theorem sInf_relaxation_le_reducedCost {S : Set (NonElemCycle G)}
    (hbdd : BddBelow (NonElemCycle.reducedCost π '' S))
    (hsub : ∀ c : PreCycle G, (ElementaryCycle.mk c).IsLengthFeasible t q →
      c.toNonElemCycle ∈ S)
    (C : FeasibleCycle G t q) :
    sInf (NonElemCycle.reducedCost π '' S) ≤ reducedCost π C.1 :=
  le_reducedCost_of_relaxation hsub (fun _ hC ↦ csInf_le hbdd ⟨_, hC, rfl⟩) C

end RelaxationLowerBound

/-! ### 2. `ng`-Path Relaxation: Literal Entry Bug Counterexample & BMR Repair -/

/-- `ng`-path neighborhood assignment `N : V → Finset V`. -/
abbrev NgNeighborhood (V : Type*) := V → Finset V

/-- A neighborhood assignment `N` is valid if every node belongs to its own neighborhood. -/
def IsValidNgNeighborhood {V : Type*} (N : NgNeighborhood V) : Prop :=
  ∀ i : V, i ∈ N i

lemma isValidNgNeighborhood_def {V : Type*} (N : NgNeighborhood V) :
    IsValidNgNeighborhood N = (∀ i : V, i ∈ N i) := by rfl

@[simp, grind =] lemma isValidNgNeighborhood_iff {V : Type*} {N : NgNeighborhood V} :
    IsValidNgNeighborhood N ↔ ∀ i : V, i ∈ N i := by rfl

/-- Literal visited-set transition recording `j` only when `j ∈ N v ∨ v ∈ N j`. -/
def literalNgStepMem {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (M : Finset V)
    (v j : V) : Finset V :=
  if j ∈ N v ∨ v ∈ N j then insert j M else M

lemma literalNgStepMem_def {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (M : Finset V)
    (v j : V) : literalNgStepMem N M v j = if j ∈ N v ∨ v ∈ N j then insert j M else M := by rfl

@[simp, grind =] lemma literalNgStepMem_apply {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) (v j : V) :
    literalNgStepMem N M v j = if j ∈ N v ∨ v ∈ N j then insert j M else M := by rfl

/-- Walk acceptance predicate under the literal entry rule starting from current node `v` and
tracked memory `M`. -/
def IsLiteralNgWalkFrom {V : Type*} [DecidableEq V] (N : NgNeighborhood V) :
    V → Finset V → List V → Prop
  | _, _, [] => True
  | v, M, j :: rest => j ∉ M ∧ IsLiteralNgWalkFrom N j (literalNgStepMem N M v j) rest

/-- A vertex sequence `s :: tail` is accepted by the literal entry rule when starting at `s` with
initial memory `{s}`. -/
def IsLiteralNgWalk {V : Type*} [DecidableEq V] (N : NgNeighborhood V) : List V → Prop
  | [] => True
  | s :: tail => IsLiteralNgWalkFrom N s {s} tail

private def counterexGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private def counterexN : NgNeighborhood (Fin 4)
  | 0 => {0}
  | 1 => {1, 2, 3}
  | 2 => {1, 2, 3}
  | 3 => {1, 2, 3}

private def counterexCycle : NonElemCycle counterexGraph where
  verts := [0, 1, 2, 3, 1]
  verts_ne_nil := List.cons_ne_nil _ _
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => simp [counterexGraph]
    | 1 => simp [counterexGraph]
    | 2 => simp [counterexGraph]
    | 3 => simp [counterexGraph]
    | 4 => simp [counterexGraph]
    | k + 5 => simp at hk

/-- Baldacci–Mingozzi–Roberti `ng`-path memory update: `M ↦ insert j (M ∩ N j)`. -/
def ngStepMem {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (M : Finset V) (j : V) :
    Finset V :=
  insert j (M ∩ N j)

lemma ngStepMem_def {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (M : Finset V) (j : V) :
    ngStepMem N M j = insert j (M ∩ N j) := by rfl

@[simp, grind =] lemma ngStepMem_apply {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) (j : V) : ngStepMem N M j = insert j (M ∩ N j) := by rfl

/-- Memory state after traversing a vertex list `l` from initial memory `M` under BMR update. -/
def ngWalkMem {V : Type*} [DecidableEq V] (N : NgNeighborhood V) :
    Finset V → List V → Finset V
  | M, [] => M
  | M, j :: rest => ngWalkMem N (ngStepMem N M j) rest

@[simp, grind =] lemma ngWalkMem_nil {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) : ngWalkMem N M [] = M := by rfl

@[simp, grind =] lemma ngWalkMem_cons {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) (j : V) (rest : List V) :
    ngWalkMem N M (j :: rest) = ngWalkMem N (ngStepMem N M j) rest := by rfl

/-- BMR `ng`-path validity along `l` starting from tracked memory `M`. -/
def IsNgValidWalkFrom {V : Type*} [DecidableEq V] (N : NgNeighborhood V) :
    Finset V → List V → Prop
  | _, [] => True
  | M, j :: rest => j ∉ M ∧ IsNgValidWalkFrom N (ngStepMem N M j) rest

@[simp, grind =] lemma isNgValidWalkFrom_nil {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) : IsNgValidWalkFrom N M [] ↔ True := by rfl

@[simp, grind =] lemma isNgValidWalkFrom_cons {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) (j : V) (rest : List V) :
    IsNgValidWalkFrom N M (j :: rest) ↔ j ∉ M ∧ IsNgValidWalkFrom N (ngStepMem N M j) rest := by
  rfl

/-- BMR `ng`-path validity of a vertex list `l` starting from empty memory `∅`. -/
def IsNgValidWalk {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (l : List V) : Prop :=
  IsNgValidWalkFrom N ∅ l

lemma isNgValidWalk_def {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (l : List V) :
    IsNgValidWalk N l = IsNgValidWalkFrom N ∅ l := by rfl

@[simp, grind =] lemma isNgValidWalk_iff {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (l : List V) : IsNgValidWalk N l ↔ IsNgValidWalkFrom N ∅ l := by rfl

/-- Starting from `∅` on `s :: tail` is equivalent to starting from `{s}` on `tail`. -/
theorem isNgValidWalk_cons_iff {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (s : V)
    (tail : List V) : IsNgValidWalk N (s :: tail) ↔ IsNgValidWalkFrom N {s} tail := by
  simp [isNgValidWalk_iff, isNgValidWalkFrom_cons, ngStepMem_apply]

/-- Splitting `IsNgValidWalkFrom` across list concatenation. -/
theorem isNgValidWalkFrom_append_iff {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (M : Finset V) (l₁ l₂ : List V) :
    IsNgValidWalkFrom N M (l₁ ++ l₂) ↔
      IsNgValidWalkFrom N M l₁ ∧ IsNgValidWalkFrom N (ngWalkMem N M l₁) l₂ := by
  induction l₁ generalizing M with
  | nil => simp
  | cons j rest ih =>
    simp only [List.cons_append, isNgValidWalkFrom_cons, ngWalkMem_cons, ih, and_assoc]

private lemma isNgValidWalkFrom_of_nodup_disjoint {V : Type*} [DecidableEq V]
    (N : NgNeighborhood V) :
    ∀ (l : List V) (M : Finset V), l.Nodup → (∀ x ∈ l, x ∉ M) → IsNgValidWalkFrom N M l
  | [], _, _, _ => trivial
  | j :: rest, M, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [isNgValidWalkFrom_cons]
    refine ⟨hdisj j (List.mem_cons_self ..),
      isNgValidWalkFrom_of_nodup_disjoint N rest (ngStepMem N M j) hnd.2 fun x hx hxM ↦ ?_⟩
    rw [ngStepMem_apply, Finset.mem_insert, Finset.mem_inter] at hxM
    rcases hxM with rfl | ⟨hxM', _⟩
    · exact hnd.1 hx
    · exact hdisj x (List.mem_cons_of_mem j hx) hxM'

/-- Every elementary (duplicate-free) walk is `ng`-valid for any neighborhood assignment `N`. -/
theorem isNgValidWalk_of_nodup {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    {l : List V} (h : l.Nodup) : IsNgValidWalk N l :=
  isNgValidWalkFrom_of_nodup_disjoint N l ∅ h fun _ _ ↦ Finset.notMem_empty _

private lemma isNgValidWalkFrom_univ_iff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (l : List V) (M : Finset V),
      IsNgValidWalkFrom (fun _ : V ↦ (Finset.univ : Finset V)) M l ↔
        l.Nodup ∧ ∀ x ∈ l, x ∉ M
  | [], _ => by simp
  | j :: rest, M => by
    rw [isNgValidWalkFrom_cons, ngStepMem_apply, Finset.inter_univ,
      isNgValidWalkFrom_univ_iff rest (insert j M), List.nodup_cons]
    constructor
    · rintro ⟨hjM, hnd, hdisj⟩
      refine ⟨⟨fun hjr ↦ hdisj j hjr (Finset.mem_insert_self j M), hnd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hjM
      · exact fun hxM ↦ hdisj x hxr (Finset.mem_insert_of_mem hxM)
    · rintro ⟨⟨hjr, hnd⟩, hdisj⟩
      refine ⟨hdisj j (List.mem_cons_self ..), hnd, fun x hxr hxins ↦ ?_⟩
      rcases Finset.mem_insert.mp hxins with rfl | hxM
      · exact hjr hxr
      · exact hdisj x (List.mem_cons_of_mem j hxr) hxM

/-- Setting `N i = Finset.univ` for all `i` recovers exact elementarity (`l.Nodup`). -/
theorem isNgValidWalk_univ_iff_nodup {V : Type*} [Fintype V] [DecidableEq V] (l : List V) :
    IsNgValidWalk (fun _ : V ↦ (Finset.univ : Finset V)) l ↔ l.Nodup := by
  rw [isNgValidWalk_iff, isNgValidWalkFrom_univ_iff]
  simp

private lemma not_mem_of_isNgValidWalkFrom_within {V : Type*} [DecidableEq V]
    {N : NgNeighborhood V} {S : Finset V} (hclosed : ∀ v ∈ S, S ⊆ N v)
    {u : V} (hu : u ∈ S) :
    ∀ (l : List V) (M : Finset V),
      u ∈ M → (∀ v ∈ l, v ∈ S) → IsNgValidWalkFrom N M l → u ∉ l
  | [], _, _, _, _ => List.not_mem_nil
  | j :: rest, M, huM, hlS, hval => by
    rw [isNgValidWalkFrom_cons] at hval
    have huj : u ≠ j := fun h ↦ hval.1 (h ▸ huM)
    have hjS : j ∈ S := hlS j (List.mem_cons_self ..)
    have huM' : u ∈ ngStepMem N M j := by
      rw [ngStepMem_apply, Finset.mem_insert, Finset.mem_inter]
      exact Or.inr ⟨huM, hclosed j hjS hu⟩
    have hnotrest := not_mem_of_isNgValidWalkFrom_within hclosed hu rest (ngStepMem N M j)
      huM' (fun v hv ↦ hlS v (List.mem_cons_of_mem j hv)) hval.2
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact huj rfl
    · exact hnotrest hrest

/-- **Baldacci–Mingozzi–Roberti Subcycle Blocking Theorem**: if `S ⊆ N v` for all `v ∈ S`, then
once an `ng`-valid walk enters `S` at `u ∈ S` and stays in `S` along `mid`, `u` remains in the
memory set throughout `mid` and cannot be revisited before leaving `S`. -/
theorem not_revisit_within_closed_neighborhood {V : Type*} [DecidableEq V]
    {N : NgNeighborhood V} {S : Finset V} (hclosed : ∀ v ∈ S, S ⊆ N v)
    {pre mid suf : List V} {u : V} (hu : u ∈ S) (hmid : ∀ v ∈ mid, v ∈ S)
    (hval : IsNgValidWalk N (pre ++ u :: mid ++ suf)) : u ∉ mid := by
  rw [isNgValidWalk_iff, List.append_assoc, isNgValidWalkFrom_append_iff] at hval
  have htail := hval.2
  rw [List.cons_append, isNgValidWalkFrom_cons] at htail
  have hmid_val : IsNgValidWalkFrom N (ngStepMem N (ngWalkMem N ∅ pre) u) mid :=
    (isNgValidWalkFrom_append_iff N _ mid suf).mp htail.2 |>.1
  have huM : u ∈ ngStepMem N (ngWalkMem N ∅ pre) u := by
    rw [ngStepMem_apply]; exact Finset.mem_insert_self u _
  exact not_mem_of_isNgValidWalkFrom_within hclosed hu mid _ huM hmid hmid_val

/-- In particular, no `ng`-valid walk can form a subcycle `u :: mid ++ [u]` inside a
neighborhood-closed set `S`. -/
theorem not_isNgValidWalk_revisit_within {V : Type*} [DecidableEq V]
    {N : NgNeighborhood V} {S : Finset V} (hclosed : ∀ v ∈ S, S ⊆ N v)
    {pre mid suf : List V} {u : V} (hu : u ∈ S) (hmid : ∀ v ∈ mid, v ∈ S) :
    ¬ IsNgValidWalk N (pre ++ u :: (mid ++ u :: suf)) := by
  intro hval
  have hval' : IsNgValidWalk N (pre ++ u :: (mid ++ [u]) ++ suf) := by
    simpa [List.append_assoc] using hval
  have hnotmem := not_revisit_within_closed_neighborhood hclosed hu
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with hm | hs
      · exact hmid v hm
      · rwa [List.mem_singleton.mp hs])
    hval'
  exact hnotmem (List.mem_append_right mid (List.mem_singleton_self u))

/-- **Counterexample to the literal entry rule**: on a 4-node graph with edge `0 — 1` and
triangle `1 — 2 — 3 — 1`, and valid neighborhoods `N 0 = {0}`, `N 1 = N 2 = N 3 = {1, 2, 3}`
(already fully closed on `S = {1, 2, 3}`), the non-elementary closed walk `[0, 1, 2, 3, 1]`
revisiting `1 ∈ S` is still accepted by `IsLiteralNgWalk` (because `1` is never recorded on entry
from `0`), whereas the Baldacci–Mingozzi–Roberti repair `IsNgValidWalk` rejects it. -/
theorem exists_counterexample_literal_ng_entry_rule :
    ∃ (G : SimpleGraph (Fin 4)) (N : NgNeighborhood (Fin 4)) (S : Finset (Fin 4))
      (C : NonElemCycle G),
      IsValidNgNeighborhood N ∧
      (∀ v ∈ S, S ⊆ N v) ∧
      IsLiteralNgWalk N C.verts ∧
      ¬ IsNgValidWalk N C.verts ∧
      ¬ C.IsElementary := by
  have hclosed : ∀ v ∈ ({1, 2, 3} : Finset (Fin 4)),
      ({1, 2, 3} : Finset (Fin 4)) ⊆ counterexN v := by
    intro v hv; fin_cases v <;> simp_all [counterexN]
  refine ⟨counterexGraph, counterexN, {1, 2, 3}, counterexCycle, ?_, hclosed, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · change IsLiteralNgWalkFrom counterexN 0 {0} [1, 2, 3, 1]
    simp only [IsLiteralNgWalkFrom, literalNgStepMem_apply]
    refine ⟨by decide, ?_⟩
    have h01 : ¬ ((1 : Fin 4) ∈ counterexN 0 ∨ (0 : Fin 4) ∈ counterexN 1) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
    refine ⟨by decide, ?_⟩
    have h12 : (2 : Fin 4) ∈ counterexN 1 ∨ (1 : Fin 4) ∈ counterexN 2 := by decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h12 h)]
    refine ⟨by decide, ?_⟩
    have h23 : (3 : Fin 4) ∈ counterexN 2 ∨ (2 : Fin 4) ∈ counterexN 3 := by decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h23 h)]
    refine ⟨by decide, trivial⟩
  · have h := not_isNgValidWalk_revisit_within hclosed (pre := [0]) (mid := [2, 3]) (suf := [])
      (u := 1) (by decide) (by
        intro v hv
        simp only [Fin.isValue, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> decide)
    simpa [counterexCycle] using h
  · rw [NonElemCycle.isElementary_iff]
    change ¬ ([0, 1, 2, 3, 1] : List (Fin 4)).Nodup
    decide

/-- Initial `ng`-neighborhood `N_0(i) = {i, j*}` containing `i` and a closest neighbor
`j* = argmin_{j ≠ i} t i j` (or `{i}` when `V` has cardinality `1`). -/
noncomputable def initNgNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (t : V → V → ℝ) : NgNeighborhood V := fun i ↦
  if h : (Finset.univ.erase i).Nonempty then
    {i, (Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ t i j) h).choose}
  else {i}

/-- The initial closest-neighbor neighborhood assignment is valid (`∀ i, i ∈ N_0 i`). -/
theorem isValidNgNeighborhood_initNgNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (t : V → V → ℝ) : IsValidNgNeighborhood (initNgNeighborhood t) := by
  intro i; simp only [initNgNeighborhood]; split_ifs <;> simp

/-- Every initial neighborhood has cardinality at most `2`. -/
theorem card_initNgNeighborhood_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (t : V → V → ℝ) (i : V) : (initNgNeighborhood t i).card ≤ 2 := by
  simp only [initNgNeighborhood]; split_ifs
  · exact Finset.card_le_two
  · simp

/-- Whenever `V` has another vertex besides `i`, `initNgNeighborhood t i = {i, j*}` for a
closest neighbor `j* ≠ i` minimizing `t i j`. -/
theorem exists_closest_in_initNgNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (t : V → V → ℝ) {i : V} (hne : ∃ j : V, j ≠ i) :
    ∃ jstar : V, jstar ≠ i ∧ initNgNeighborhood t i = {i, jstar} ∧
      ∀ j : V, j ≠ i → t i jstar ≤ t i j := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hnonempty : (Finset.univ.erase i).Nonempty :=
    ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩⟩
  let hex := Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ t i j) hnonempty
  refine ⟨hex.choose, (Finset.mem_erase.mp hex.choose_spec.1).1, ?_, fun j hj ↦ ?_⟩
  · simp [initNgNeighborhood, hnonempty]
  · exact hex.choose_spec.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-! ### 3. Subcycle Detection, Neighborhood Expansion, and Finite Convergence -/

/-- **Subcycle Detection**: every non-duplicate-free list `l` contains a minimal repeated index
`k' < k < l.length` with `l[k'] = l[k]` whose slice `S = (l.drop k').take (k - k')` is nonempty
and duplicate-free. -/
theorem exists_subcycle_of_not_nodup {V : Type*} {l : List V} (h : ¬ l.Nodup) :
    ∃ (k' k : ℕ) (hk : k < l.length) (hk' : k' < k),
      l[k']'(Nat.lt_trans hk' hk) = l[k]'hk ∧
      ((l.drop k').take (k - k')) ≠ [] ∧
      ((l.drop k').take (k - k')).Nodup := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < l.length, ∃ (k' : ℕ) (hk' : k' < k),
      l[k']'(Nat.lt_trans hk' hk) = l[k]'hk := by
    rw [List.nodup_iff_injective_getElem] at h
    have hnot : ¬ ∀ i j : Fin l.length, l[i.1] = l[j.1] → i = j := h
    push Not at hnot
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hne⟩ := hnot
    have hne' : a ≠ b := fun heq ↦ hne (Fin.ext heq)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨b, hb, a, hlt, hab⟩
    · exact ⟨a, ha, b, hgt, hab.symm⟩
  let k := Nat.find hex
  obtain ⟨hk, k', hk', heq⟩ := Nat.find_spec hex
  have hmin : ∀ (a b : ℕ) (hab : a < b) (_ : b < k) (hb : b < l.length),
      l[a]'(Nat.lt_trans hab hb) ≠ l[b]'hb := by
    intro a b hab hbk hb hcontra
    exact Nat.find_min hex hbk ⟨hb, a, hab, hcontra⟩
  have hlenS : ((l.drop k').take (k - k')).length = k - k' := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨k', k, hk, hk', heq, ?_, ?_⟩
  · rw [← List.length_pos_iff, hlenS]; omega
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext; dsimp at hij ⊢
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin (k' + i) (k' + j) (by omega) (by omega) (by omega) hij
    · exact hmin (k' + j) (k' + i) (by omega) (by omega) (by omega) hij.symm

/-- Every non-elementary closed walk `C : NonElemCycle G` in a simple graph contains an elementary
subcycle `sub : PreCycle G` of length at least `2`. -/
theorem exists_elementary_subcycle_of_not_isElementary {V : Type*} {G : SimpleGraph V}
    {C : NonElemCycle G} (h : ¬ C.IsElementary) :
    ∃ (k' k : ℕ) (hk : k < C.verts.length) (hk' : k' < k) (sub : PreCycle G),
      C.verts[k']'(Nat.lt_trans hk' hk) = C.verts[k]'hk ∧
      sub.verts = (C.verts.drop k').take (k - k') ∧
      2 ≤ sub.verts.length := by
  obtain ⟨k', k, hk, hk', heq, hne, hnd⟩ := exists_subcycle_of_not_nodup h
  have hlenC2 : 2 ≤ C.verts.length := by omega
  have hlenS : ((C.verts.drop k').take (k - k')).length = k - k' := by
    rw [List.length_take, List.length_drop]; omega
  have h2S : 2 ≤ ((C.verts.drop k').take (k - k')).length := by
    by_contra hlt
    have hk_eq : k = k' + 1 := by omega
    have hadj := C.adj_cyclic hlenC2 ⟨k', by omega⟩
    have hmod : (k' + 1) % C.verts.length = k := by rw [← hk_eq, Nat.mod_eq_of_lt hk]
    have heq' : C.verts[k']'(by omega) =
        C.verts[(k' + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos) := by
      simpa [hmod] using heq
    rw [← heq'] at hadj
    exact G.loopless.irrefl _ hadj
  let sub : PreCycle G :=
    { verts := (C.verts.drop k').take (k - k')
      verts_ne_nil := hne
      nodup := hnd
      adj_cyclic := fun _ ⟨i, hi⟩ ↦ by
        have hi' : i < k - k' := by omega
        have hstep : G.Adj (C.verts[k' + i]'(by omega))
            (C.verts[(k' + i + 1) % C.verts.length]'(Nat.mod_lt _ C.length_pos)) :=
          C.adj_cyclic hlenC2 ⟨k' + i, by omega⟩
        have hget1 : ((C.verts.drop k').take (k - k'))[i]'hi = C.verts[k' + i]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        rw [hget1]
        by_cases hlast : i + 1 < k - k'
        · have hmodS : (i + 1) % ((C.verts.drop k').take (k - k')).length = i + 1 := by
            rw [hlenS, Nat.mod_eq_of_lt hlast]
          have hget2 : ((C.verts.drop k').take (k - k'))[(i + 1) %
              ((C.verts.drop k').take (k - k')).length]'(Nat.mod_lt _ (by omega)) =
              C.verts[k' + i + 1]'(by omega) := by
            rw [getElem_congr_idx _ _ (by omega) hmodS, List.getElem_take, List.getElem_drop]
            exact getElem_congr_idx C.verts _ _ (by omega)
          rw [hget2]
          have hmodC : (k' + i + 1) % C.verts.length = k' + i + 1 := Nat.mod_eq_of_lt (by omega)
          rwa [getElem_congr_idx C.verts _ (by omega) hmodC] at hstep
        · have hi_eq : i + 1 = k - k' := by omega
          have hmodS : (i + 1) % ((C.verts.drop k').take (k - k')).length = 0 := by
            rw [hlenS, hi_eq, Nat.mod_self]
          have hget2 : ((C.verts.drop k').take (k - k'))[(i + 1) %
              ((C.verts.drop k').take (k - k')).length]'(Nat.mod_lt _ (by omega)) =
              C.verts[k]'hk := by
            rw [getElem_congr_idx _ _ (by omega) hmodS, List.getElem_take, List.getElem_drop]
            simpa only [Nat.add_zero] using heq
          rw [hget2]
          have hmodC : (k' + i + 1) % C.verts.length = k := by
            rw [show k' + i + 1 = k by omega, Nat.mod_eq_of_lt hk]
          rwa [getElem_congr_idx C.verts _ hk hmodC] at hstep }
  exact ⟨k', k, hk, hk', sub, heq, rfl, h2S⟩

/-- Neighborhood expansion: `N(v) ← N(v) ∪ S` for every `v ∈ S`. -/
def expandNgNeighborhood {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (S : Finset V) :
    NgNeighborhood V :=
  fun v ↦ if v ∈ S then N v ∪ S else N v

lemma expandNgNeighborhood_def {V : Type*} [DecidableEq V] (N : NgNeighborhood V) (S : Finset V) :
    expandNgNeighborhood N S = fun v ↦ if v ∈ S then N v ∪ S else N v := by rfl

@[simp, grind =] lemma expandNgNeighborhood_apply {V : Type*} [DecidableEq V]
    (N : NgNeighborhood V) (S : Finset V) (v : V) :
    expandNgNeighborhood N S v = if v ∈ S then N v ∪ S else N v := by rfl

/-- Neighborhood expansion is monotone at every vertex. -/
theorem subset_expandNgNeighborhood {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    (S : Finset V) (v : V) : N v ⊆ expandNgNeighborhood N S v := by
  rw [expandNgNeighborhood_apply]; split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl

/-- Neighborhood expansion preserves validity (`∀ v, v ∈ N v`). -/
theorem isValidNgNeighborhood_expand {V : Type*} [DecidableEq V] {N : NgNeighborhood V}
    (hN : IsValidNgNeighborhood N) (S : Finset V) :
    IsValidNgNeighborhood (expandNgNeighborhood N S) :=
  fun v ↦ subset_expandNgNeighborhood N S v (hN v)

/-- After expanding on `S`, every vertex `v ∈ S` contains all of `S` in its neighborhood. -/
theorem subset_expandNgNeighborhood_of_mem {V : Type*} [DecidableEq V] (N : NgNeighborhood V)
    {S : Finset V} {v : V} (hv : v ∈ S) : S ⊆ expandNgNeighborhood N S v := by
  rw [expandNgNeighborhood_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
  exact Finset.subset_union_right

/-- Convergence potential `Φ(N) = ∑_{v ∈ V} |N(v)|`. -/
def ngNeighborhoodPotential {V : Type*} [Fintype V] (N : NgNeighborhood V) : ℕ :=
  ∑ v : V, (N v).card

lemma ngNeighborhoodPotential_def {V : Type*} [Fintype V] (N : NgNeighborhood V) :
    ngNeighborhoodPotential N = ∑ v : V, (N v).card := by rfl

/-- Expansion strictly increases `ngNeighborhoodPotential` whenever `S` is not already mutually
contained in `N`. -/
theorem ngNeighborhoodPotential_lt_expand {V : Type*} [Fintype V] [DecidableEq V]
    (N : NgNeighborhood V) {S : Finset V} (hmiss : ∃ u ∈ S, ∃ w ∈ S, w ∉ N u) :
    ngNeighborhoodPotential N < ngNeighborhoodPotential (expandNgNeighborhood N S) := by
  obtain ⟨u, huS, w, hwS, hwNu⟩ := hmiss
  rw [ngNeighborhoodPotential_def, ngNeighborhoodPotential_def]
  refine Finset.sum_lt_sum (fun v _ ↦ Finset.card_le_card (subset_expandNgNeighborhood N S v))
    ⟨u, Finset.mem_univ u, Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset (subset_expandNgNeighborhood N S u)]
  exact ⟨w, subset_expandNgNeighborhood_of_mem N huS hwS, hwNu⟩

/-- The potential `∑ v, |N(v)|` is bounded above by `|V|^2`, guaranteeing finite termination. -/
theorem ngNeighborhoodPotential_le_sq {V : Type*} [Fintype V] (N : NgNeighborhood V) :
    ngNeighborhoodPotential N ≤ (Fintype.card V) ^ 2 := by
  rw [ngNeighborhoodPotential_def, sq]
  calc ∑ v : V, (N v).card ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_le_univ (N v)
    _ = Fintype.card V * Fintype.card V := by simp

/-- Every subcycle detected inside a BMR `ng`-valid walk strictly increases the neighborhood
potential upon expansion, guaranteeing finite convergence of the refinement loop. -/
theorem ngNeighborhoodPotential_lt_expand_of_isNgValidWalk {V : Type*} [Fintype V] [DecidableEq V]
    {N : NgNeighborhood V} {l : List V} (hval : IsNgValidWalk N l)
    {k' k : ℕ} (hk : k < l.length) (hk' : k' < k)
    (heq : l[k']'(Nat.lt_trans hk' hk) = l[k]'hk) :
    ngNeighborhoodPotential N <
      ngNeighborhoodPotential (expandNgNeighborhood N ((l.drop k').take (k - k')).toFinset) := by
  let S : Finset V := ((l.drop k').take (k - k')).toFinset
  apply ngNeighborhoodPotential_lt_expand N
  by_contra hno
  push Not at hno
  have hclosed : ∀ v ∈ S, S ⊆ N v := fun v hv w hw ↦ hno v hv w hw
  let pre := l.take k'
  let mid := (l.drop (k' + 1)).take (k - k' - 1)
  let suf := l.drop (k + 1)
  let u := l[k']'(Nat.lt_trans hk' hk)
  have hsplit : l = pre ++ u :: (mid ++ u :: suf) := by
    have h1 : l = pre ++ l.drop k' := (List.take_append_drop k' l).symm
    have h2 : l.drop k' = u :: l.drop (k' + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : l.drop (k' + 1) = mid ++ (l.drop (k' + 1)).drop (k - k' - 1) :=
      (List.take_append_drop (k - k' - 1) _).symm
    have h4 : (l.drop (k' + 1)).drop (k - k' - 1) = l.drop k := by
      rw [List.drop_drop]; congr 1; omega
    have h5 : l.drop k = u :: suf := by
      rw [List.drop_eq_getElem_cons hk, ← heq]
    rw [h1, h2, h3, h4, h5]
  have huS : u ∈ S := by
    rw [List.mem_toFinset]
    have hlen : 0 < ((l.drop k').take (k - k')).length := by
      rw [List.length_take, List.length_drop]; omega
    have h0 : ((l.drop k').take (k - k'))[0]'hlen = u := by
      rw [List.getElem_take, List.getElem_drop]; simp [u]
    rw [← h0]; exact List.getElem_mem hlen
  have hmidS : ∀ v ∈ mid, v ∈ S := by
    intro v hv
    rw [List.mem_toFinset]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi' : i < k - k' - 1 := by
      rw [List.length_take, List.length_drop] at hi; omega
    have hidx : i + 1 < ((l.drop k').take (k - k')).length := by
      rw [List.length_take, List.length_drop]; omega
    have hget : ((l.drop k').take (k - k'))[i + 1]'hidx = mid[i]'hi := by
      simp only [mid, List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← hget]; exact List.getElem_mem hidx
  rw [hsplit] at hval
  exact not_isNgValidWalk_revisit_within hclosed huS hmidS hval

/-! ### 4. Relaxed Bidirectional Merge Condition (`main.tex:534–545`) -/

/-- Relaxed bidirectional merge condition under `ng`-path memory tracking:
`v ≠ s` and the tracked memory sets share at most the meeting vertex `v`. -/
def CanMergeNg {V : Type*} [DecidableEq V] (s v : V) (M_a M_b : Finset V) : Prop :=
  v ≠ s ∧ M_a ∩ M_b ⊆ {v}

lemma canMergeNg_def {V : Type*} [DecidableEq V] (s v : V) (M_a M_b : Finset V) :
    CanMergeNg s v M_a M_b = (v ≠ s ∧ M_a ∩ M_b ⊆ {v}) := by rfl

@[simp, grind =] lemma canMergeNg_iff {V : Type*} [DecidableEq V] {s v : V}
    {M_a M_b : Finset V} : CanMergeNg s v M_a M_b ↔ v ≠ s ∧ M_a ∩ M_b ⊆ {v} := by rfl

/-- Every elementary mergeable pair (`N_a ∩ N_b = {v}`) with tracked subsets `M_a ⊆ N_a` and
`M_b ⊆ N_b` satisfies `CanMergeNg s v M_a M_b`. -/
theorem canMergeNg_of_elementary_inter {V : Type*} [DecidableEq V] {s v : V}
    {N_a N_b M_a M_b : Finset V} (hne : v ≠ s) (helem : N_a ∩ N_b = {v})
    (hMa : M_a ⊆ N_a) (hMb : M_b ⊆ N_b) : CanMergeNg s v M_a M_b := by
  refine ⟨hne, ?_⟩
  rw [← helem]
  exact Finset.inter_subset_inter hMa hMb

/-- If the relaxed merge condition `M_a ∩ M_b ⊆ {v}` fails, then the underlying visited sets
`N_a` and `N_b` share a node distinct from `v` (genuine non-elementary overlap). -/
theorem exists_other_overlap_of_not_inter_subset {V : Type*} [DecidableEq V] {v : V}
    {N_a N_b M_a M_b : Finset V} (hMa : M_a ⊆ N_a) (hMb : M_b ⊆ N_b)
    (hnot : ¬ (M_a ∩ M_b ⊆ {v})) : ∃ w : V, w ≠ v ∧ w ∈ N_a ∧ w ∈ N_b := by
  rw [Finset.not_subset] at hnot
  obtain ⟨w, hw_inter, hwnot⟩ := hnot
  rw [Finset.mem_inter] at hw_inter
  rw [Finset.mem_singleton] at hwnot
  exact ⟨w, hwnot, hMa hw_inter.1, hMb hw_inter.2⟩

/-- When the meeting node `v` is tracked in both halves, `CanMergeNg` coincides with the exact
elementary merge condition `M_a ∩ M_b = {v}`. -/
theorem canMergeNg_iff_eq_singleton_of_mem {V : Type*} [DecidableEq V] {s v : V}
    {M_a M_b : Finset V} (hva : v ∈ M_a) (hvb : v ∈ M_b) :
    CanMergeNg s v M_a M_b ↔ v ≠ s ∧ M_a ∩ M_b = {v} := by
  rw [canMergeNg_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub ↦ Finset.Subset.antisymm hsub ?_, fun heq ↦ heq.subset⟩
  exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hva, hvb⟩)

/-! ### 5. Exact & Symmetry-Broken Lagrangian Lower Bound (`main.tex:529–533, 816–818`) -/

section LagrangianBound
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t : V → V → ℝ} {q : V → ℝ}

/-- Lagrangian lower bound `LB_{lg}(π, z) = ∑_{i ∈ V} π_i + ∑_{s ∈ V} min 0 (z s)`. -/
def lagrangianLowerBound (π z : V → ℝ) : ℝ :=
  (∑ i : V, π i) + ∑ s : V, min 0 (z s)

omit [DecidableEq V] in
lemma lagrangianLowerBound_def (π z : V → ℝ) :
    lagrangianLowerBound π z = (∑ i : V, π i) + ∑ s : V, min 0 (z s) := by rfl

omit [DecidableEq V] in
@[simp, grind =] lemma lagrangianLowerBound_apply (π z : V → ℝ) :
    lagrangianLowerBound π z = (∑ i : V, π i) + ∑ s : V, min 0 (z s) := by rfl

/-- **Symmetry-Broken Lagrangian Lower Bound Theorem**: for any primal-feasible `(MP)` vector `x`,
any dual vector `π`, any canonical vertex selector `rep C ∈ C.1.nodes`, and any per-node lower
bounds `z (rep C) ≤ reducedCost π C.1`, we have `lagrangianLowerBound π z ≤ (fun _ ↦ 1) ⬝ᵥ x`. -/
theorem lagrangianLowerBound_le_mp_obj_of_canonical {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (π z : V → ℝ) (rep : FeasibleCycle G t q → V)
    (hrep : ∀ C : FeasibleCycle G t q, rep C ∈ C.1.nodes)
    (hz : ∀ C : FeasibleCycle G t q, z (rep C) ≤ reducedCost π C.1) :
    lagrangianLowerBound π z ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hpi : (∑ i : V, π i) = ∑ C : FeasibleCycle G t q,
      (∑ i : V, cycleIncidence i C.1 * π i) * x C := by
    calc ∑ i : V, π i
        = ∑ i : V, (∑ C : FeasibleCycle G t q, cycleIncidence i C.1 * x C) * π i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow := congrFun hx.mulVec_eq i
          simpa [Matrix.mulVec, dotProduct, mpMatrix_apply] using (one_mul (π i)).symm.trans
            (congrArg (· * π i) hrow.symm)
      _ = ∑ i : V, ∑ C : FeasibleCycle G t q, cycleIncidence i C.1 * π i * x C := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun C _ ↦ by ring
      _ = ∑ C : FeasibleCycle G t q, ∑ i : V, cycleIncidence i C.1 * π i * x C :=
          Finset.sum_comm
      _ = ∑ C : FeasibleCycle G t q, (∑ i : V, cycleIncidence i C.1 * π i) * x C := by
          refine Finset.sum_congr rfl fun C _ ↦ (Finset.sum_mul ..).symm
  have hdiff : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x - ∑ i : V, π i =
      ∑ C : FeasibleCycle G t q, reducedCost π C.1 * x C := by
    rw [hpi, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [reducedCost_eq_one_sub_sum_incidence]; ring
  have hstep1 : (∑ C : FeasibleCycle G t q, min 0 (z (rep C)) * x C) ≤
      ∑ C : FeasibleCycle G t q, reducedCost π C.1 * x C :=
    Finset.sum_le_sum fun C _ ↦
      mul_le_mul_of_nonneg_right ((min_le_right 0 (z (rep C))).trans (hz C)) (hx.nonneg C)
  have hfiber : (∑ C : FeasibleCycle G t q, min 0 (z (rep C)) * x C) =
      ∑ s : V, min 0 (z s) *
        (∑ C ∈ Finset.univ.filter (fun C : FeasibleCycle G t q ↦ rep C = s), x C) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := rep) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [(Finset.mem_filter.mp hC).2]
  have hstep2 : (∑ s : V, min 0 (z s)) ≤
      ∑ s : V, min 0 (z s) *
        (∑ C ∈ Finset.univ.filter (fun C : FeasibleCycle G t q ↦ rep C = s), x C) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hsum_le : (∑ C ∈ Finset.univ.filter (fun C : FeasibleCycle G t q ↦ rep C = s), x C) ≤
        1 := by
      have hrow := congrFun hx.mulVec_eq s
      calc ∑ C ∈ Finset.univ.filter (fun C : FeasibleCycle G t q ↦ rep C = s), x C
          = ∑ C ∈ Finset.univ.filter (fun C : FeasibleCycle G t q ↦ rep C = s),
              cycleIncidence s C.1 * x C := by
            refine Finset.sum_congr rfl fun C hC ↦ ?_
            have hs : s ∈ C.1.nodes := (Finset.mem_filter.mp hC).2 ▸ hrep C
            rw [cycleIncidence_of_mem hs, one_mul]
        _ ≤ ∑ C : FeasibleCycle G t q, cycleIncidence s C.1 * x C :=
            Finset.sum_le_univ_sum_of_nonneg fun C ↦
              mul_nonneg (cycleIncidence_nonneg s C.1) (hx.nonneg C)
        _ = 1 := by simpa [Matrix.mulVec, dotProduct, mpMatrix_apply] using hrow
    have hmul := mul_le_mul_of_nonpos_left hsum_le (min_le_left 0 (z s))
    simpa only [mul_one] using hmul
  rw [lagrangianLowerBound_apply]
  linarith

/-- **Exact Lagrangian Lower Bound Theorem (`main.tex:532, 817`)**: if `z s ≤ reducedCost π C.1`
for every feasible cycle `C` visiting `s` (e.g. from exact or `ng`-relaxed per-node pricing), then
`lagrangianLowerBound π z ≤ (fun _ ↦ 1) ⬝ᵥ x` for every primal-feasible `(MP)` vector `x`. -/
theorem lagrangianLowerBound_le_mp_obj {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (π z : V → ℝ)
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes → z s ≤ reducedCost π C.1) :
    lagrangianLowerBound π z ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
  let rep : FeasibleCycle G t q → V := fun C ↦ C.1.nodes_nonempty.choose
  have hrep : ∀ C : FeasibleCycle G t q, rep C ∈ C.1.nodes := fun C ↦ C.1.nodes_nonempty.choose_spec
  exact lagrangianLowerBound_le_mp_obj_of_canonical hx π z rep hrep fun C ↦ hz (rep C) C (hrep C)

/-- Lagrangian lower bound from any per-node non-elementary relaxation family `S s`. -/
theorem lagrangianLowerBound_le_mp_obj_of_relaxation {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (π z : V → ℝ) (S : V → Set (NonElemCycle G))
    (hsub : ∀ s : V, ∀ c : PreCycle G, (ElementaryCycle.mk c).IsLengthFeasible t q →
      s ∈ (ElementaryCycle.mk c).nodes → c.toNonElemCycle ∈ S s)
    (hz : ∀ s : V, ∀ C ∈ S s, z s ≤ C.reducedCost π) :
    lagrangianLowerBound π z ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x :=
  lagrangianLowerBound_le_mp_obj hx π z fun s _ hs ↦
    le_reducedCost_of_node_relaxation (hsub s) (hz s) hs

/-- `(RMP)` form of the Lagrangian lower bound: whenever `z*_RMP = (fun _ ↦ 1) ⬝ᵥ x_rmp = ∑ i, π i`
from an optimal `(RMP)` primal-dual pair `(x_rmp, π)`, we have
`z*_RMP + ∑ s, min 0 (z s) ≤ (fun _ ↦ 1) ⬝ᵥ x` for every `(MP)`-feasible `x`. -/
theorem lagrangianLowerBound_le_rmp_dual {Ω' : Finset (FeasibleCycle G t q)}
    {x_rmp : Ω' → ℝ} {π z : V → ℝ} {x : FeasibleCycle G t q → ℝ}
    (hrmp_x : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) x_rmp)
    (hrmp_π : LinearProgramming.IsDualOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) π)
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes → z s ≤ reducedCost π C.1) :
    ((fun _ ↦ (1 : ℝ)) ⬝ᵥ x_rmp) + ∑ s : V, min 0 (z s) ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
  obtain ⟨π', hπ', heq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hrmp_x
  have hobj : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_rmp = ∑ i : V, π i := by
    have hdot : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_rmp = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π := by
      rw [← heq]
      exact le_antisymm (hrmp_π.dotProduct_le hπ'.isDualFeasible)
        (hπ'.dotProduct_le hrmp_π.isDualFeasible)
    simpa [dotProduct] using hdot
  rw [hobj]
  exact lagrangianLowerBound_le_mp_obj hx π z hz

/-- Integer ceiling lower bound (`main.tex:818`): for every cycle partition `P`,
`⌈lagrangianLowerBound π z⌉ ≤ (P.card : ℤ)`. -/
theorem ceil_lagrangianLowerBound_le_card_of_isCyclePartition {π z : V → ℝ}
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P)
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes → z s ≤ reducedCost π C.1) :
    ⌈lagrangianLowerBound π z⌉ ≤ (P.card : ℤ) := by
  rw [Int.ceil_le]
  have hle := lagrangianLowerBound_le_mp_obj
    (isSPBinaryFeasible_iff.mp (isSPBinaryFeasible_cyclePartitionIndicator hP)).1 π z hz
  rw [dotProduct_one_cyclePartitionIndicator] at hle
  exact_mod_cast hle

/-- Symmetry-broken integer ceiling lower bound for every combinatorial cycle partition `P`. -/
theorem ceil_lagrangianLowerBound_le_card_of_isCyclePartition_of_canonical {π z : V → ℝ}
    (rep : FeasibleCycle G t q → V) (hrep : ∀ C : FeasibleCycle G t q, rep C ∈ C.1.nodes)
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P)
    (hz : ∀ C : FeasibleCycle G t q, z (rep C) ≤ reducedCost π C.1) :
    ⌈lagrangianLowerBound π z⌉ ≤ (P.card : ℤ) := by
  rw [Int.ceil_le]
  have hle := lagrangianLowerBound_le_mp_obj_of_canonical
    (isSPBinaryFeasible_iff.mp (isSPBinaryFeasible_cyclePartitionIndicator hP)).1 π z rep hrep hz
  rw [dotProduct_one_cyclePartitionIndicator] at hle
  exact_mod_cast hle

end LagrangianBound

/-! ### 6. Greedy Pricing Heuristic (`\label{greedy-heur}`, `main.tex:546–559`) -/

section GreedyHeuristic
variable {V : Type*} {G : SimpleGraph V}

/-- Cyclic rotation of a rooted `PreCycle G` by `n` positions, preserving its `ElementaryCycle`. -/
def PreCycle.rotate (c : PreCycle G) (n : ℕ) : PreCycle G where
  verts := c.verts.rotate n
  verts_ne_nil := by rw [← List.length_pos_iff, List.length_rotate]; exact c.length_pos
  nodup := List.nodup_rotate.mpr c.nodup
  adj_cyclic h2 := fun ⟨k, hk⟩ ↦ by
    have hlen : (c.verts.rotate n).length = c.verts.length := List.length_rotate c.verts n
    have hpos : 0 < c.verts.length := c.length_pos
    have hk' : k < c.verts.length := hlen ▸ hk
    have hk1 : (k + 1) % (c.verts.rotate n).length < (c.verts.rotate n).length :=
      Nat.mod_lt _ (by omega)
    rw [List.getElem_rotate c.verts n k hk, List.getElem_rotate c.verts n _ hk1]
    have hmod : ((k + 1) % (c.verts.rotate n).length + n) % c.verts.length =
        ((k + n) % c.verts.length + 1) % c.verts.length := by
      rw [hlen, Nat.mod_add_mod, show k + 1 + n = (k + n) + 1 by omega,
        ← Nat.mod_add_mod (k + n) c.verts.length 1]
    have hadj := c.adj_cyclic (hlen ▸ h2) ⟨(k + n) % c.verts.length, Nat.mod_lt _ hpos⟩
    have hcongr : ∀ {a b : ℕ} (ha : a < c.verts.length) (hb : b < c.verts.length),
        a = b → c.verts[a]'ha = c.verts[b]'hb := fun _ _ h ↦ by subst h; rfl
    rwa [hcongr _ _ hmod]

@[simp, grind =] lemma PreCycle.rotate_verts (c : PreCycle G) (n : ℕ) :
    (c.rotate n).verts = c.verts.rotate n := by rfl

/-- Rotating a `PreCycle` represents the exact same undirected `ElementaryCycle`. -/
theorem PreCycle.mk_rotate (c : PreCycle G) (n : ℕ) :
    ElementaryCycle.mk (c.rotate n) = ElementaryCycle.mk c := by
  rw [ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_iff]
  exact Or.inl (List.IsRotated.symm ⟨n, rfl⟩)

/-- Removing any vertex `u ∈ C.nodes` changes reduced cost by `+ π u`. -/
theorem reducedCost_of_nodes_erase [DecidableEq V] {π : V → ℝ} {C C' : ElementaryCycle G} {u : V}
    (hu : u ∈ C.nodes) (hnodes : C'.nodes = C.nodes.erase u) :
    reducedCost π C' = reducedCost π C + π u := by
  rw [reducedCost_apply, reducedCost_apply, hnodes]
  have hsum := Finset.add_sum_erase C.nodes π hu
  linarith

/-- Removing a negative-dual vertex (`π u < 0`) strictly decreases the reduced cost. -/
theorem reducedCost_lt_of_nodes_erase [DecidableEq V] {π : V → ℝ} {C C' : ElementaryCycle G}
    {u : V} (hu : u ∈ C.nodes) (hnodes : C'.nodes = C.nodes.erase u) (hneg : π u < 0) :
    reducedCost π C' < reducedCost π C := by
  rw [reducedCost_of_nodes_erase hu hnodes]; linarith

/-- Explicit removal of the vertex at index `k` from a rooted cycle `c` with `2 ≤ c.verts.length`,
given the shortcut edge between its predecessor and successor when `3 ≤ c.verts.length`. -/
def PreCycle.removeAt (c : PreCycle G) (h2 : 2 ≤ c.verts.length) (k : Fin c.verts.length)
    (hshort : 3 ≤ c.verts.length →
      G.Adj
        (c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) : PreCycle G :=
  let r := c.rotate k.1
  have hrlen : r.verts.length = c.verts.length := List.length_rotate c.verts k.1
  { verts := r.verts.tail
    verts_ne_nil := by rw [← List.length_pos_iff, List.length_tail, hrlen]; omega
    nodup := r.nodup.tail
    adj_cyclic := fun ht2 ⟨i, hi⟩ ↦ by
      have hlen_tail : r.verts.tail.length = c.verts.length - 1 := by
        rw [List.length_tail, hrlen]
      have h3 : 3 ≤ c.verts.length := by omega
      have hget : ∀ (j : ℕ) (hj : j < r.verts.tail.length),
          r.verts.tail[j]'hj = r.verts[j + 1]'(by omega) := fun j hj ↦ List.getElem_tail hj
      rw [hget i hi]
      by_cases hlast : i + 1 < r.verts.tail.length
      · have hget2 : r.verts.tail[(i + 1) % r.verts.tail.length]'(Nat.mod_lt _ (by omega)) =
            r.verts[i + 2]'(by omega) := by
          rw [hget]
          congr 1
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hget2]
        have hadj := r.adj_cyclic (by omega) ⟨i + 1, by omega⟩
        have hmodr : (i + 1 + 1) % r.verts.length = i + 2 := Nat.mod_eq_of_lt (by omega)
        simpa [hmodr] using hadj
      · have hi_eq : i = c.verts.length - 2 := by omega
        have hget2 : r.verts.tail[(i + 1) % r.verts.tail.length]'(Nat.mod_lt _ (by omega)) =
            r.verts[1]'(by omega) := by
          rw [hget]
          congr 1
          rw [show i + 1 = r.verts.tail.length by omega, Nat.mod_self]
        rw [hget2]
        have heq1 : r.verts[i + 1]'(by omega) =
            c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) := by
          simp only [r, PreCycle.rotate_verts, List.getElem_rotate]
          congr 1; congr 1; omega
        have heq2 : r.verts[1]'(by omega) =
            c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) := by
          simp only [r, PreCycle.rotate_verts, List.getElem_rotate]
          congr 1; congr 1; omega
        rw [heq1, heq2]
        exact hshort h3 }

/-- Removing index `k` erases `c.verts[k]` from the cycle's node set. -/
theorem PreCycle.nodes_removeAt [DecidableEq V] (c : PreCycle G) (h2 : 2 ≤ c.verts.length)
    (k : Fin c.verts.length)
    (hshort : 3 ≤ c.verts.length →
      G.Adj
        (c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    (ElementaryCycle.mk (c.removeAt h2 k hshort)).nodes =
      (ElementaryCycle.mk c).nodes.erase (c.verts[k.1]) := by
  let r := c.rotate k.1
  have hr_mk : (ElementaryCycle.mk r).nodes = (ElementaryCycle.mk c).nodes :=
    congrArg ElementaryCycle.nodes (c.mk_rotate k.1)
  have hhead : r.verts[0]'(r.length_pos) = c.verts[k.1] := by
    simp only [r, PreCycle.rotate_verts, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt k.2]
  have hrcons : r.verts = c.verts[k.1] :: r.verts.tail := by
    cases hv : r.verts with
    | nil => exact absurd hv r.verts_ne_nil
    | cons a t =>
      simp only [List.tail_cons]
      have ha : a = c.verts[k.1] := by
        simpa [hv] using hhead
      rw [ha]
  have hnotmem : c.verts[k.1] ∉ r.verts.tail := (List.nodup_cons.mp (hrcons ▸ r.nodup)).1
  rw [← hr_mk, ElementaryCycle.nodes_mk, ElementaryCycle.nodes_mk]
  change r.verts.tail.toFinset = r.verts.toFinset.erase (c.verts[k.1])
  rw [hrcons, List.tail_cons, List.toFinset_cons, Finset.erase_insert (by simpa using hnotmem)]

/-- Removing index `k` increases reduced cost by `+ π (c.verts[k])`. -/
theorem PreCycle.reducedCost_removeAt [DecidableEq V] (π : V → ℝ) (c : PreCycle G)
    (h2 : 2 ≤ c.verts.length) (k : Fin c.verts.length)
    (hshort : 3 ≤ c.verts.length →
      G.Adj
        (c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    reducedCost π (ElementaryCycle.mk (c.removeAt h2 k hshort)) =
      reducedCost π (ElementaryCycle.mk c) + π (c.verts[k.1]) :=
  reducedCost_of_nodes_erase (ElementaryCycle.mem_nodes_mk.mpr (List.getElem_mem k.2))
    (c.nodes_removeAt h2 k hshort)

/-- Removing a negative-dual vertex strictly lowers the reduced cost. -/
theorem PreCycle.reducedCost_removeAt_lt [DecidableEq V] {π : V → ℝ} (c : PreCycle G)
    (h2 : 2 ≤ c.verts.length) (k : Fin c.verts.length)
    (hshort : 3 ≤ c.verts.length →
      G.Adj
        (c.verts[(k.1 + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
        (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)))
    (hneg : π (c.verts[k.1]) < 0) :
    reducedCost π (ElementaryCycle.mk (c.removeAt h2 k hshort)) <
      reducedCost π (ElementaryCycle.mk c) := by
  rw [c.reducedCost_removeAt π h2 k hshort]; linarith

/-- Explicit insertion of a fresh vertex `u ∉ c.verts` immediately after index `k` (between
`a = c.verts[k]` and `b = c.verts[(k + 1) % L]`), given edges `G.Adj a u` and `G.Adj u b`. -/
def PreCycle.insertAfter (c : PreCycle G) (k : Fin c.verts.length) (u : V)
    (hu : u ∉ c.verts)
    (h₁ : G.Adj (c.verts[k.1]) u)
    (h₂ : G.Adj u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    PreCycle G :=
  let r := c.rotate (k.1 + 1)
  have hrlen : r.verts.length = c.verts.length := List.length_rotate c.verts (k.1 + 1)
  { verts := u :: r.verts
    verts_ne_nil := List.cons_ne_nil _ _
    nodup := List.nodup_cons.mpr ⟨by simpa [r, PreCycle.rotate_verts, List.mem_rotate] using hu,
      r.nodup⟩
    adj_cyclic := fun _ ⟨i, hi⟩ ↦ by
      have hlen : (u :: r.verts).length = c.verts.length + 1 := by simp [hrlen]
      match i with
      | 0 =>
        have hmod : (0 + 1) % (u :: r.verts).length = 1 := Nat.mod_eq_of_lt (by omega)
        have hget0 : (u :: r.verts)[0]'hi = u := rfl
        have hget1 : (u :: r.verts)[(0 + 1) % (u :: r.verts).length]'(Nat.mod_lt _ (by omega)) =
            c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) := by
          rw [getElem_congr_idx (u :: r.verts) _ (by omega) hmod]
          simp only [List.getElem_cons_succ, r, PreCycle.rotate_verts, List.getElem_rotate,
            Nat.zero_add]
        rw [hget0, hget1]
        exact h₂
      | i + 1 =>
        by_cases hlast : i + 1 < c.verts.length
        · have hmod : (i + 1 + 1) % (u :: r.verts).length = i + 2 := Nat.mod_eq_of_lt (by omega)
          have hget1 : (u :: r.verts)[i + 1]'hi = r.verts[i]'(by omega) := rfl
          have hget2 : (u :: r.verts)[(i + 1 + 1) % (u :: r.verts).length]'(Nat.mod_lt _
              (by omega)) = r.verts[i + 1]'(by omega) := by
            simp only [hmod, List.getElem_cons_succ]
          rw [hget1, hget2]
          have hadj := r.adj_cyclic (by omega) ⟨i, by omega⟩
          have hmodr : (i + 1) % r.verts.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmodr] using hadj
        · have hi_eq : i = c.verts.length - 1 := by omega
          have hmod : (i + 1 + 1) % (u :: r.verts).length = 0 := by
            rw [show i + 1 + 1 = (u :: r.verts).length by omega, Nat.mod_self]
          have hget1 : (u :: r.verts)[i + 1]'hi = c.verts[k.1] := by
            simp only [List.getElem_cons_succ, r, PreCycle.rotate_verts, List.getElem_rotate]
            have hidx : (i + (k.1 + 1)) % c.verts.length = k.1 := by
              rw [show i + (k.1 + 1) = k.1 + c.verts.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
            have hcongr : ∀ {a b : ℕ} (ha : a < c.verts.length) (hb : b < c.verts.length),
                a = b → c.verts[a]'ha = c.verts[b]'hb := fun _ _ h ↦ by subst h; rfl
            exact hcongr _ _ hidx
          have hget2 : (u :: r.verts)[(i + 1 + 1) % (u :: r.verts).length]'(Nat.mod_lt _
              (by omega)) = u := by
            simp only [hmod, List.getElem_cons_zero]
          rw [hget1, hget2]
          exact h₁ }

/-- Inserting `u` into `c` adds `u` to the cycle's vertex set (`C'.nodes = insert u C.nodes`). -/
theorem PreCycle.nodes_insertAfter [DecidableEq V] (c : PreCycle G) (k : Fin c.verts.length)
    (u : V) (hu : u ∉ c.verts)
    (h₁ : G.Adj (c.verts[k.1]) u)
    (h₂ : G.Adj u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    (ElementaryCycle.mk (c.insertAfter k u hu h₁ h₂)).nodes =
      insert u (ElementaryCycle.mk c).nodes := by
  have hr_mk : (ElementaryCycle.mk (c.rotate (k.1 + 1))).nodes = (ElementaryCycle.mk c).nodes :=
    congrArg ElementaryCycle.nodes (c.mk_rotate (k.1 + 1))
  rw [← hr_mk, ElementaryCycle.nodes_mk, ElementaryCycle.nodes_mk]
  change (u :: (c.rotate (k.1 + 1)).verts).toFinset = insert u (c.rotate (k.1 + 1)).verts.toFinset
  rw [List.toFinset_cons]

/-- Inserting `u` between adjacent `a = c.verts[k]` and `b = c.verts[(k + 1) % L]` in a cycle
with `|c| ≥ 2` under symmetric travel times changes total travel time by
`- t a b + t a u + t u b`. -/
theorem PreCycle.travelTime_insertAfter_of_symm {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x)
    (c : PreCycle G) (h2 : 2 ≤ c.verts.length) (k : Fin c.verts.length) (u : V)
    (hu : u ∉ c.verts) (h₁ : G.Adj (c.verts[k.1]) u)
    (h₂ : G.Adj u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    (ElementaryCycle.mk (c.insertAfter k u hu h₁ h₂)).travelTime t =
      (ElementaryCycle.mk c).travelTime t -
        t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) +
        t (c.verts[k.1]) u +
        t u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  let r := c.rotate (k.1 + 1)
  let c' := c.insertAfter k u hu h₁ h₂
  have hrlen : r.verts.length = c.verts.length := List.length_rotate c.verts (k.1 + 1)
  have hc'verts : c'.verts = u :: r.verts := rfl
  have hc'len : c'.verts.length = r.verts.length + 1 := by simp [hc'verts]
  have hr0 : r.verts[0]'(by omega) =
      c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) := by
    simp only [r, PreCycle.rotate_verts, List.getElem_rotate, Nat.zero_add]
  have hr_last : r.verts[r.verts.length - 1]'(by omega) = c.verts[k.1] := by
    simp only [r, PreCycle.rotate_verts, List.getElem_rotate]
    have hidx : (r.verts.length - 1 + (k.1 + 1)) % c.verts.length = k.1 := by
      rw [show r.verts.length - 1 + (k.1 + 1) = k.1 + c.verts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    have hcongr : ∀ {a b : ℕ} (ha : a < c.verts.length) (hb : b < c.verts.length),
        a = b → c.verts[a]'ha = c.verts[b]'hb := fun _ _ h ↦ by subst h; rfl
    exact hcongr _ _ hidx
  have htr_r : (ElementaryCycle.mk r).travelTime t = (ElementaryCycle.mk c).travelTime t :=
    congrArg (ElementaryCycle.travelTime t) (c.mk_rotate (k.1 + 1))
  rw [← htr_r]
  rw [ElementaryCycle.travelTime_mk_of_symm ht c', ElementaryCycle.travelTime_mk_of_symm ht r]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  let f : Fin r.verts.length → ℝ := fun i ↦
    t (r.verts[i.1]) (r.verts[(i.1 + 1) % r.verts.length]'(Nat.mod_lt _ r.length_pos))
  let g : Fin c'.verts.length → ℝ := fun i ↦
    t (c'.verts[i.1]) (c'.verts[(i.1 + 1) % c'.verts.length]'(Nat.mod_lt _ c'.length_pos))
  change (∑ i : Fin c'.verts.length, g i) =
    (∑ i : Fin r.verts.length, f i) -
      t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) +
      t (c.verts[k.1]) u +
      t u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
  have hsum_c' : (∑ i : Fin c'.verts.length, g i) =
      g ⟨0, by omega⟩ + ∑ j : Fin r.verts.length, g ⟨j.1 + 1, by omega⟩ := by
    have hcast : (∑ i : Fin c'.verts.length, g i) =
        ∑ i : Fin (r.verts.length + 1), g ⟨i.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hc'len) _ _ fun i ↦ rfl
    rw [hcast, Fin.sum_univ_succ]
    rfl
  have hg0 : g ⟨0, by omega⟩ =
      t u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
    dsimp only [g]
    have hmod : (0 + 1) % c'.verts.length = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : c'.verts[0]'(by omega) = u := by simp [hc'verts]
    have h2' : c'.verts[(0 + 1) % c'.verts.length]'(Nat.mod_lt _ c'.length_pos) =
        r.verts[0]'(by omega) := by
      rw [getElem_congr_idx c'.verts _ (by omega) hmod]
      simp [hc'verts]
    rw [h1, h2', hr0]
  have hlast_idx : r.verts.length - 1 < r.verts.length := by omega
  let lastFin : Fin r.verts.length := ⟨r.verts.length - 1, hlast_idx⟩
  have hsum_diff : (∑ j : Fin r.verts.length, g ⟨j.1 + 1, by omega⟩) -
      (∑ j : Fin r.verts.length, f j) =
      g ⟨lastFin.1 + 1, by omega⟩ - f lastFin := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single lastFin (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hjlt : j.1 + 1 < r.verts.length := by
      have : j.1 ≠ r.verts.length - 1 := fun heq ↦ hj (Fin.ext heq)
      omega
    have hgf : g ⟨j.1 + 1, by omega⟩ = f j := by
      dsimp only [g, f]
      have hmod1 : (j.1 + 1 + 1) % c'.verts.length = j.1 + 2 := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (j.1 + 1) % r.verts.length = j.1 + 1 := Nat.mod_eq_of_lt hjlt
      rw [getElem_congr_idx c'.verts _ (by omega) hmod1,
        getElem_congr_idx r.verts _ (by omega) hmod2]
      simp only [hc'verts, List.getElem_cons_succ]
    rw [hgf, sub_self]
  have hg_last : g ⟨lastFin.1 + 1, by omega⟩ = t (c.verts[k.1]) u := by
    dsimp only [g, lastFin]
    have hmod : (r.verts.length - 1 + 1 + 1) % c'.verts.length = 0 := by
      rw [show r.verts.length - 1 + 1 + 1 = c'.verts.length by omega, Nat.mod_self]
    have h1 : c'.verts[r.verts.length - 1 + 1]'(by omega) =
        r.verts[r.verts.length - 1]'(by omega) := by simp [hc'verts]
    have h2' : c'.verts[(r.verts.length - 1 + 1 + 1) % c'.verts.length]'(Nat.mod_lt _
        c'.length_pos) = u := by
      rw [getElem_congr_idx c'.verts _ (by omega) hmod]
      simp [hc'verts]
    rw [h1, h2', hr_last]
  have hf_last : f lastFin =
      t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
    dsimp only [f, lastFin]
    have hmod : (r.verts.length - 1 + 1) % r.verts.length = 0 := by
      rw [show r.verts.length - 1 + 1 = r.verts.length by omega, Nat.mod_self]
    have h2' : r.verts[(r.verts.length - 1 + 1) % r.verts.length]'(Nat.mod_lt _ r.length_pos) =
        r.verts[0]'(by omega) := by
      have hcongr : ∀ {a b : ℕ} (ha : a < r.verts.length) (hb : b < r.verts.length),
          a = b → r.verts[a]'ha = r.verts[b]'hb := fun _ _ h ↦ by subst h; rfl
      exact hcongr _ _ hmod
    rw [h2', hr_last, hr0]
  linarith

/-- Inserting `u ∉ c.verts` decreases reduced cost by `π u`. -/
theorem PreCycle.reducedCost_insertAfter [DecidableEq V] (π : V → ℝ) (c : PreCycle G)
    (k : Fin c.verts.length) (u : V) (hu : u ∉ c.verts)
    (h₁ : G.Adj (c.verts[k.1]) u)
    (h₂ : G.Adj u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) :
    reducedCost π (ElementaryCycle.mk (c.insertAfter k u hu h₁ h₂)) =
      reducedCost π (ElementaryCycle.mk c) - π u := by
  rw [reducedCost_apply, reducedCost_apply, c.nodes_insertAfter k u hu h₁ h₂]
  have hnotmem : u ∉ (ElementaryCycle.mk c).nodes := by
    rwa [ElementaryCycle.mem_nodes_mk]
  rw [Finset.sum_insert hnotmem]
  ring

/-- Inserting a positive-dual vertex (`0 < π u`) strictly improves the reduced cost. -/
theorem PreCycle.reducedCost_insertAfter_lt [DecidableEq V] {π : V → ℝ} (c : PreCycle G)
    (k : Fin c.verts.length) (u : V) (hu : u ∉ c.verts)
    (h₁ : G.Adj (c.verts[k.1]) u)
    (h₂ : G.Adj u (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)))
    (hpos : 0 < π u) :
    reducedCost π (ElementaryCycle.mk (c.insertAfter k u hu h₁ h₂)) <
      reducedCost π (ElementaryCycle.mk c) := by
  rw [c.reducedCost_insertAfter π k u hu h₁ h₂]; linarith

/-- **Greedy Pricing Heuristic Soundness**: any length-feasible cycle `C` returned with
`reducedCost π C.1 < 0` against a `(DRMP)`-feasible dual `π` on `Ω'` is a genuinely new column
(`C ∉ Ω'`) that certifies `(MP)` dual infeasibility. -/
theorem greedy_neg_reducedCost_sound [Fintype V] [DecidableEq V] {t : V → V → ℝ} {q π : V → ℝ}
    {Ω' : Finset (FeasibleCycle G t q)}
    (hπ : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π)
    {C : FeasibleCycle G t q} (hneg : reducedCost π C.1 < 0) :
    C ∉ Ω' ∧ ¬ LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π := by
  refine ⟨fun hmem ↦ ?_, not_isDualFeasible_mpMatrix_of_neg_reducedCost hneg⟩
  have hnonneg := (isDualFeasible_rmpMatrix_iff_reducedCost_nonneg.mp hπ) C hmem
  linarith

end GreedyHeuristic

end Papers.arxiv_2607_15837
