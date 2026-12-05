module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CslibFrontier.Algorithms.Lean.Submodular.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Group Closeness Centrality Maximization

This module formalizes Section 2 (`sec:preliminaries`, `main.tex:123-167`) and the dominating-vertex
reduction of Section 3.1 / 4.2 (`main.tex:248-254, 344-347, 682-683`) of Christian Schulz, Jakob
Ternes, and Henning Woydt, *Advances in Exact and Approximate Group Closeness Centrality
Maximization* (`arXiv:2603.25642`).

## Main definitions

* `closedNeighborSet`: closed neighborhood $N[v] = N(v) \cup \{v\}$.
* `Dominates`: vertex domination relation $N[v] \subseteq N[u]$.
* `IsDominatedSet`: dominated vertex set $D \subseteq V$ whose elements are each dominated by some
  vertex in $V \setminus D$.
* `distToSet`: minimum shortest-path distance
  $\mathrm{dist}(u, S) = \min_{s \in S} \mathrm{dist}(u, s)$.
* `eccentricity`: finite vertex eccentricity $\mathrm{ecc}(v) = \max_{u \in V} \mathrm{dist}(u, v)$.
* `groupFarness`: group farness $f(S) = \sum_{u \in V} \mathrm{dist}(u, S)$.
* `vertexCloseness`, `groupCloseness`, `groupClosenessConst`: individual closeness centrality
  (Eq. (1), `main.tex:143`), normalized group closeness centrality (Eq. (2), `main.tex:149`), and
  constant-numerator group closeness centrality $c_x(S) = x / f(S)$ (`main.tex:154, 808`).
* `IsOptimalGCCM`: global optimality for the Group Closeness Centrality Maximization (GCCM) problem.

## Main results

* `groupCloseness_singleton_eq_vertexCloseness`: $c(\{v\}) = c(v)$.
* `groupCloseness_le_iff_groupFarness_ge`: on fixed-size subsets $k < |V|$, maximizing group
  closeness centrality is equivalent to minimizing group farness (`main.tex:155`).
* `groupClosenessConst_monotone`: constant-numerator group closeness centrality is monotone on
  all subsets of $V$.
* `groupFarness_supermodular`: group farness is supermodular on nonempty subsets (`main.tex:165`).
* `exists_subset_compl_farness_le` and `exists_optimalGCCM_subset_compl`: dominating-vertex search
  space reduction (`main.tex:250-254, 345-347, 683`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph
open Cslib.Algorithms.Lean.Submodular (marginalGain)

section NeighborhoodAndDomination

variable {V : Type*}

/-- Closed neighborhood $N[v] = N(v) \cup \{v\}$ of a vertex `v` in `G` (`main.tex:130`). -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Membership characterization for `closedNeighborSet`. -/
theorem mem_closedNeighborSet_iff {G : SimpleGraph V} {u v : V} :
    u ∈ closedNeighborSet G v ↔ u = v ∨ G.Adj v u :=
  Iff.rfl

/-- Every vertex belongs to its own closed neighborhood. -/
@[simp]
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v :=
  Set.mem_insert v _

/-- Vertex `u` dominates vertex `v` if $N[v] \subseteq N[u]$ (`main.tex:131, 249`). -/
def Dominates (G : SimpleGraph V) (u v : V) : Prop :=
  closedNeighborSet G v ⊆ closedNeighborSet G u

/-- Characterization of vertex domination in terms of closed neighborhoods. -/
theorem dominates_iff {G : SimpleGraph V} {u v : V} :
    Dominates G u v ↔ ∀ w : V, w ∈ closedNeighborSet G v → w ∈ closedNeighborSet G u := by
  rfl

/-- Vertex domination is reflexive. -/
@[simp]
theorem dominates_refl (G : SimpleGraph V) (v : V) : Dominates G v v :=
  Set.Subset.rfl

/-- Vertex domination is transitive. -/
theorem Dominates.trans {G : SimpleGraph V} {u v w : V}
    (huv : Dominates G u v) (hvw : Dominates G v w) : Dominates G u w :=
  Set.Subset.trans hvw huv

/-- If `u` dominates `v` and `u ≠ v`, then `u` and `v` are adjacent. -/
theorem Dominates.adj_of_ne {G : SimpleGraph V} {u v : V}
    (h : Dominates G u v) (hne : u ≠ v) : G.Adj u v := by
  have hv : v ∈ closedNeighborSet G u := h (self_mem_closedNeighborSet G v)
  rcases mem_closedNeighborSet_iff.mp hv with rfl | hadj
  · exact absurd rfl hne
  · exact hadj

/-- If `u` dominates `v` and `w` is adjacent to `v`, then either `w = u` or `w` is adjacent to
`u`. -/
theorem Dominates.eq_or_adj_of_adj {G : SimpleGraph V} {u v w : V}
    (h : Dominates G u v) (hwv : G.Adj w v) : w = u ∨ G.Adj u w := by
  have hw : w ∈ closedNeighborSet G u := h (Or.inr hwv.symm)
  exact mem_closedNeighborSet_iff.mp hw

/-- If `u` dominates `v`, then every vertex `w` other than `v` is at least as close to `u` as
to `v` (`main.tex:346`). -/
theorem Dominates.dist_le_of_ne {G : SimpleGraph V} (hconn : G.Connected) {u v w : V}
    (hdom : Dominates G u v) (hwv : w ≠ v) : G.dist w u ≤ G.dist w v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w v
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne hwv
  have hlen_pos : 0 < p.length := by
    cases p with
    | nil => exact absurd Walk.Nil.nil hnotnil
    | cons _ _ => exact Nat.succ_pos _
  let q := p.reverse
  have hq_notnil : ¬q.Nil := Walk.not_nil_of_ne hwv.symm
  let z := q.snd
  have hvz : G.Adj v z := q.adj_snd hq_notnil
  have hqz_len : q.tail.length + 1 = p.length := by
    have h1 := Walk.length_tail_add_one hq_notnil
    rwa [Walk.length_reverse] at h1
  have hdzw : G.dist w z ≤ q.tail.length := by
    rw [SimpleGraph.dist_comm]
    exact SimpleGraph.dist_le q.tail
  rcases hdom.eq_or_adj_of_adj hvz.symm with rfl | huz
  · omega
  · have htri : G.dist w u ≤ G.dist w z + G.dist z u := hconn.dist_triangle
    have hzu : G.dist z u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huz.symm
    omega

/-- A set `D : Finset V` is a valid dominated set if every vertex `v ∈ D` is dominated by some
vertex `u ∉ D` (`main.tex:251, 345, 682`). -/
def IsDominatedSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v ∈ D, ∃ u, u ∉ D ∧ Dominates G u v

/-- Characterization of `IsDominatedSet`. -/
theorem isDominatedSet_iff {G : SimpleGraph V} {D : Finset V} :
    IsDominatedSet G D ↔ ∀ v ∈ D, ∃ u, u ∉ D ∧ Dominates G u v := by
  rfl

/-- The empty set is always a valid dominated set. -/
theorem isDominatedSet_empty (G : SimpleGraph V) : IsDominatedSet G ∅ := by
  intro v hv
  exact absurd hv (Finset.notMem_empty v)

end NeighborhoodAndDomination

section DistanceAndEccentricity

variable {V : Type*}

/-- Distance from a vertex `v` to a finite vertex subset `S`, defined as
$\min_{s \in S} \mathrm{dist}(v, s)$ when `S` is nonempty (and `0` on `∅`; `main.tex:133`). -/
noncomputable def distToSet (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ :=
  if hS : S.Nonempty then S.inf' hS (G.dist v) else 0

/-- Distance from `v` to a nonempty set `S` is at most `G.dist v s` for every `s ∈ S`. -/
theorem distToSet_le_of_mem {G : SimpleGraph V} {v s : V} {S : Finset V} (hs : s ∈ S) :
    distToSet G v S ≤ G.dist v s := by
  have hS : S.Nonempty := ⟨s, hs⟩
  simp only [distToSet, hS, ↓reduceDIte]
  exact Finset.inf'_le (G.dist v) hs

/-- Distance from `v` to a nonempty set `S` is attained by some `s ∈ S`. -/
theorem exists_mem_dist_eq_distToSet {G : SimpleGraph V} {v : V} {S : Finset V} (hS : S.Nonempty) :
    ∃ s ∈ S, G.dist v s = distToSet G v S := by
  simp only [distToSet, hS, ↓reduceDIte]
  obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' hS (G.dist v)
  exact ⟨s, hs, hmin.symm⟩

/-- Upper bound criterion for `distToSet`: if `∀ s ∈ S, d ≤ G.dist v s`, then `d ≤ distToSet G v S`
for nonempty `S`. -/
theorem le_distToSet_iff {G : SimpleGraph V} {v : V} {S : Finset V} (hS : S.Nonempty) {d : ℕ} :
    d ≤ distToSet G v S ↔ ∀ s ∈ S, d ≤ G.dist v s := by
  simp only [distToSet, hS, ↓reduceDIte, Finset.le_inf'_iff]

/-- Distance from `v` to `{s}` equals `G.dist v s`. -/
@[simp]
theorem distToSet_singleton (G : SimpleGraph V) (v s : V) :
    distToSet G v {s} = G.dist v s := by
  simp only [distToSet, Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]

/-- Distance from `v` to a set containing `v` is `0`. -/
theorem distToSet_eq_zero_of_mem {G : SimpleGraph V} {v : V} {S : Finset V} (hv : v ∈ S) :
    distToSet G v S = 0 := by
  have hle : distToSet G v S ≤ G.dist v v := distToSet_le_of_mem hv
  rw [SimpleGraph.dist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- In a connected graph, `distToSet G v S = 0` iff `v ∈ S` (for nonempty `S`). -/
theorem distToSet_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) {v : V} {S : Finset V}
    (hS : S.Nonempty) : distToSet G v S = 0 ↔ v ∈ S := by
  constructor
  · intro h0
    obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) hS
    rw [h0] at hds
    have hvs : v = s := (hconn.dist_eq_zero_iff).mp hds
    exact hvs ▸ hs
  · exact distToSet_eq_zero_of_mem

/-- In a connected graph, every vertex outside a nonempty set `S` has distance at least `1` to
`S`. -/
theorem one_le_distToSet_of_notMem {G : SimpleGraph V} (hconn : G.Connected) {v : V} {S : Finset V}
    (hS : S.Nonempty) (hv : v ∉ S) : 1 ≤ distToSet G v S := by
  have hne : distToSet G v S ≠ 0 := by
    intro h0
    exact hv ((distToSet_eq_zero_iff hconn hS).mp h0)
  omega

/-- Distance to a nonempty subset is antitone in the subset. -/
theorem distToSet_anti {G : SimpleGraph V} {v : V} {A B : Finset V}
    (hA : A.Nonempty) (hAB : A ⊆ B) : distToSet G v B ≤ distToSet G v A := by
  obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) hA
  rw [← hds]
  exact distToSet_le_of_mem (hAB hs)

/-- Distance to `insert e S` equals `min (G.dist v e) (distToSet G v S)` when `S` is nonempty. -/
theorem distToSet_insert [DecidableEq V] (G : SimpleGraph V) (v e : V) {S : Finset V}
    (hS : S.Nonempty) :
    distToSet G v (insert e S) = min (G.dist v e) (distToSet G v S) := by
  simp only [distToSet, Finset.insert_nonempty, hS, ↓reduceDIte, Finset.inf'_insert]

/-- Finite vertex eccentricity $\mathrm{ecc}(v) = \max_{u \in V} \mathrm{dist}(u, v)$
(`main.tex:134`), defined via Mathlib's `SimpleGraph.eccent`. -/
noncomputable def eccentricity (G : SimpleGraph V) (v : V) : ℕ :=
  (G.eccent v).toNat

/-- In a finite connected graph, `G.eccent v` is finite (`≠ ⊤`). -/
theorem eccent_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
  rw [← hu]
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn v u)

/-- In a finite connected graph, `G.dist v u ≤ eccentricity G v` for all `u`. -/
theorem dist_le_eccentricity [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (v u : V) :
    G.dist v u ≤ eccentricity G v := by
  have hne : G.eccent v ≠ ⊤ := eccent_ne_top_of_connected hconn v
  rw [eccentricity, SimpleGraph.dist]
  exact ENat.toNat_le_toNat SimpleGraph.edist_le_eccent hne

/-- In a finite connected graph, `distToSet G v S ≤ eccentricity G v` for every nonempty `S`. -/
theorem distToSet_le_eccentricity [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (v : V) {S : Finset V} (hS : S.Nonempty) :
    distToSet G v S ≤ eccentricity G v := by
  obtain ⟨s, hs⟩ := hS
  exact (distToSet_le_of_mem hs).trans (dist_le_eccentricity hconn v s)

/-- In a finite graph, some vertex `u` attains `G.dist v u = eccentricity G v`. -/
theorem exists_dist_eq_eccentricity [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ u : V, G.dist v u = eccentricity G v := by
  obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
  exact ⟨u, by rw [SimpleGraph.dist, eccentricity, hu]⟩

/-- Eccentricity satisfies the 1-Lipschitz bound along edges: if `G.Adj u v`, then
`eccentricity G v ≤ eccentricity G u + 1`. -/
theorem eccentricity_le_succ_of_adj [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hadj : G.Adj u v) : eccentricity G v ≤ eccentricity G u + 1 := by
  obtain ⟨w, hw⟩ := exists_dist_eq_eccentricity G v
  rw [← hw]
  have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
  have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
  have huw : G.dist u w ≤ eccentricity G u := dist_le_eccentricity hconn u w
  omega

/-- Eccentricity equals `Finset.univ.sup (G.dist v)` on a finite connected graph. -/
theorem eccentricity_eq_sup [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (v : V) :
    eccentricity G v = Finset.univ.sup (G.dist v) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := exists_dist_eq_eccentricity G v
    rw [← hu]
    exact Finset.le_sup (f := G.dist v) (Finset.mem_univ u)
  · exact Finset.sup_le fun u _ ↦ dist_le_eccentricity hconn v u

end DistanceAndEccentricity

section GroupFarnessAndCloseness

variable {V : Type*} [Fintype V]

/-- Group farness $f(S) = \sum_{u \in V} \mathrm{dist}(u, S)$ (`main.tex:155`). -/
noncomputable def groupFarness (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ u : V, distToSet G u S

/-- Sum formula for `groupFarness`. -/
theorem groupFarness_eq_sum (G : SimpleGraph V) (S : Finset V) :
    groupFarness G S = ∑ u : V, distToSet G u S := by
  rfl

/-- Group farness of a singleton equals the total distance from that vertex. -/
theorem groupFarness_singleton (G : SimpleGraph V) (v : V) :
    groupFarness G {v} = ∑ u : V, G.dist u v := by
  simp [groupFarness]

/-- Group farness of the full vertex set is `0`. -/
@[simp]
theorem groupFarness_univ (G : SimpleGraph V) : groupFarness G Finset.univ = 0 := by
  simp only [groupFarness]
  exact Finset.sum_eq_zero fun u _ ↦ distToSet_eq_zero_of_mem (Finset.mem_univ u)

/-- Group farness is antitone on nonempty vertex subsets. -/
theorem groupFarness_anti {G : SimpleGraph V} {A B : Finset V}
    (hA : A.Nonempty) (hAB : A ⊆ B) : groupFarness G B ≤ groupFarness G A :=
  Finset.sum_le_sum fun _ _ ↦ distToSet_anti hA hAB

/-- In a connected graph, every proper nonempty subset has group farness at least
`|V| - |S|`. -/
theorem card_compl_le_groupFarness {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    Fintype.card V - S.card ≤ groupFarness G S := by
  classical
  have hsub : (Finset.univ \ S).card ≤ ∑ u ∈ Finset.univ \ S, distToSet G u S := by
    calc (Finset.univ \ S).card
        = ∑ _u ∈ Finset.univ \ S, 1 := by simp
      _ ≤ ∑ u ∈ Finset.univ \ S, distToSet G u S :=
          Finset.sum_le_sum fun u hu ↦
            one_le_distToSet_of_notMem hconn hS (Finset.mem_sdiff.mp hu).2
  have hle : ∑ u ∈ Finset.univ \ S, distToSet G u S ≤ groupFarness G S :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcard : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

/-- In a connected graph, every nonempty proper subset has strictly positive group farness. -/
theorem groupFarness_pos_of_card_lt {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hlt : S.card < Fintype.card V) :
    0 < groupFarness G S := by
  have h := card_compl_le_groupFarness hconn hS
  omega

/-- Individual vertex closeness centrality
$c(v) = \frac{|V| - 1}{\sum_{u \in V} \mathrm{dist}(u, v)}$ (Eq. (1), `main.tex:143`). -/
noncomputable def vertexCloseness (G : SimpleGraph V) (v : V) : ℝ :=
  ((Fintype.card V - 1 : ℕ) : ℝ) / (∑ u : V, (G.dist u v : ℝ))

/-- Group closeness centrality $c(S) = \frac{|V| - |S|}{\sum_{u \in V} \mathrm{dist}(u, S)}$
for nonempty `S` and `0` for `∅` (Eq. (2), `main.tex:149`). -/
noncomputable def groupCloseness (G : SimpleGraph V) (S : Finset V) : ℝ :=
  if S.Nonempty then ((Fintype.card V - S.card : ℕ) : ℝ) / (groupFarness G S : ℝ) else 0

/-- Division formula for `groupCloseness` on nonempty subsets. -/
theorem groupCloseness_eq_div (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    groupCloseness G S = ((Fintype.card V - S.card : ℕ) : ℝ) / (groupFarness G S : ℝ) := by
  simp only [groupCloseness, hS, ↓reduceIte]

/-- Group closeness centrality on a singleton equals individual vertex closeness centrality. -/
theorem groupCloseness_singleton_eq_vertexCloseness (G : SimpleGraph V) (v : V) :
    groupCloseness G {v} = vertexCloseness G v := by
  simp only [groupCloseness, Finset.singleton_nonempty, ↓reduceIte, Finset.card_singleton,
    groupFarness_singleton, vertexCloseness, Nat.cast_sum]

/-- Group closeness centrality of `∅` is `0`. -/
@[simp]
theorem groupCloseness_empty (G : SimpleGraph V) : groupCloseness G ∅ = 0 := by
  simp only [groupCloseness, Finset.not_nonempty_empty, ↓reduceIte]

/-- Group closeness centrality is always nonnegative. -/
theorem groupCloseness_nonneg (G : SimpleGraph V) (S : Finset V) :
    0 ≤ groupCloseness G S := by
  rw [groupCloseness]
  split_ifs
  · positivity
  · exact le_rfl

/-- Constant-numerator group closeness centrality $c_x(S) = x / f(S)$ (`main.tex:154, 808`),
extended by $c_x(\emptyset) = 0$ and $c_x(V) = x$ so it is a nonnegative monotone real-valued
set function on all of $2^V$. -/
noncomputable def groupClosenessConst (G : SimpleGraph V) (x : ℝ) (S : Finset V) : ℝ :=
  if S.Nonempty then
    if S.card = Fintype.card V then x else x / (groupFarness G S : ℝ)
  else 0

/-- Constant-numerator group closeness vanishes on `∅`. -/
@[simp]
theorem groupClosenessConst_empty (G : SimpleGraph V) (x : ℝ) :
    groupClosenessConst G x ∅ = 0 := by
  simp only [groupClosenessConst, Finset.not_nonempty_empty, ↓reduceIte]

/-- On every nonempty proper subset `S`, `groupClosenessConst G x S = x / groupFarness G S`. -/
theorem groupClosenessConst_eq_div {G : SimpleGraph V} (x : ℝ) {S : Finset V}
    (hS : S.Nonempty) (hlt : S.card < Fintype.card V) :
    groupClosenessConst G x S = x / (groupFarness G S : ℝ) := by
  have hne : S.card ≠ Fintype.card V := ne_of_lt hlt
  simp only [groupClosenessConst, hS, hne, ↓reduceIte]

/-- Constant-numerator group closeness is nonnegative whenever `0 ≤ x`. -/
theorem groupClosenessConst_nonneg (G : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) (S : Finset V) :
    0 ≤ groupClosenessConst G x S := by
  rw [groupClosenessConst]
  split_ifs
  · exact hx
  · positivity
  · exact le_rfl

/-- Constant-numerator group closeness `groupClosenessConst G x` is monotone on all `Finset V`
for every connected graph `G` and `0 ≤ x`. -/
theorem groupClosenessConst_monotone {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℝ} (hx : 0 ≤ x) : Monotone (groupClosenessConst G x) := by
  intro A B hAB
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    by_cases hAu : A.card = Fintype.card V
    · have hBu : B.card = Fintype.card V :=
        le_antisymm (Finset.card_le_univ B) (hAu ▸ Finset.card_le_card hAB)
      simp only [groupClosenessConst, hA, hAu, hB, hBu, ↓reduceIte, le_refl]
    · have hAlt : A.card < Fintype.card V :=
        lt_of_le_of_ne (Finset.card_le_univ A) hAu
      have hfA : 1 ≤ groupFarness G A := groupFarness_pos_of_card_lt hconn hA hAlt
      have hfA_real : (1 : ℝ) ≤ (groupFarness G A : ℝ) := by exact_mod_cast hfA
      by_cases hBu : B.card = Fintype.card V
      · rw [groupClosenessConst_eq_div x hA hAlt]
        simp only [groupClosenessConst, hB, hBu, ↓reduceIte]
        exact div_le_self hx hfA_real
      · have hBlt : B.card < Fintype.card V :=
          lt_of_le_of_ne (Finset.card_le_univ B) hBu
        have hfB_pos : (0 : ℝ) < (groupFarness G B : ℝ) := by
          exact_mod_cast groupFarness_pos_of_card_lt hconn hB hBlt
        have hfBA : (groupFarness G B : ℝ) ≤ (groupFarness G A : ℝ) := by
          exact_mod_cast groupFarness_anti hA hAB
        rw [groupClosenessConst_eq_div x hA hAlt, groupClosenessConst_eq_div x hB hBlt]
        exact div_le_div_of_nonneg_left hx hfB_pos hfBA
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, groupClosenessConst_empty]
    exact groupClosenessConst_nonneg G hx B

/-- Equivalence of maximizing `groupCloseness` and minimizing `groupFarness` on fixed-size
subsets `1 ≤ k < |V|` (`main.tex:155`). -/
theorem groupCloseness_le_iff_groupFarness_ge {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) (hklt : k < Fintype.card V) {S T : Finset V}
    (hS : S.card = k) (hT : T.card = k) :
    groupCloseness G S ≤ groupCloseness G T ↔ groupFarness G T ≤ groupFarness G S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hfS : (0 : ℝ) < (groupFarness G S : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hSne (hS ▸ hklt)
  have hfT : (0 : ℝ) < (groupFarness G T : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hTne (hT ▸ hklt)
  have hnum : (0 : ℝ) < ((Fintype.card V - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hklt
  simp only [groupCloseness, hSne, hTne, ↓reduceIte, hS, hT]
  rw [div_le_div_iff₀ hfS hfT]
  constructor
  · intro h
    have hle : (groupFarness G T : ℝ) ≤ (groupFarness G S : ℝ) :=
      le_of_mul_le_mul_left h hnum
    exact_mod_cast hle
  · intro h
    have hle : (groupFarness G T : ℝ) ≤ (groupFarness G S : ℝ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left hle hnum.le

/-- Equivalence of maximizing `groupClosenessConst G x` (`x > 0`) and minimizing `groupFarness`
on proper nonempty subsets (`main.tex:155, 808`). -/
theorem groupClosenessConst_le_iff_groupFarness_ge {G : SimpleGraph V} (hconn : G.Connected)
    {x : ℝ} (hx : 0 < x) {S T : Finset V}
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSlt : S.card < Fintype.card V) (hTlt : T.card < Fintype.card V) :
    groupClosenessConst G x S ≤ groupClosenessConst G x T ↔
      groupFarness G T ≤ groupFarness G S := by
  have hfS : (0 : ℝ) < (groupFarness G S : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hSne hSlt
  have hfT : (0 : ℝ) < (groupFarness G T : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hTne hTlt
  rw [groupClosenessConst_eq_div x hSne hSlt, groupClosenessConst_eq_div x hTne hTlt,
    div_le_div_iff₀ hfS hfT]
  constructor
  · intro h
    have hle : (groupFarness G T : ℝ) ≤ (groupFarness G S : ℝ) :=
      le_of_mul_le_mul_left h hx
    exact_mod_cast hle
  · intro h
    have hle : (groupFarness G T : ℝ) ≤ (groupFarness G S : ℝ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left hle hx.le

/-- **Supermodularity of group farness** (Bergamini et al. 2018; cited at `main.tex:165`):
for all nonempty `A ⊆ B` and `e ∉ B`, the real-valued marginal gain of `groupFarness` satisfies
$\Delta(e \mid A) \le \Delta(e \mid B)$. -/
theorem groupFarness_supermodular [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hA : A.Nonempty) (hAB : A ⊆ B) (e : V) :
    marginalGain (fun S ↦ (groupFarness G S : ℝ)) A e ≤
      marginalGain (fun S ↦ (groupFarness G S : ℝ)) B e := by
  have hB : B.Nonempty := hA.mono hAB
  simp only [marginalGain, groupFarness, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [distToSet_insert G u e hA, distToSet_insert G u e hB]
  have hle : distToSet G u B ≤ distToSet G u A := distToSet_anti hA hAB
  set a := distToSet G u A
  set b := distToSet G u B
  set d := G.dist u e
  have hmin : min d a + b ≤ min d b + a := by omega
  have hmin_r : ((min d a : ℕ) : ℝ) + (b : ℝ) ≤ ((min d b : ℕ) : ℝ) + (a : ℝ) := by
    exact_mod_cast hmin
  linarith

/-- Global optimality of a size-`k` subset `S` for the Group Closeness Centrality Maximization
problem (`main.tex:82-85, 155`). -/
def IsOptimalGCCM (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ T : Finset V, T.card = k → groupFarness G S ≤ groupFarness G T

/-- Characterization of `IsOptimalGCCM`. -/
theorem isOptimalGCCM_iff {G : SimpleGraph V} {k : ℕ} {S : Finset V} :
    IsOptimalGCCM G k S ↔
      S.card = k ∧ ∀ T : Finset V, T.card = k → groupFarness G S ≤ groupFarness G T := by
  rfl

/-- Replacing a dominated vertex `v ∈ S` with its dominator `u ∉ S` does not increase group
farness (`main.tex:346`). -/
theorem groupFarness_swap_dominator_le [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} {u v : V} (hv : v ∈ S) (hu : u ∉ S) (hdom : Dominates G u v) :
    groupFarness G (insert u (S.erase v)) ≤ groupFarness G S := by
  have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
  have hadj : G.Adj u v := hdom.adj_of_ne huv
  have hS'ne : (insert u (S.erase v)).Nonempty := Finset.insert_nonempty u _
  set S' := insert u (S.erase v)
  have hpt : ∀ w : V, w ≠ u → w ≠ v → distToSet G w S' ≤ distToSet G w S := by
    intro w hwu hwv
    obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) ⟨v, hv⟩
    rw [← hds]
    by_cases hsv : s = v
    · subst hsv
      exact (distToSet_le_of_mem (Finset.mem_insert_self u _)).trans
        (hdom.dist_le_of_ne hconn hwv)
    · exact distToSet_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsv, hs⟩))
  have huv_sum :
      distToSet G u S' + distToSet G v S' ≤ distToSet G u S + distToSet G v S := by
    have h1 : distToSet G u S' = 0 := distToSet_eq_zero_of_mem (Finset.mem_insert_self u _)
    have h2 : distToSet G v S' ≤ 1 := by
      have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      exact (distToSet_le_of_mem (Finset.mem_insert_self u _)).trans hvu.le
    have h3 : 1 ≤ distToSet G u S := one_le_distToSet_of_notMem hconn ⟨v, hv⟩ hu
    omega
  unfold groupFarness
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem,
    ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
  have hrest :
      ∑ w ∈ (Finset.univ.erase u).erase v, distToSet G w S' ≤
        ∑ w ∈ (Finset.univ.erase u).erase v, distToSet G w S :=
    Finset.sum_le_sum fun w hw ↦
      hpt w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)
  omega

/-- If a dominated vertex `v ∈ S` already has its dominator `u ∈ S` (`u ≠ v`), then replacing `v`
by any vertex `x ∉ S` does not increase group farness. -/
theorem groupFarness_swap_with_dominator_in_set_le [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} {u v x : V}
    (hv : v ∈ S) (hu : u ∈ S) (huv : u ≠ v) (hx : x ∉ S) (hdom : Dominates G u v) :
    groupFarness G (insert x (S.erase v)) ≤ groupFarness G S := by
  have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
  have hadj : G.Adj u v := hdom.adj_of_ne huv
  set S' := insert x (S.erase v)
  have huS' : u ∈ S' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hpt : ∀ w : V, w ≠ x → w ≠ v → distToSet G w S' ≤ distToSet G w S := by
    intro w _ hwv
    obtain ⟨s, hs, hds⟩ := exists_mem_dist_eq_distToSet (G := G) ⟨v, hv⟩
    rw [← hds]
    by_cases hsv : s = v
    · subst hsv
      exact (distToSet_le_of_mem huS').trans (hdom.dist_le_of_ne hconn hwv)
    · exact distToSet_le_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsv, hs⟩))
  have hxv_sum :
      distToSet G x S' + distToSet G v S' ≤ distToSet G x S + distToSet G v S := by
    have h1 : distToSet G x S' = 0 := distToSet_eq_zero_of_mem (Finset.mem_insert_self x _)
    have h2 : distToSet G v S' ≤ 1 := by
      have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      exact (distToSet_le_of_mem huS').trans hvu.le
    have h3 : 1 ≤ distToSet G x S := one_le_distToSet_of_notMem hconn ⟨v, hv⟩ hx
    omega
  unfold groupFarness
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hv_mem : v ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase x) _ hv_mem,
    ← Finset.add_sum_erase (Finset.univ.erase x) _ hv_mem]
  have hrest :
      ∑ w ∈ (Finset.univ.erase x).erase v, distToSet G w S' ≤
        ∑ w ∈ (Finset.univ.erase x).erase v, distToSet G w S :=
    Finset.sum_le_sum fun w hw ↦
      hpt w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)
  omega

/-- **Dominating-vertex search space reduction** (Staus et al. 2023; used at `main.tex:250-254,
345-347, 683`): given a valid dominated set `D` with `|V \ D| ≥ k`, every size-`k` subset `S`
can be replaced by a subset `T ⊆ V \ D` of size `k` with `groupFarness G T ≤ groupFarness G S`. -/
theorem exists_subset_compl_farness_le [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ}
    (hkD : k ≤ (Finset.univ \ D).card) (S : Finset V) (hS : S.card = k) :
    ∃ T : Finset V, T ⊆ Finset.univ \ D ∧ T.card = k ∧ groupFarness G T ≤ groupFarness G S := by
  suffices ∀ m : ℕ, ∀ S : Finset V, S.card = k → (S ∩ D).card = m →
      ∃ T : Finset V, T ⊆ Finset.univ \ D ∧ T.card = k ∧ groupFarness G T ≤ groupFarness G S by
    exact this (S ∩ D).card S hS rfl
  intro m
  induction m with
  | zero =>
    intro S hSk h0
    refine ⟨S, ?_, hSk, le_rfl⟩
    intro v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hvD ↦ ?_⟩
    have hmem : v ∈ S ∩ D := Finset.mem_inter.mpr ⟨hv, hvD⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    exact Finset.notMem_empty v hmem
  | succ m ih =>
    intro S hSk hm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ D).card)
    have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
    have hvD : v ∈ D := (Finset.mem_inter.mp hv).2
    obtain ⟨u, huD, hdom⟩ := hD v hvD
    have huv : u ≠ v := fun h ↦ huD (h ▸ hvD)
    have hstep : ∃ w, w ∉ D ∧ w ∉ S ∧
        groupFarness G (insert w (S.erase v)) ≤ groupFarness G S := by
      by_cases huS : u ∈ S
      · have hnotSub : ¬(Finset.univ \ D ⊆ S) := by
          intro hsub
          have hsub_sdiff : Finset.univ \ D ⊆ S.erase v := by
            intro z hz
            exact Finset.mem_erase.mpr ⟨fun hzv ↦ (Finset.mem_sdiff.mp hz).2 (hzv ▸ hvD), hsub hz⟩
          have hle := Finset.card_le_card hsub_sdiff
          rw [Finset.card_erase_of_mem hvS, hSk] at hle
          have hkpos : 0 < k := by rw [← hSk]; exact Finset.card_pos.mpr ⟨v, hvS⟩
          omega
        obtain ⟨x, hxVD, hxS⟩ := Finset.not_subset.mp hnotSub
        have hxD : x ∉ D := (Finset.mem_sdiff.mp hxVD).2
        exact ⟨x, hxD, hxS,
          groupFarness_swap_with_dominator_in_set_le hconn hvS huS huv hxS hdom⟩
      · exact ⟨u, huD, huS, groupFarness_swap_dominator_le hconn hvS huS hdom⟩
    obtain ⟨w, hwD, hwS, hfar⟩ := hstep
    set S' := insert w (S.erase v)
    have hw_not_erase : w ∉ S.erase v := fun h ↦ hwS (Finset.mem_of_mem_erase h)
    have hS'card : S'.card = k := by
      rw [Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_of_mem hvS, hSk]
      have hkpos : 0 < k := by rw [← hSk]; exact Finset.card_pos.mpr ⟨v, hvS⟩
      omega
    have hS'inter : S' ∩ D = (S ∩ D).erase v := by
      ext z
      simp only [S', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzv, hzS⟩, hzD⟩
        · exact absurd hzD hwD
        · exact ⟨hzv, hzS, hzD⟩
      · rintro ⟨hzv, hzS, hzD⟩
        exact ⟨Or.inr ⟨hzv, hzS⟩, hzD⟩
    have hS'm : (S' ∩ D).card = m := by
      rw [hS'inter, Finset.card_erase_of_mem hv, hm]
      omega
    obtain ⟨T, hTD, hTk, hTfar⟩ := ih S' hS'card hS'm
    exact ⟨T, hTD, hTk, hTfar.trans hfar⟩

/-- **Existence of a globally optimal GCCM solution in `V \ D`** (`main.tex:250, 347, 683`):
for a finite connected graph `G`, valid dominated set `D`, and `k ≤ |V \ D|`, there exists a
globally optimal size-`k` solution contained in `V \ D`. -/
theorem exists_optimalGCCM_subset_compl [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ}
    (hkD : k ≤ (Finset.univ \ D).card) :
    ∃ S : Finset V, S ⊆ Finset.univ \ D ∧ IsOptimalGCCM G k S := by
  have hkV : k ≤ Fintype.card V := hkD.trans (by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.sdiff_subset (s := Finset.univ)
      (t := D)))
  have hne : (Finset.powersetCard k (Finset.univ : Finset V)).Nonempty := by
    obtain ⟨T, -, hTk⟩ := Finset.exists_subset_card_eq (Finset.card_univ (α := V) ▸ hkV)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTk⟩⟩
  obtain ⟨S₀, hS₀mem, hS₀min⟩ :=
    Finset.exists_min_image (Finset.powersetCard k (Finset.univ : Finset V))
      (groupFarness G) hne
  have hS₀card : S₀.card = k := (Finset.mem_powersetCard.mp hS₀mem).2
  obtain ⟨T, hTD, hTk, hTle⟩ := exists_subset_compl_farness_le hconn hD hkD S₀ hS₀card
  refine ⟨T, hTD, hTk, fun U hU ↦ hTle.trans ?_⟩
  exact hS₀min U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩)

end GroupFarnessAndCloseness

end Papers.arxiv_2603_25642
