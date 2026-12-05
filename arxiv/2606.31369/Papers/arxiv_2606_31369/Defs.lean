module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and LP Duality for Distance-2 Independent Sets and Domination

Formalizes the foundational graph-theoretic definitions and linear-program relaxations from
Maël Dumas, *"Constant-factor approximation of maximum distance-2 independent set in graphs of
bounded merge-width"* (`arXiv:2606.31369`, Sections 1, 2, and 4):

- Closed neighborhoods, open neighborhoods of vertex sets, metric balls, graph powers,
  distance-$2$ independent sets (`IsDist2IndepSet`), $\alpha_2(G)$ (`dist2IndepNum`), and
  $\gamma(G)$ (`dominationNum`) reusing `SimpleGraph.IsDominatingSet` and `SimpleGraph.metricBall`.
- Open-neighborhood trace, shattering, VC-dimension $\VC(G)$, and neighbourhood complexity
  $\pi_G(m)$ (`main.tex:325-334`).
- Duality of order $d$ (`IsDualPair`, `HasDualityOrder`, `main.tex:356-363`), together with the
  exact agreement with loopless `N_G` / `N_{\overline{G}}` on disjoint pairs and a witness showing
  why overlapping pairs require relational anti-domination.
- Fractional dominating set and fractional 2-independence linear programs, optimal value
  attainment (including exact rational attainment), and LP strong duality $\gamma^*(G) =
  \alpha_2^*(G)$ (`main.tex:369-391`) via
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`.
-/

public section

namespace Papers.arxiv_2606_31369

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Neighborhoods, Metric Balls, Distance-2 Independence, Domination, and Graph Powers -/

section GraphBasics

variable {V W : Type*}

/-- Closed neighborhood `N_G[v] = {v} ∪ N_G(v)` as a finite vertex set. -/
noncomputable def closedNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ w = v ∨ G.Adj v w

/-- Membership in `closedNeighborFinset G v`. -/
@[simp]
theorem mem_closedNeighborFinset [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  classical simp [closedNeighborFinset]

/-- Every vertex lies in its own closed neighborhood. -/
theorem self_mem_closedNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborFinset G v :=
  mem_closedNeighborFinset.mpr (Or.inl rfl)

/-- Closed-neighborhood membership is symmetric. -/
theorem mem_closedNeighborFinset_comm [Fintype V] {G : SimpleGraph V} {u v : V} :
    u ∈ closedNeighborFinset G v ↔ v ∈ closedNeighborFinset G u := by
  simp only [mem_closedNeighborFinset, eq_comm, G.adj_comm]

/-- Closed neighborhood membership coincides with extended graph distance at most `1`. -/
theorem mem_closedNeighborFinset_iff_edist_le_one [Fintype V] {G : SimpleGraph V} {u v : V} :
    v ∈ closedNeighborFinset G u ↔ G.edist u v ≤ 1 := by
  rw [mem_closedNeighborFinset, SimpleGraph.edist_le_one_iff_adj_or_eq, or_comm, eq_comm]

/-- Open neighborhood `N_G(v)` as a finite vertex set. -/
noncomputable def openNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (G.Adj v)

/-- Membership in `openNeighborFinset G v`. -/
@[simp]
theorem mem_openNeighborFinset [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ openNeighborFinset G v ↔ G.Adj v w := by
  classical simp [openNeighborFinset]

/-- Open neighborhood `N_G(X)` of a vertex subset `X`, excluding `X` itself (`main.tex:293`). -/
noncomputable def openNeighborSetFinset [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter fun w ↦ w ∉ X ∧ ∃ u ∈ X, G.Adj u w

/-- Membership in `openNeighborSetFinset G X`. -/
@[simp]
theorem mem_openNeighborSetFinset [Fintype V] {G : SimpleGraph V} {X : Finset V} {w : V} :
    w ∈ openNeighborSetFinset G X ↔ w ∉ X ∧ ∃ u ∈ X, G.Adj u w := by
  classical simp [openNeighborSetFinset]

/-- Closed radius-`r` metric ball `\Ball_G^r(v)` as a finite vertex set (`main.tex:293`). -/
noncomputable def metricBallFinset [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ w ∈ G.metricBall v r

/-- Membership in `metricBallFinset G v r`. -/
@[simp]
theorem mem_metricBallFinset [Fintype V] {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ metricBallFinset G v r ↔ G.edist v w ≤ r := by
  classical simp [metricBallFinset]

/-- Every vertex belongs to its own radius-`r` ball. -/
theorem self_mem_metricBallFinset [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    v ∈ metricBallFinset G v r := by
  simp

/-- Radius-`0` ball is the singleton `{v}`. -/
@[simp]
theorem metricBallFinset_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    metricBallFinset G v 0 = {v} := by
  ext w
  rw [mem_metricBallFinset, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- Radius-`1` ball coincides with the closed neighborhood. -/
@[simp]
theorem metricBallFinset_one [Fintype V] (G : SimpleGraph V) (v : V) :
    metricBallFinset G v 1 = closedNeighborFinset G v := by
  ext w
  rw [mem_metricBallFinset, mem_closedNeighborFinset_iff_edist_le_one]
  simp

/-- Metric balls are monotone in the radius. -/
theorem metricBallFinset_mono [Fintype V] (G : SimpleGraph V) (v : V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : metricBallFinset G v r₁ ⊆ metricBallFinset G v r₂ := by
  intro w hw
  rw [mem_metricBallFinset] at hw ⊢
  exact hw.trans (Nat.cast_le.mpr hr)

/-- Metric balls are monotone in the graph. -/
theorem metricBallFinset_mono_graph [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (v : V) (r : ℕ) : metricBallFinset G v r ⊆ metricBallFinset H v r := by
  intro w hw
  rw [mem_metricBallFinset] at hw ⊢
  exact (SimpleGraph.edist_anti hGH).trans hw

/-- Membership in the radius-`r` ball is symmetric in endpoints. -/
theorem mem_metricBallFinset_comm [Fintype V] {G : SimpleGraph V} {u v : V} {r : ℕ} :
    v ∈ metricBallFinset G u r ↔ u ∈ metricBallFinset G v r := by
  simp only [mem_metricBallFinset, SimpleGraph.edist_comm]

/-- A neighbor of a vertex in the radius-`r` ball lies in the radius-`(r + 1)` ball. -/
theorem adj_mem_metricBallFinset_succ [Fintype V] {G : SimpleGraph V} {x y z : V} {r : ℕ}
    (hy : y ∈ metricBallFinset G x r) (hyz : G.Adj y z) :
    z ∈ metricBallFinset G x (r + 1) := by
  rw [mem_metricBallFinset] at hy ⊢
  exact G.adj_mem_metricBall_succ hy hyz

/-- Explicit walk-free characterization of the radius-`2` ball. -/
theorem mem_metricBallFinset_two_iff [Fintype V] {G : SimpleGraph V} {x y : V} :
    y ∈ metricBallFinset G x 2 ↔ y = x ∨ G.Adj x y ∨ ∃ u, G.Adj x u ∧ G.Adj u y := by
  rw [mem_metricBallFinset, ← SimpleGraph.mem_metricBall_iff,
    SimpleGraph.mem_metricBall_iff_exists_walk]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ u _ hxu q =>
      cases q with
      | nil => exact Or.inr (Or.inl hxu)
      | @cons _ w _ huw q' =>
        cases q' with
        | nil => exact Or.inr (Or.inr ⟨u, hxu, huw⟩)
        | cons _ _ =>
          simp only [Walk.length_cons] at hp
          omega
  · rintro (rfl | hxy | ⟨u, hxu, huy⟩)
    · exact ⟨Walk.nil, by simp⟩
    · exact ⟨Walk.cons hxy Walk.nil, by simp⟩
    · exact ⟨Walk.cons hxu (Walk.cons huy Walk.nil), by simp⟩

/-- A subset `I ⊆ V` is a distance-`r` independent set if distinct vertices in `I` have extended
graph distance strictly greater than `r`. -/
@[expose] def IsDistIndepSet (G : SimpleGraph V) (r : ℕ) (I : Set V) : Prop :=
  I.Pairwise fun u v ↦ (r : ℕ∞) < G.edist u v

/-- Pairwise extended-distance characterization of `IsDistIndepSet`. -/
theorem isDistIndepSet_iff {G : SimpleGraph V} {r : ℕ} {I : Set V} :
    IsDistIndepSet G r I ↔ ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → u ≠ v → (r : ℕ∞) < G.edist u v :=
  Iff.rfl

/-- A distance-`2` independent set (`main.tex:241`): vertices at pairwise distance more than `2`. -/
@[expose] def IsDist2IndepSet (G : SimpleGraph V) (I : Set V) : Prop :=
  IsDistIndepSet G 2 I

/-- Characterization of `IsDist2IndepSet`. -/
theorem isDist2IndepSet_iff {G : SimpleGraph V} {I : Set V} :
    IsDist2IndepSet G I ↔ ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → u ≠ v → (2 : ℕ∞) < G.edist u v :=
  Iff.rfl

/-- The empty set is distance-`2` independent. -/
@[simp]
theorem isDist2IndepSet_empty (G : SimpleGraph V) : IsDist2IndepSet G ∅ := by
  intro u hu
  exact False.elim hu

/-- Every singleton is distance-`2` independent. -/
@[simp]
theorem isDist2IndepSet_singleton (G : SimpleGraph V) (v : V) : IsDist2IndepSet G {v} := by
  intro u hu w hw hne
  exact False.elim (hne (hu.trans hw.symm))

/-- Subsets of distance-`2` independent sets are distance-`2` independent. -/
theorem IsDist2IndepSet.subset {G : SimpleGraph V} {I J : Set V} (hJI : J ⊆ I)
    (hI : IsDist2IndepSet G I) : IsDist2IndepSet G J :=
  hI.mono hJI

/-- A set is distance-`2` independent iff the closed neighborhoods of its vertices are pairwise
disjoint (`main.tex:241`). -/
theorem isDist2IndepSet_iff_pairwiseDisjoint_closedNeighborFinset [Fintype V]
    (G : SimpleGraph V) (I : Set V) :
    IsDist2IndepSet G I ↔ I.PairwiseDisjoint (closedNeighborFinset G) := by
  constructor
  · intro hI u hu v hv hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwu hwv
    rw [mem_closedNeighborFinset_iff_edist_le_one] at hwu hwv
    have hlt := hI hu hv hne
    have htri : G.edist u v ≤ 2 := by
      calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add hwu (G.edist_comm (u := w) (v := v) ▸ hwv)
        _ = 2 := by norm_num
    exact hlt.not_ge htri
  · intro hI u hu v hv hne
    by_contra hle
    push Not at hle
    have hmem : v ∈ metricBallFinset G u 2 := mem_metricBallFinset.mpr hle
    rcases mem_metricBallFinset_two_iff.mp hmem with rfl | huv | ⟨w, huw, hwv⟩
    · exact hne rfl
    · exact Finset.disjoint_left.mp (hI hu hv hne)
        (mem_closedNeighborFinset.mpr (Or.inr huv)) (self_mem_closedNeighborFinset G v)
    · exact Finset.disjoint_left.mp (hI hu hv hne)
        (mem_closedNeighborFinset.mpr (Or.inr huw))
        (mem_closedNeighborFinset.mpr (Or.inr hwv.symm))

/-- A distance-`2` independent set is equivalently one where every closed neighborhood contains at
most one element of the set. -/
theorem isDist2IndepSet_iff_card_inter_closedNeighborFinset_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) :
    IsDist2IndepSet G (I : Set V) ↔ ∀ x : V, (closedNeighborFinset G x ∩ I).card ≤ 1 := by
  rw [isDist2IndepSet_iff_pairwiseDisjoint_closedNeighborFinset]
  constructor
  · intro hI x
    rw [Finset.card_le_one]
    intro u hu v hv
    rw [Finset.mem_inter] at hu hv
    by_contra hne
    exact Finset.disjoint_left.mp (hI hu.2 hv.2 hne)
      (mem_closedNeighborFinset_comm.mp hu.1) (mem_closedNeighborFinset_comm.mp hv.1)
  · intro h x hx y hy hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    have h1 := Finset.card_le_one.mp (h z)
    exact hne (h1 x (Finset.mem_inter.mpr ⟨mem_closedNeighborFinset_comm.mp hzx, hx⟩)
      y (Finset.mem_inter.mpr ⟨mem_closedNeighborFinset_comm.mp hzy, hy⟩))

/-- The `2`-independence number `\alpha_2(G)` of a finite simple graph (`main.tex:242`). -/
noncomputable def dist2IndepNum (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧ I.card = n}

/-- Upper bound for `dist2IndepNum` by vertex count. -/
theorem dist2IndepNum_le_card [Fintype V] (G : SimpleGraph V) :
    dist2IndepNum G ≤ Fintype.card V := by
  refine csSup_le ⟨0, ∅, by simp⟩ ?_
  rintro n ⟨I, -, rfl⟩
  exact I.card_le_univ

/-- Every distance-`2` independent finset has cardinality at most `dist2IndepNum G`. -/
theorem card_le_dist2IndepNum [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hI : IsDist2IndepSet G (I : Set V)) : I.card ≤ dist2IndepNum G := by
  have := Fintype.ofFinite V
  exact le_csSup ⟨Fintype.card V, by rintro n ⟨J, -, rfl⟩; exact J.card_le_univ⟩ ⟨I, hI, rfl⟩

/-- Attainment of `dist2IndepNum G` by a distance-`2` independent finset. -/
theorem exists_isDist2IndepSet_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧ I.card = dist2IndepNum G := by
  have := Fintype.ofFinite V
  have hne : {n : ℕ | ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧ I.card = n}.Nonempty :=
    ⟨0, ∅, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ I : Finset V, IsDist2IndepSet G (I : Set V) ∧ I.card = n} :=
    ⟨Fintype.card V, by rintro n ⟨J, -, rfl⟩; exact J.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

/-- The domination number `\gamma(G)` of a finite simple graph (`main.tex:243`), using
`SimpleGraph.IsDominatingSet`. -/
noncomputable def dominationNum (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = n}

/-- Every dominating finset has cardinality at least `dominationNum G`. -/
theorem dominationNum_le_card {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) : dominationNum G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Attainment of `dominationNum G` by a dominating finset. -/
theorem exists_isDominatingSet_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = dominationNum G := by
  have := Fintype.ofFinite V
  have hne : {n : ℕ | ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = n}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using G.isDominatingSet_univ, Finset.card_univ⟩
  exact Nat.sInf_mem hne

/-- Fundamental packing-domination inequality `\alpha_2(G) \le \gamma(G)` (`main.tex:243`). -/
theorem dist2IndepNum_le_dominationNum [Finite V] (G : SimpleGraph V) :
    dist2IndepNum G ≤ dominationNum G := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨I, hI, hIcard⟩ := exists_isDist2IndepSet_card_eq G
  obtain ⟨D, hD, hDcard⟩ := exists_isDominatingSet_card_eq G
  rw [← hIcard, ← hDcard]
  have hdisj := (isDist2IndepSet_iff_pairwiseDisjoint_closedNeighborFinset G (I : Set V)).mp hI
  have hne : ∀ u ∈ I, (closedNeighborFinset G u ∩ D).Nonempty := by
    intro u _
    rcases (SimpleGraph.isDominatingSet_iff.mp hD) u with huD | ⟨d, hdD, hud⟩
    · exact ⟨u, Finset.mem_inter.mpr ⟨self_mem_closedNeighborFinset G u, huD⟩⟩
    · exact ⟨d, Finset.mem_inter.mpr ⟨mem_closedNeighborFinset.mpr (Or.inr hud), hdD⟩⟩
  have hsub : I.biUnion (fun u ↦ closedNeighborFinset G u ∩ D) ⊆ D := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨u, _, hdu⟩
    exact (Finset.mem_inter.mp hdu).2
  have hpw : (I : Set V).PairwiseDisjoint (fun u ↦ closedNeighborFinset G u ∩ D) := by
    intro u hu v hv hne'
    exact (hdisj hu hv hne').mono Finset.inter_subset_left Finset.inter_subset_left
  calc I.card = ∑ _u ∈ I, 1 := by simp
    _ ≤ ∑ u ∈ I, (closedNeighborFinset G u ∩ D).card :=
      Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (hne u hu)
    _ = (I.biUnion fun u ↦ closedNeighborFinset G u ∩ D).card := (Finset.card_biUnion hpw).symm
    _ ≤ D.card := Finset.card_le_card hsub

/-- Distance-`r` dominating set (`main.tex:523`): every vertex is at distance `≤ r` from `D`. -/
def IsDistDominatingSet (G : SimpleGraph V) (r : ℕ) (D : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ D, G.edist v u ≤ r

/-- Distance-`r` power graph `G^r` (`main.tex:524`): edges join distinct vertices at
distance `≤ r`. -/
def graphPower (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, SimpleGraph.edist_comm.symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `graphPower G r`. -/
theorem graphPower_adj {G : SimpleGraph V} {r : ℕ} {u v : V} :
    (graphPower G r).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ r :=
  Iff.rfl

/-- Solving `\MDS` on `G^r` is equivalent to solving `\rMDS` on `G` (`main.tex:524`). -/
theorem isDominatingSet_graphPower_iff (G : SimpleGraph V) (r : ℕ) (D : Set V) :
    (graphPower G r).IsDominatingSet D ↔ IsDistDominatingSet G r D := by
  rw [SimpleGraph.isDominatingSet_iff]
  constructor
  · intro hD v
    rcases hD v with hv | ⟨u, hu, hvu⟩
    · exact ⟨v, hv, by simp⟩
    · exact ⟨u, hu, hvu.2⟩
  · intro hD v
    rcases hD v with ⟨u, hu, hvu⟩
    by_cases h : v = u
    · exact Or.inl (h ▸ hu)
    · exact Or.inr ⟨u, hu, h, hvu⟩

/-- Helper: along any walk `p` from `u` to `v`, the vertex `p.getVert k` is at distance at most `k`
from `u` and at most `p.length - k` from `v`. -/
private theorem edist_getVert_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (k : ℕ) :
    G.edist u (p.getVert k) ≤ k ∧ G.edist (p.getVert k) v ≤ (p.length - k : ℕ) := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c hab q ih =>
    cases k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simpa using (Walk.cons hab q).edist_le
    | succ k' =>
      obtain ⟨h1, h2⟩ := ih k'
      refine ⟨?_, by simpa using h2⟩
      simp only [Walk.getVert_cons_succ]
      calc G.edist a (q.getVert k')
          ≤ G.edist a b + G.edist b (q.getVert k') := G.edist_triangle
        _ ≤ 1 + (k' : ℕ∞) := add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab]) h1
        _ = ((k' + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Solving `\MIIS` on `G^r` is equivalent to solving `\rMIIS` on `G` (`main.tex:524`). -/
theorem isDist2IndepSet_graphPower_iff (G : SimpleGraph V) (r : ℕ) (I : Set V) :
    IsDist2IndepSet (graphPower G r) I ↔ IsDistIndepSet G (2 * r) I := by
  constructor
  · intro hI u hu v hv hne
    by_contra hle
    push Not at hle
    have hmem : v ∈ G.metricBall u (2 * r) := by
      simpa [SimpleGraph.mem_metricBall_iff] using hle
    obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hmem
    let k := min r p.length
    let z := p.getVert k
    obtain ⟨huz', hzv'⟩ := edist_getVert_le p k
    have huz : G.edist u z ≤ r := huz'.trans (by exact_mod_cast Nat.min_le_left r p.length)
    have hzv : G.edist z v ≤ r := hzv'.trans (by exact_mod_cast (show p.length - k ≤ r by omega))
    have huz1 : (graphPower G r).edist u z ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, graphPower_adj]
      by_cases h : u = z
      · exact Or.inr h
      · exact Or.inl ⟨h, huz⟩
    have hzv1 : (graphPower G r).edist z v ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, graphPower_adj]
      by_cases h : z = v
      · exact Or.inr h
      · exact Or.inl ⟨h, hzv⟩
    have htri : (graphPower G r).edist u v ≤ 2 := by
      calc (graphPower G r).edist u v
          ≤ (graphPower G r).edist u z + (graphPower G r).edist z v :=
            (graphPower G r).edist_triangle
        _ ≤ 1 + 1 := add_le_add huz1 hzv1
        _ = 2 := by norm_num
    exact (hI hu hv hne).not_ge htri
  · intro hI u hu v hv hne
    by_contra hle
    push Not at hle
    have hmem : v ∈ (graphPower G r).metricBall u 2 := by
      simpa [SimpleGraph.mem_metricBall_iff] using hle
    obtain ⟨p, hp⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hmem
    have hstep : ∀ {a b : V}, (graphPower G r).Adj a b → G.edist a b ≤ r := fun h ↦ h.2
    have htri : G.edist u v ≤ ((2 * r : ℕ) : ℕ∞) := by
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ w _ huw q =>
        cases q with
        | nil =>
          calc G.edist u v ≤ (r : ℕ∞) := hstep huw
            _ ≤ ((2 * r : ℕ) : ℕ∞) := by
              exact_mod_cast Nat.le_mul_of_pos_left r (by norm_num)
        | @cons _ w' _ hww' q' =>
          cases q' with
          | nil =>
            calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
              _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add (hstep huw) (hstep hww')
              _ = ((2 * r : ℕ) : ℕ∞) := by push_cast; ring
          | cons _ _ =>
            simp only [Walk.length_cons] at hp
            omega
    exact (hI hu hv hne).not_ge htri

end GraphBasics

/-! ### 2. VC-Dimension and Neighbourhood Complexity (`main.tex:325-334`) -/

section VCDimension

variable {V : Type*}

/-- Open-neighborhood trace `{N_G(v) ∩ A | v ∈ V}` of a finite graph on a subset `A`
(`main.tex:327, 331`). -/
noncomputable def openNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    Finset (Finset V) := by
  classical exact Finset.univ.image fun v : V ↦ A.filter (G.Adj v)

/-- Membership in `openNeighborhoodTrace G A`. -/
theorem mem_openNeighborhoodTrace [Fintype V] {G : SimpleGraph V} {A T : Finset V} :
    T ∈ openNeighborhoodTrace G A ↔ ∃ v : V, ∀ a, a ∈ T ↔ a ∈ A ∧ G.Adj v a := by
  classical
  simp only [openNeighborhoodTrace, Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun v ↦ ?_
  constructor
  · rintro rfl a
    simp
  · intro h
    ext a
    simpa [Finset.mem_filter] using (h a).symm

/-- `openNeighborhoodTrace G A` is a subset of `A.powerset`. -/
theorem openNeighborhoodTrace_subset_powerset [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    openNeighborhoodTrace G A ⊆ A.powerset := by
  intro T hT
  rw [Finset.mem_powerset]
  obtain ⟨v, hv⟩ := mem_openNeighborhoodTrace.mp hT
  intro a ha
  exact ((hv a).mp ha).1

/-- A subset `A` of vertices is shattered by `G` if `{N_G(v) ∩ A | v ∈ V(G)} = 2^A`
(`main.tex:326-327`). -/
def IsShattered [Fintype V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  openNeighborhoodTrace G A = A.powerset

/-- Characterization of `IsShattered`: every subset `S ⊆ A` is realized as `N_G(v) ∩ A`. -/
theorem isShattered_iff [Fintype V] {G : SimpleGraph V} {A : Finset V} :
    IsShattered G A ↔ ∀ S ⊆ A, ∃ v : V, ∀ a ∈ A, G.Adj v a ↔ a ∈ S := by
  rw [IsShattered, Finset.Subset.antisymm_iff]
  simp only [openNeighborhoodTrace_subset_powerset, true_and]
  constructor
  · intro h S hSA
    obtain ⟨v, hv⟩ := mem_openNeighborhoodTrace.mp (h (Finset.mem_powerset.mpr hSA))
    exact ⟨v, fun a ha ↦ ⟨fun hadj ↦ (hv a).mpr ⟨ha, hadj⟩, fun haS ↦ ((hv a).mp haS).2⟩⟩
  · intro h S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    obtain ⟨v, hv⟩ := h S hSA
    refine mem_openNeighborhoodTrace.mpr ⟨v, fun a ↦ ?_⟩
    exact ⟨fun haS ↦ ⟨hSA haS, (hv a (hSA haS)).mpr haS⟩,
      fun ⟨haA, hadj⟩ ↦ (hv a haA).mp hadj⟩

/-- The VC-dimension `\VC(G)` of a finite graph (`main.tex:329`): the maximum size of a shattered
vertex subset. -/
noncomputable def vcDim [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact ((Finset.univ : Finset V).powerset.filter (IsShattered G)).sup Finset.card

/-- Every shattered subset has cardinality at most `vcDim G`. -/
theorem IsShattered.card_le_vcDim [Fintype V] {G : SimpleGraph V} {A : Finset V}
    (hA : IsShattered G A) : A.card ≤ vcDim G := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA⟩)

/-- Upper-bound characterization of `vcDim G`. -/
theorem vcDim_le_iff [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    vcDim G ≤ d ↔ ∀ A : Finset V, IsShattered G A → A.card ≤ d := by
  classical
  simp [vcDim]

/-- The neighbourhood complexity (shatter) function `\pi_G(m)` (`main.tex:331`):
`\max_{A \subseteq V(G), |A| \le m} |\{N_G(v) \cap A \mid v \in V(G)\}|`. -/
noncomputable def neighborhoodComplexity [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).powerset.filter fun A ↦ A.card ≤ m).sup
    fun A ↦ (openNeighborhoodTrace G A).card

/-- Bound characterization of `neighborhoodComplexity G m`. -/
theorem neighborhoodComplexity_le_iff [Fintype V] {G : SimpleGraph V} {m k : ℕ} :
    neighborhoodComplexity G m ≤ k ↔
      ∀ A : Finset V, A.card ≤ m → (openNeighborhoodTrace G A).card ≤ k := by
  classical
  simp [neighborhoodComplexity]

/-- The trace cardinality on any subset `A` of size `≤ m` is at most
`neighborhoodComplexity G m`. -/
theorem card_openNeighborhoodTrace_le_neighborhoodComplexity [Fintype V] (G : SimpleGraph V)
    {A : Finset V} {m : ℕ} (hA : A.card ≤ m) :
    (openNeighborhoodTrace G A).card ≤ neighborhoodComplexity G m := by
  classical
  exact Finset.le_sup (f := fun B ↦ (openNeighborhoodTrace G B).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA⟩)

/-- Trivial bound `\pi_G(m) \le 2^m` (`main.tex:335`). -/
theorem neighborhoodComplexity_le_two_pow [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    neighborhoodComplexity G m ≤ 2 ^ m := by
  rw [neighborhoodComplexity_le_iff]
  intro A hA
  calc (openNeighborhoodTrace G A).card
      ≤ A.powerset.card := Finset.card_le_card (openNeighborhoodTrace_subset_powerset G A)
    _ = 2 ^ A.card := Finset.card_powerset A
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hA

/-- For any nonempty finite graph, `\pi_G(0) = 1`. -/
theorem neighborhoodComplexity_zero [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    neighborhoodComplexity G 0 = 1 := by
  have hle : neighborhoodComplexity G 0 ≤ 1 := by
    simpa using neighborhoodComplexity_le_two_pow G 0
  have hge : 1 ≤ neighborhoodComplexity G 0 := by
    have h0 : (∅ : Finset V).card ≤ 0 := by simp
    refine le_trans ?_ (card_openNeighborhoodTrace_le_neighborhoodComplexity G h0)
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Finset.card_pos.mpr ⟨∅, mem_openNeighborhoodTrace.mpr ⟨v, by simp⟩⟩
  omega

/-- Closed-neighborhood trace `{N_G[v] ∩ A | v ∈ V}` of a finite graph on a subset `A`. -/
noncomputable def closedNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    Finset (Finset V) := by
  classical exact Finset.univ.image fun v : V ↦ A.filter fun a ↦ a ∈ closedNeighborFinset G v

/-- Membership in `closedNeighborhoodTrace G A`. -/
theorem mem_closedNeighborhoodTrace [Fintype V] {G : SimpleGraph V} {A T : Finset V} :
    T ∈ closedNeighborhoodTrace G A ↔
      ∃ v : V, ∀ a, a ∈ T ↔ a ∈ A ∧ a ∈ closedNeighborFinset G v := by
  classical
  simp only [closedNeighborhoodTrace, Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun v ↦ ?_
  constructor
  · rintro rfl a; simp
  · intro h; ext a; simpa [Finset.mem_filter] using (h a).symm

/-- Closed-neighborhood trace size exceeds open-neighborhood trace size by at most `|A|`. -/
theorem card_closedNeighborhoodTrace_le [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    (closedNeighborhoodTrace G A).card ≤ (openNeighborhoodTrace G A).card + A.card := by
  classical
  have hsub : closedNeighborhoodTrace G A ⊆
      openNeighborhoodTrace G A ∪
        A.image (fun v ↦ A.filter fun a ↦ a ∈ closedNeighborFinset G v) := by
    intro T hT
    obtain ⟨v, hv⟩ := mem_closedNeighborhoodTrace.mp hT
    by_cases hvA : v ∈ A
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvA, ?_⟩)
      ext a
      simpa [Finset.mem_filter] using (hv a).symm
    · refine Finset.mem_union_left _ (mem_openNeighborhoodTrace.mpr ⟨v, fun a ↦ ?_⟩)
      rw [hv a, mem_closedNeighborFinset]
      refine ⟨fun ⟨haA, h⟩ ↦ ⟨haA, h.resolve_left (fun heq ↦ hvA (heq ▸ haA))⟩,
        fun ⟨haA, hadj⟩ ↦ ⟨haA, Or.inr hadj⟩⟩
  calc (closedNeighborhoodTrace G A).card
      ≤ (openNeighborhoodTrace G A ∪
          A.image (fun v ↦ A.filter fun a ↦ a ∈ closedNeighborFinset G v)).card :=
        Finset.card_le_card hsub
    _ ≤ (openNeighborhoodTrace G A).card +
          (A.image (fun v ↦ A.filter fun a ↦ a ∈ closedNeighborFinset G v)).card :=
        Finset.card_union_le _ _
    _ ≤ (openNeighborhoodTrace G A).card + A.card := Nat.add_le_add_left Finset.card_image_le _

end VCDimension

/-! ### 3. Combinatorial Duality of Order `d` (`main.tex:356-363`) -/

section Duality

variable {V : Type*}

/-- A set `S` is *dual* for `(X, Y)` in `G` (`main.tex:357-361`) if either `S ⊆ X` and every
`y ∈ Y` has a neighbor in `S`, or `S ⊆ Y` and every `x ∈ X` has a non-neighbor in `S`.
For disjoint `X, Y`, this coincides verbatim with `Y ⊆ N_G(S)` or `X ⊆ N_{\overline{G}}(S)`. -/
@[expose] def IsDualPair (G : SimpleGraph V) (X Y S : Finset V) : Prop :=
  (S ⊆ X ∧ ∀ y ∈ Y, ∃ s ∈ S, G.Adj s y) ∨
  (S ⊆ Y ∧ ∀ x ∈ X, ∃ s ∈ S, ¬ G.Adj x s)

/-- On disjoint pairs `(X, Y)`, `IsDualPair` agrees verbatim with `Y ⊆ N_G(S)` or
`X ⊆ N_{\overline{G}}(S)`. -/
theorem isDualPair_iff_openNeighborSet_of_disjoint [Fintype V] {G : SimpleGraph V}
    {X Y S : Finset V} (hXY : Disjoint X Y) :
    IsDualPair G X Y S ↔
      (S ⊆ X ∧ Y ⊆ openNeighborSetFinset G S) ∨
      (S ⊆ Y ∧ X ⊆ openNeighborSetFinset Gᶜ S) := by
  constructor
  · rintro (⟨hSX, hdom⟩ | ⟨hSY, hanti⟩)
    · refine Or.inl ⟨hSX, fun y hy ↦ mem_openNeighborSetFinset.mpr ?_⟩
      exact ⟨fun hyS ↦ Finset.disjoint_left.mp hXY (hSX hyS) hy, hdom y hy⟩
    · refine Or.inr ⟨hSY, fun x hx ↦ mem_openNeighborSetFinset.mpr ?_⟩
      refine ⟨fun hxS ↦ Finset.disjoint_right.mp hXY (hSY hxS) hx, ?_⟩
      obtain ⟨s, hsS, hns⟩ := hanti x hx
      refine ⟨s, hsS, ?_⟩
      have hne : s ≠ x := fun h ↦ Finset.disjoint_left.mp hXY hx (h ▸ hSY hsS)
      exact (G.compl_adj s x).mpr ⟨hne, fun hadj ↦ hns hadj.symm⟩
  · rintro (⟨hSX, hdom⟩ | ⟨hSY, hanti⟩)
    · refine Or.inl ⟨hSX, fun y hy ↦ (mem_openNeighborSetFinset.mp (hdom hy)).2⟩
    · refine Or.inr ⟨hSY, fun x hx ↦ ?_⟩
      obtain ⟨s, hsS, hcs⟩ := (mem_openNeighborSetFinset.mp (hanti hx)).2
      exact ⟨s, hsS, fun hadj ↦ ((G.compl_adj s x).mp hcs).2 hadj.symm⟩

/-- Formalization Note witness (`main.tex:357-362`): if `X = Y = {v}` is non-disjoint, no subset
`S` satisfies `(S ⊆ X ∧ Y ⊆ N_G(S)) ∨ (S ⊆ Y ∧ X ⊆ N_{\overline{G}}(S))` in any graph, because
`N_G` and `N_{\overline{G}}` exclude `S` (and are loopless). -/
theorem not_exists_literal_openNeighbor_dual_singleton [Fintype V] (G : SimpleGraph V) (v : V) :
    ¬ ∃ S : Finset V,
      (S ⊆ {v} ∧ ({v} : Finset V) ⊆ openNeighborSetFinset G S) ∨
      (S ⊆ {v} ∧ ({v} : Finset V) ⊆ openNeighborSetFinset Gᶜ S) := by
  rintro ⟨S, ⟨hS, hcov⟩ | ⟨hS, hcov⟩⟩
  · obtain ⟨hvnotS, u, huS, _⟩ := mem_openNeighborSetFinset.mp (hcov (Finset.mem_singleton_self v))
    have huv' : u = v := Finset.mem_singleton.mp (hS huS)
    exact hvnotS (huv' ▸ huS)
  · obtain ⟨hvnotS, u, huS, _⟩ := mem_openNeighborSetFinset.mp (hcov (Finset.mem_singleton_self v))
    have huv' : u = v := Finset.mem_singleton.mp (hS huS)
    exact hvnotS (huv' ▸ huS)

/-- A graph `G` has *duality of order `d`* (`main.tex:362`) if every pair of vertex subsets
`(X, Y)` admits a dual of size at most `d`. -/
@[expose] def HasDualityOrder (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ X Y : Finset V, ∃ S : Finset V, S.card ≤ d ∧ IsDualPair G X Y S

/-- Monotonicity of `HasDualityOrder` in `d`. -/
theorem HasDualityOrder.mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (h : HasDualityOrder G d₁)
    (hd : d₁ ≤ d₂) : HasDualityOrder G d₂ := by
  intro X Y
  obtain ⟨S, hScard, hSdual⟩ := h X Y
  exact ⟨S, hScard.trans hd, hSdual⟩

/-- Every nonempty graph with duality of order `d` satisfies `1 ≤ d`. -/
theorem one_le_of_hasDualityOrder [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (h : HasDualityOrder G d) : 1 ≤ d := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨S, hScard, hSdual⟩ := h {v} {v}
  have hSne : S.Nonempty := by
    rcases hSdual with ⟨_, hdom⟩ | ⟨_, hanti⟩
    · obtain ⟨s, hs, _⟩ := hdom v (Finset.mem_singleton_self v)
      exact ⟨s, hs⟩
    · obtain ⟨s, hs, _⟩ := hanti v (Finset.mem_singleton_self v)
      exact ⟨s, hs⟩
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr hSne) |>.trans hScard

end Duality

/-! ### 4. Fractional LP Relaxations and Strong LP Duality (`main.tex:369-391`) -/

section LinearProgram

variable {V : Type*} [Fintype V]

/-- A fractional dominating weight function `w : V → ℝ` (`main.tex:371-389`):
`w(x) ∈ [0, 1]` and `\sum_{y \in N[x]} w(y) ≥ 1` for every `x ∈ V`. -/
@[expose] def IsFracDom (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≤ 1) ∧ ∀ x, 1 ≤ ∑ y ∈ closedNeighborFinset G x, w y

/-- A fractional `2`-independence weight function `w : V → ℝ` (`main.tex:380-389, 415`):
`w(x) ∈ [0, 1]` and `\sum_{y \in N[x]} w(y) ≤ 1` for every `x ∈ V`. -/
@[expose] def IsFracDist2Indep (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≤ 1) ∧ ∀ x, ∑ y ∈ closedNeighborFinset G x, w y ≤ 1

/-- Nonnegativity and closed-neighborhood sum `≤ 1` automatically imply `w v ≤ 1`. -/
theorem isFracDist2Indep_of_sum_le_one {G : SimpleGraph V} {w : V → ℝ}
    (h0 : ∀ v, 0 ≤ w v) (hsum : ∀ x, ∑ y ∈ closedNeighborFinset G x, w y ≤ 1) :
    IsFracDist2Indep G w := by
  refine ⟨h0, fun v ↦ ?_, hsum⟩
  exact (Finset.single_le_sum (fun y _ ↦ h0 y) (self_mem_closedNeighborFinset G v)).trans (hsum v)

/-- The zero function is a fractional `2`-independence weight function. -/
theorem isFracDist2Indep_zero (G : SimpleGraph V) : IsFracDist2Indep G (fun _ ↦ 0) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ by simp⟩

/-- The constant-`1` function is a fractional dominating weight function. -/
theorem isFracDom_one (G : SimpleGraph V) : IsFracDom G (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, fun x ↦ ?_⟩
  simpa using (Finset.card_pos.mpr ⟨x, self_mem_closedNeighborFinset G x⟩ :
    1 ≤ (closedNeighborFinset G x).card)

/-- Fractional domination number `\gamma^*(G)` (`main.tex:389`). -/
noncomputable def fracDomNum (G : SimpleGraph V) : ℝ :=
  sInf {c : ℝ | ∃ w, IsFracDom G w ∧ ∑ v, w v = c}

/-- Fractional `2`-independence number `\alpha_2^*(G)` (`main.tex:389`). -/
noncomputable def fracDist2IndepNum (G : SimpleGraph V) : ℝ :=
  sSup {c : ℝ | ∃ w, IsFracDist2Indep G w ∧ ∑ v, w v = c}

/-- Closed-neighborhood adjacency matrix `A_{x,y} = 1` iff `y ∈ N_G[x]`. -/
private noncomputable def closedAdjMatrix (K : Type*) [Zero K] [One K] (G : SimpleGraph V) :
    Matrix V V K := by
  classical exact Matrix.of fun x y ↦ if y ∈ closedNeighborFinset G x then 1 else 0

private theorem closedAdjMatrix_mulVec {K : Type*} [Semiring K] (G : SimpleGraph V)
    (w : V → K) (x : V) :
    (closedAdjMatrix K G *ᵥ w) x = ∑ y ∈ closedNeighborFinset G x, w y := by
  classical
  simp only [closedAdjMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

private theorem vecMul_closedAdjMatrix {K : Type*} [CommSemiring K] (G : SimpleGraph V)
    (w : V → K) (x : V) :
    (w ᵥ* closedAdjMatrix K G) x = ∑ y ∈ closedNeighborFinset G x, w y := by
  classical
  have hsymm : ∀ y : V, (y ∈ closedNeighborFinset G x) ↔ (x ∈ closedNeighborFinset G y) :=
    fun y ↦ mem_closedNeighborFinset_comm
  simp only [closedAdjMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp [hsymm y]

/-- Weak LP duality: any fractional `2`-independence weight has total weight at most any
fractional dominating weight. -/
theorem sum_le_sum_of_isFracDist2Indep_of_isFracDom {G : SimpleGraph V} {w u : V → ℝ}
    (hw : IsFracDist2Indep G w) (hu : IsFracDom G u) : ∑ v, w v ≤ ∑ v, u v := by
  have hP : (closedAdjMatrix ℝ G *ᵥ w) ≤ (fun _ ↦ (1 : ℝ)) := fun x ↦ by
    rw [closedAdjMatrix_mulVec]; exact hw.2.2 x
  have hD : (fun _ ↦ (1 : ℝ)) ≤ (u ᵥ* closedAdjMatrix ℝ G) := fun x ↦ by
    rw [vecMul_closedAdjMatrix]; exact hu.2.2 x
  have h := Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hw.1 hP hu.1 hD
  simpa [dotProduct] using h

/-- Clamping a nonnegative vector `u` with `∀ x, 1 ≤ ∑_{y ∈ N[x]} u y` to `[0, 1]` preserves
domination and does not increase total weight. -/
private theorem clamp_isFracDom {G : SimpleGraph V} {u : V → ℝ}
    (hu0 : ∀ v, 0 ≤ u v) (hdom : ∀ x, 1 ≤ ∑ y ∈ closedNeighborFinset G x, u y) :
    IsFracDom G (fun v ↦ min (u v) 1) ∧ ∑ v, min (u v) 1 ≤ ∑ v, u v := by
  refine ⟨⟨fun v ↦ le_min (hu0 v) zero_le_one, fun v ↦ min_le_right _ _, fun x ↦ ?_⟩,
    Finset.sum_le_sum fun v _ ↦ min_le_left _ _⟩
  by_cases hex : ∃ y ∈ closedNeighborFinset G x, 1 ≤ u y
  · obtain ⟨y, hy, huy⟩ := hex
    calc (1 : ℝ) = min (u y) 1 := (min_eq_right huy).symm
      _ ≤ ∑ z ∈ closedNeighborFinset G x, min (u z) 1 :=
        Finset.single_le_sum (fun z _ ↦ le_min (hu0 z) zero_le_one) hy
  · push Not at hex
    have heq : ∑ z ∈ closedNeighborFinset G x, min (u z) 1 =
        ∑ z ∈ closedNeighborFinset G x, u z :=
      Finset.sum_congr rfl fun z hz ↦ min_eq_left (hex z hz).le
    rw [heq]
    exact hdom x

/-- Exact rational strong duality: there exist rational primal and dual optimal solutions
`x_Q, y_Q : V → ℚ` achieving both `\alpha_2^*(G)` and `\gamma^*(G)` (`main.tex:389-391`). -/
theorem exists_rat_opt_fracDist2Indep_and_fracDom (G : SimpleGraph V) :
    ∃ (xQ yQ : V → ℚ),
      IsFracDist2Indep G (fun v ↦ (xQ v : ℝ)) ∧
      IsFracDom G (fun v ↦ (yQ v : ℝ)) ∧
      (∀ v, 0 ≤ xQ v) ∧ (∀ v, xQ v ≤ 1) ∧
      (∀ v, 0 ≤ yQ v) ∧ (∀ v, yQ v ≤ 1) ∧
      (∀ x, ∑ y ∈ closedNeighborFinset G x, xQ y ≤ 1) ∧
      (∀ x, 1 ≤ ∑ y ∈ closedNeighborFinset G x, yQ y) ∧
      ∑ v, (xQ v : ℝ) = fracDist2IndepNum G ∧
      ∑ v, (yQ v : ℝ) = fracDomNum G ∧
      ∑ v, xQ v = ∑ v, yQ v := by
  have hP : ∃ x : V → ℚ, 0 ≤ x ∧ closedAdjMatrix ℚ G *ᵥ x ≤ (fun _ ↦ (1 : ℚ)) :=
    ⟨0, le_rfl, fun x ↦ by rw [closedAdjMatrix_mulVec]; simp⟩
  have hD : ∃ y : V → ℚ, 0 ≤ y ∧ (fun _ ↦ (1 : ℚ)) ≤ y ᵥ* closedAdjMatrix ℚ G :=
    ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun x ↦ by
      rw [vecMul_closedAdjMatrix]
      simpa using (Finset.card_pos.mpr ⟨x, self_mem_closedNeighborFinset G x⟩ :
        1 ≤ (closedNeighborFinset G x).card)⟩
  obtain ⟨vQ, ⟨⟨xQ, ⟨hxQ0, hxQA⟩, hxQval⟩, _⟩, ⟨⟨yQ0, ⟨hyQ0, hyQA⟩, hyQval⟩, hyQmin⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg (closedAdjMatrix ℚ G)
      (fun _ ↦ (1 : ℚ)) (fun _ ↦ (1 : ℚ)) hP hD
  let yQ : V → ℚ := fun v ↦ min (yQ0 v) 1
  have hyQ_nonneg : ∀ v, 0 ≤ yQ v := fun v ↦ le_min (hyQ0 v) zero_le_one
  have hyQ_le_one : ∀ v, yQ v ≤ 1 := fun v ↦ min_le_right _ _
  have hyQ_dom : ∀ x, 1 ≤ ∑ y ∈ closedNeighborFinset G x, yQ y := by
    intro x
    by_cases hex : ∃ y ∈ closedNeighborFinset G x, 1 ≤ yQ0 y
    · obtain ⟨y, hy, huy⟩ := hex
      calc (1 : ℚ) = yQ y := (min_eq_right huy).symm
        _ ≤ ∑ z ∈ closedNeighborFinset G x, yQ z :=
          Finset.single_le_sum (fun z _ ↦ hyQ_nonneg z) hy
    · push Not at hex
      have heq : ∑ z ∈ closedNeighborFinset G x, yQ z =
          ∑ z ∈ closedNeighborFinset G x, yQ0 z :=
        Finset.sum_congr rfl fun z hz ↦ min_eq_left (hex z hz).le
      rw [heq, ← vecMul_closedAdjMatrix]
      exact hyQA x
  have hxQ_sum : ∀ x, ∑ y ∈ closedNeighborFinset G x, xQ y ≤ 1 := by
    intro x; rw [← closedAdjMatrix_mulVec]; exact hxQA x
  have hxQ_le_one : ∀ v, xQ v ≤ 1 := fun v ↦
    (Finset.single_le_sum (fun y _ ↦ hxQ0 y) (self_mem_closedNeighborFinset G v)).trans (hxQ_sum v)
  have hcast_sum : ∀ (f : V → ℚ) (s : Finset V),
      ∑ y ∈ s, (f y : ℝ) = ((∑ y ∈ s, f y : ℚ) : ℝ) := fun f s ↦
    (map_sum (Rat.castHom ℝ) f s).symm
  have hxR : IsFracDist2Indep G (fun v ↦ (xQ v : ℝ)) := by
    refine ⟨fun v ↦ Rat.cast_nonneg.mpr (hxQ0 v),
      fun v ↦ by simpa using Rat.cast_le (K := ℝ).mpr (hxQ_le_one v), fun x ↦ ?_⟩
    rw [hcast_sum]
    simpa using Rat.cast_le (K := ℝ).mpr (hxQ_sum x)
  have hyR : IsFracDom G (fun v ↦ (yQ v : ℝ)) := by
    refine ⟨fun v ↦ Rat.cast_nonneg.mpr (hyQ_nonneg v),
      fun v ↦ by simpa using Rat.cast_le (K := ℝ).mpr (hyQ_le_one v), fun x ↦ ?_⟩
    rw [hcast_sum]
    simpa using Rat.cast_le (K := ℝ).mpr (hyQ_dom x)
  have hsum_eq : ∑ v, xQ v = ∑ v, yQ v := by
    have h1 : ∑ v, xQ v = vQ := by simpa [dotProduct] using hxQval
    have h2 : ∑ v, yQ0 v = vQ := by simpa [dotProduct] using hyQval
    have hle1 : ∑ v, yQ v ≤ ∑ v, yQ0 v := Finset.sum_le_sum fun v _ ↦ min_le_left _ _
    have hge1 : vQ ≤ ∑ v, yQ v := by
      have hmem : yQ ⬝ᵥ (fun _ ↦ (1 : ℚ)) ∈
          (· ⬝ᵥ (fun _ ↦ (1 : ℚ))) ''
            {y : V → ℚ | 0 ≤ y ∧ (fun _ ↦ 1) ≤ y ᵥ* closedAdjMatrix ℚ G} :=
        ⟨yQ, ⟨hyQ_nonneg, fun x ↦ by rw [vecMul_closedAdjMatrix]; exact hyQ_dom x⟩, rfl⟩
      simpa [dotProduct] using hyQmin hmem
    linarith
  have hsum_eqR : ∑ v, (xQ v : ℝ) = ∑ v, (yQ v : ℝ) := by
    rw [hcast_sum, hcast_sum, hsum_eq]
  have hxopt : ∑ v, (xQ v : ℝ) = fracDist2IndepNum G := by
    symm
    refine IsGreatest.csSup_eq ⟨⟨fun v ↦ (xQ v : ℝ), hxR, rfl⟩, ?_⟩
    rintro c ⟨w, hw, rfl⟩
    rw [hsum_eqR]
    exact sum_le_sum_of_isFracDist2Indep_of_isFracDom hw hyR
  have hyopt : ∑ v, (yQ v : ℝ) = fracDomNum G := by
    symm
    refine IsLeast.csInf_eq ⟨⟨fun v ↦ (yQ v : ℝ), hyR, rfl⟩, ?_⟩
    rintro c ⟨u, hu, rfl⟩
    rw [← hsum_eqR]
    exact sum_le_sum_of_isFracDist2Indep_of_isFracDom hxR hu
  exact ⟨xQ, yQ, hxR, hyR, hxQ0, hxQ_le_one, hyQ_nonneg, hyQ_le_one, hxQ_sum, hyQ_dom,
    hxopt, hyopt, hsum_eq⟩

/-- Strong LP duality (`main.tex:276, 390`): `\gamma^*(G) = \alpha_2^*(G)`. -/
theorem fracDomNum_eq_fracDist2IndepNum (G : SimpleGraph V) :
    fracDomNum G = fracDist2IndepNum G := by
  obtain ⟨xQ, yQ, _, _, _, _, _, _, _, _, hxopt, hyopt, hsum⟩ :=
    exists_rat_opt_fracDist2Indep_and_fracDom G
  rw [← hxopt, ← hyopt]
  have hy : ∑ v, (yQ v : ℝ) = ((∑ v, yQ v : ℚ) : ℝ) := (map_sum (Rat.castHom ℝ) yQ _).symm
  have hx : ∑ v, (xQ v : ℝ) = ((∑ v, xQ v : ℚ) : ℝ) := (map_sum (Rat.castHom ℝ) xQ _).symm
  rw [hy, hx, hsum]

/-- Attainment of `\alpha_2^*(G)` by an optimal fractional `2`-independence weight function. -/
theorem exists_opt_fracDist2Indep (G : SimpleGraph V) :
    ∃ w : V → ℝ, IsFracDist2Indep G w ∧ ∑ v, w v = fracDist2IndepNum G := by
  obtain ⟨xQ, _, hxR, _, _, _, _, _, _, _, hxopt, _, _⟩ :=
    exists_rat_opt_fracDist2Indep_and_fracDom G
  exact ⟨fun v ↦ (xQ v : ℝ), hxR, hxopt⟩

/-- Attainment of `\gamma^*(G)` by an optimal fractional dominating weight function. -/
theorem exists_opt_fracDom (G : SimpleGraph V) :
    ∃ w : V → ℝ, IsFracDom G w ∧ ∑ v, w v = fracDomNum G := by
  obtain ⟨_, yQ, _, hyR, _, _, _, _, _, _, _, hyopt, _⟩ :=
    exists_rat_opt_fracDist2Indep_and_fracDom G
  exact ⟨fun v ↦ (yQ v : ℝ), hyR, hyopt⟩

/-- Every fractional `2`-independence weight has total weight at most `\alpha_2^*(G)`. -/
theorem sum_le_fracDist2IndepNum {G : SimpleGraph V} {w : V → ℝ} (hw : IsFracDist2Indep G w) :
    ∑ v, w v ≤ fracDist2IndepNum G := by
  obtain ⟨u, hu, huopt⟩ := exists_opt_fracDom G
  rw [← fracDomNum_eq_fracDist2IndepNum G, ← huopt]
  exact sum_le_sum_of_isFracDist2Indep_of_isFracDom hw hu

/-- Every fractional dominating weight has total weight at least `\gamma^*(G)`. -/
theorem fracDomNum_le_sum {G : SimpleGraph V} {u : V → ℝ} (hu : IsFracDom G u) :
    fracDomNum G ≤ ∑ v, u v := by
  obtain ⟨w, hw, hwopt⟩ := exists_opt_fracDist2Indep G
  rw [fracDomNum_eq_fracDist2IndepNum G, ← hwopt]
  exact sum_le_sum_of_isFracDist2Indep_of_isFracDom hw hu

/-- Every nonnegative weight vector with closed-neighborhood sums `≥ 1` has total weight at least
`\gamma^*(G)`. -/
theorem fracDomNum_le_sum_of_nonneg {G : SimpleGraph V} {u : V → ℝ}
    (hu0 : ∀ v, 0 ≤ u v) (hdom : ∀ x, 1 ≤ ∑ y ∈ closedNeighborFinset G x, u y) :
    fracDomNum G ≤ ∑ v, u v := by
  obtain ⟨hclamp, hle⟩ := clamp_isFracDom hu0 hdom
  exact (fracDomNum_le_sum hclamp).trans hle

/-- `\alpha_2(G) \le \alpha_2^*(G)`. -/
theorem dist2IndepNum_le_fracDist2IndepNum (G : SimpleGraph V) :
    (dist2IndepNum G : ℝ) ≤ fracDist2IndepNum G := by
  classical
  obtain ⟨I, hI, hIcard⟩ := exists_isDist2IndepSet_card_eq G
  rw [← hIcard]
  let w : V → ℝ := fun v ↦ if v ∈ I then 1 else 0
  have hw : IsFracDist2Indep G w := by
    refine isFracDist2Indep_of_sum_le_one (fun v ↦ by dsimp [w]; split_ifs <;> norm_num) ?_
    intro x
    have hcard := (isDist2IndepSet_iff_card_inter_closedNeighborFinset_le_one G I).mp hI x
    have hsum : ∑ y ∈ closedNeighborFinset G x, w y =
        ((closedNeighborFinset G x ∩ I).card : ℝ) := by
      simp [w]
    rw [hsum]
    exact_mod_cast hcard
  have htot : ∑ v, w v = (I.card : ℝ) := by simp [w]
  rw [← htot]
  exact sum_le_fracDist2IndepNum hw

/-- `\gamma^*(G) \le \gamma(G)`. -/
theorem fracDomNum_le_dominationNum (G : SimpleGraph V) :
    fracDomNum G ≤ (dominationNum G : ℝ) := by
  classical
  obtain ⟨D, hD, hDcard⟩ := exists_isDominatingSet_card_eq G
  rw [← hDcard]
  let u : V → ℝ := fun v ↦ if v ∈ D then 1 else 0
  have hu : IsFracDom G u := by
    refine ⟨fun v ↦ by dsimp [u]; split_ifs <;> norm_num,
      fun v ↦ by dsimp [u]; split_ifs <;> norm_num, fun x ↦ ?_⟩
    rcases (SimpleGraph.isDominatingSet_iff.mp hD) x with hxD | ⟨d, hdD, hxd⟩
    · calc (1 : ℝ) = u x := by simp [u, Finset.mem_coe.mp hxD]
        _ ≤ ∑ y ∈ closedNeighborFinset G x, u y :=
          Finset.single_le_sum (fun v _ ↦ by dsimp [u]; split_ifs <;> norm_num)
            (self_mem_closedNeighborFinset G x)
    · calc (1 : ℝ) = u d := by simp [u, Finset.mem_coe.mp hdD]
        _ ≤ ∑ y ∈ closedNeighborFinset G x, u y :=
          Finset.single_le_sum (fun v _ ↦ by dsimp [u]; split_ifs <;> norm_num)
            (mem_closedNeighborFinset.mpr (Or.inr hxd))
  have htot : ∑ v, u v = (D.card : ℝ) := by simp [u]
  rw [← htot]
  exact fracDomNum_le_sum hu

/-- `\alpha_2^*(G) \ge 0` for every finite graph. -/
theorem fracDist2IndepNum_nonneg (G : SimpleGraph V) : 0 ≤ fracDist2IndepNum G := by
  have := sum_le_fracDist2IndepNum (isFracDist2Indep_zero G)
  simpa using this

/-- On a nonempty graph, `1 ≤ \alpha_2^*(G)`. -/
theorem one_le_fracDist2IndepNum [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fracDist2IndepNum G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : 1 ≤ dist2IndepNum G := by
    have hcard : ({v} : Finset V).card ≤ dist2IndepNum G :=
      card_le_dist2IndepNum (by simp)
    simpa using hcard
  exact (Nat.one_le_cast.mpr h1).trans (dist2IndepNum_le_fracDist2IndepNum G)

end LinearProgram

end Papers.arxiv_2606_31369
