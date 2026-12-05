module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Designing Caterpillars for Graphs

Core graph-theoretic and computational-complexity definitions for the paper
*"Designing Caterpillars for Graphs: Approximation and Hardness"* (`arXiv:2608.24510`).

## Main definitions

- `Papers.arxiv_2608_24510.graphCost`, `optCost`, `IsOptimalFor`: linear-arrangement-style
  embedding cost `\sum_{uv \in E(G)} \dist_H(u, v)` and optimality over a host graph class.
- `Papers.arxiv_2608_24510.LinearArrangement`, `mlaCost`, `optMLA`, `pathOfArrangement`:
  linear arrangements and the Minimum Linear Arrangement (MLA) objective.
- `Papers.arxiv_2608_24510.IsCaterpillar`, `IsDegreeCaterpillar`, `IsLeggedCaterpillar`,
  `IsFullDegreeCaterpillar`, `IsFullLeggedCaterpillar`: graph-theoretic caterpillar classes
  matching Section 1 (Preliminaries, `main.tex:424-434`).
- `Papers.arxiv_2608_24510.CaterpillarLayout`: constructive spine-and-legs decomposition of a
  caterpillar with explicit adjacency `toSimpleGraph`.
- `Papers.arxiv_2608_24510.GiCInstance`, `GiC`, `GiCFixedInstance`, `GiCFixed`, `TiC`,
  `TiCLegged`, `TiCFixedHostInstance`, `TiCFixedHost`: decision problem formulations on encoded
  `Cslib.Complexity.Graph` instances.
-/

public section

namespace Papers.arxiv_2608_24510

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Graph embedding cost and optimality -/

/-- The cost of embedding `G` into a host graph `H` on the same finite vertex set:
`\cost(G, H) = \sum_{uv \in E(G)} \dist_H(u, v)` (`main.tex:395`). -/
noncomputable def graphCost {V : Type*} [Fintype V] (G H : SimpleGraph V) : ℕ := by
  classical
  exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e

/-- An edge `uv` of `G` is stretched by `H` if `\dist_H(u, v) > 1` (`main.tex:396`). -/
def IsStretched {V : Type*} (G H : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ 1 < H.dist u v

/-- Minimum embedding cost `\opt_{\mathcal{H}}(G)` over a host class `ℋ` (`main.tex:405`). -/
noncomputable def optCost {V : Type*} [Fintype V]
    (ℋ : Set (SimpleGraph V)) (G : SimpleGraph V) : ℕ :=
  sInf (graphCost G '' ℋ)

/-- A host graph `H` is optimal for `G` in class `ℋ` if `H ∈ ℋ` and `H` attains the minimum
cost among all graphs in `ℋ` (`main.tex:406`). -/
def IsOptimalFor {V : Type*} [Fintype V]
    (ℋ : Set (SimpleGraph V)) (G H : SimpleGraph V) : Prop :=
  H ∈ ℋ ∧ ∀ H' ∈ ℋ, graphCost G H ≤ graphCost G H'

theorem isOptimalFor_iff {V : Type*} [Fintype V] {ℋ : Set (SimpleGraph V)}
    {G H : SimpleGraph V} :
    IsOptimalFor ℋ G H ↔ H ∈ ℋ ∧ ∀ H' ∈ ℋ, graphCost G H ≤ graphCost G H' :=
  Iff.rfl

theorem graphCost_eq_sum_edgeFinset {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCost G H = ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e := by
  classical
  unfold graphCost
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

theorem graphCost_bot {V : Type*} [Fintype V] (H : SimpleGraph V) :
    graphCost (⊥ : SimpleGraph V) H = 0 := by
  classical
  rw [graphCost_eq_sum_edgeFinset]
  simp

theorem graphCost_congr_dist {V : Type*} [Fintype V] {G H₁ H₂ : SimpleGraph V}
    (h : ∀ u v, G.Adj u v → H₁.dist u v = H₂.dist u v) :
    graphCost G H₁ = graphCost G H₂ := by
  classical
  rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    exact h u v huv

theorem graphCost_le_of_dist_le {V : Type*} [Fintype V] {G H₁ H₂ : SimpleGraph V}
    (h : ∀ u v, G.Adj u v → H₁.dist u v ≤ H₂.dist u v) :
    graphCost G H₁ ≤ graphCost G H₂ := by
  classical
  rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    exact h u v huv

theorem card_edgeFinset_le_graphCost {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [Fintype G.edgeSet] (hH : H.Connected) :
    G.edgeFinset.card ≤ graphCost G H := by
  classical
  rw [graphCost_eq_sum_edgeFinset]
  calc G.edgeFinset.card
      = ∑ _e ∈ G.edgeFinset, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hne : u ≠ v := G.ne_of_adj huv
          have hpos : 0 < H.dist u v :=
            (hH u v).pos_dist_of_ne hne
          exact hpos

theorem two_mul_graphCost {V : Type*} [Fintype V] (G H : SimpleGraph V) [DecidableRel G.Adj] :
    2 * graphCost G H = ∑ u : V, ∑ v : V, if G.Adj u v then H.dist u v else 0 := by
  classical
  rw [graphCost_eq_sum_edgeFinset]
  have hdart : ∑ d : G.Dart, H.dist d.fst d.snd =
      ∑ u : V, ∑ v : V, if G.Adj u v then H.dist u v else 0 := by
    rw [← Finset.sum_product']
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun d _ ↦ (d.fst, d.snd)) ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro d₁ _ d₂ _ h
      rcases d₁ with ⟨⟨a₁, b₁⟩, h₁⟩
      rcases d₂ with ⟨⟨a₂, b₂⟩, h₂⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
    · intro p hp
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p, hadj⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [← hdart]
  have hfiber : ∀ e ∈ G.edgeFinset,
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), H.dist d.fst d.snd =
        2 * Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := G.ne_of_adj huv
      let d₁ : G.Dart := ⟨(u, v), huv⟩
      let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
      have hdne : d₁ ≠ d₂ := by
        intro h
        exact hne (congrArg (fun d : G.Dart ↦ d.fst) h)
      have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff, d₁, d₂,
          SimpleGraph.Dart.mk.injEq, Prod.mk.injEq]
      rw [hset, Finset.sum_pair hdne]
      simp only [d₁, d₂, Sym2.lift_mk, H.dist_comm, two_mul]
  calc 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e
      = ∑ e ∈ G.edgeFinset, 2 * Sym2.lift ⟨fun u v ↦ H.dist u v, fun _ _ ↦ H.dist_comm⟩ e := by
        rw [Finset.mul_sum]
    _ = ∑ e ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), H.dist d.fst d.snd :=
        Finset.sum_congr rfl fun e he ↦ (hfiber e he).symm
    _ = ∑ d : G.Dart, H.dist d.fst d.snd := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
          (s := Finset.univ) (t := G.edgeFinset)]
        intro d _
        exact SimpleGraph.mem_edgeFinset.mpr d.edge_mem

theorem graphCost_disjoint_sup {V : Type*} [Fintype V] {G₁ G₂ H : SimpleGraph V}
    (hd : Disjoint G₁ G₂) :
    graphCost (G₁ ⊔ G₂) H = graphCost G₁ H + graphCost G₂ H := by
  classical
  rw [graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset, graphCost_eq_sum_edgeFinset,
    SimpleGraph.edgeFinset_sup, Finset.sum_union]
  exact SimpleGraph.disjoint_edgeFinset.mpr hd

theorem graphCost_top_eq {V : Type*} [Fintype V] (H : SimpleGraph V) :
    2 * graphCost (⊤ : SimpleGraph V) H = ∑ u : V, ∑ v : V, H.dist u v := by
  classical
  rw [two_mul_graphCost]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp [SimpleGraph.top_adj, huv]

theorem graphCost_map {V W : Type*} [Fintype V] [Fintype W]
    (G H : SimpleGraph V) (e : V ≃ W) :
    graphCost (G.map e.toEmbedding) (H.map e.toEmbedding) = graphCost G H := by
  classical
  have hmap : ∀ (K : SimpleGraph V) (a b : V),
      (K.map e.toEmbedding).Adj (e a) (e b) ↔ K.Adj a b := fun K a b ↦ by
    constructor
    · rintro ⟨-, x, y, hxy, hx, hy⟩
      have hxa : x = a := e.injective hx
      have hyb : y = b := e.injective hy
      rwa [hxa, hyb] at hxy
    · intro hab
      exact ⟨fun h ↦ K.ne_of_adj hab (e.injective h), a, b, hab, rfl, rfl⟩
  have h2 : 2 * graphCost (G.map e.toEmbedding) (H.map e.toEmbedding) = 2 * graphCost G H := by
    rw [two_mul_graphCost, two_mul_graphCost]
    refine (Fintype.sum_equiv e (fun u ↦ ∑ v : V, if G.Adj u v then H.dist u v else 0)
      (fun u' ↦ ∑ v' : W, if (G.map e.toEmbedding).Adj u' v' then
        (H.map e.toEmbedding).dist u' v' else 0) fun u ↦ ?_).symm
    refine Fintype.sum_equiv e (fun v ↦ if G.Adj u v then H.dist u v else 0)
      (fun v' ↦ if (G.map e.toEmbedding).Adj (e u) v' then
        (H.map e.toEmbedding).dist (e u) v' else 0) fun v ↦ ?_
    have hadj : (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v := hmap G u v
    have hdist : (H.map e.toEmbedding).dist (e u) (e v) = H.dist u v := by
      let iso : H ≃g H.map e.toEmbedding :=
        { toEquiv := e
          map_rel_iff' := fun {a b} ↦ hmap H a b }
      exact iso.dist_eq u v
    change (if G.Adj u v then H.dist u v else 0) =
      if (G.map e.toEmbedding).Adj (e u) (e v) then
        (H.map e.toEmbedding).dist (e u) (e v) else 0
    split_ifs with h1 h2 h2
    · exact hdist.symm
    · exact absurd (hadj.mpr h1) h2
    · exact absurd (hadj.mp h2) h1
    · rfl
  omega

theorem isOptimalFor_iff_optCost {V : Type*} [Fintype V] {ℋ : Set (SimpleGraph V)}
    {G H : SimpleGraph V} :
    IsOptimalFor ℋ G H ↔ H ∈ ℋ ∧ graphCost G H = optCost ℋ G := by
  constructor
  · rintro ⟨hH, hmin⟩
    refine ⟨hH, le_antisymm ?_ ?_⟩
    · exact le_csInf ⟨graphCost G H, H, hH, rfl⟩ (by
        rintro _ ⟨H', hH', rfl⟩
        exact hmin H' hH')
    · exact Nat.sInf_le ⟨H, hH, rfl⟩
  · rintro ⟨hH, heq⟩
    refine ⟨hH, fun H' hH' ↦ ?_⟩
    rw [heq]
    exact Nat.sInf_le ⟨H', hH', rfl⟩

theorem exists_isOptimalFor {V : Type*} [Fintype V] {ℋ : Set (SimpleGraph V)}
    (hne : ℋ.Nonempty) (G : SimpleGraph V) :
    ∃ H, IsOptimalFor ℋ G H := by
  have himg : (graphCost G '' ℋ).Nonempty := hne.image _
  have hmem : sInf (graphCost G '' ℋ) ∈ graphCost G '' ℋ := Nat.sInf_mem himg
  rcases hmem with ⟨H, hH, hEq⟩
  exact ⟨H, isOptimalFor_iff_optCost.mpr ⟨hH, hEq⟩⟩

/-! ### Linear arrangements and MLA -/

/-- A linear arrangement of a finite vertex set `V` is a bijection `V ≃ Fin (Fintype.card V)`
(0-indexed counterpart of `π : V → [n]` in `main.tex:284`). -/
abbrev LinearArrangement (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- The path graph on `V` induced by a linear arrangement `π`. -/
def pathOfArrangement {V : Type*} [Fintype V] (π : LinearArrangement V) : SimpleGraph V :=
  (SimpleGraph.pathGraph (Fintype.card V)).comap π

theorem pathOfArrangement_adj {V : Type*} [Fintype V] (π : LinearArrangement V) (u v : V) :
    (pathOfArrangement π).Adj u v ↔
      (π u).val + 1 = (π v).val ∨ (π v).val + 1 = (π u).val := by
  simp [pathOfArrangement, SimpleGraph.pathGraph_adj]

/-- The linear arrangement cost `\sum_{uv \in E(G)} |\pi(u) - \pi(v)|` (`main.tex:291`). -/
noncomputable def mlaCost {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : LinearArrangement V) : ℕ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ Int.natAbs ((π u : ℤ) - (π v : ℤ)),
      fun u v ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e

/-- Optimal Minimum Linear Arrangement cost of `G`. -/
noncomputable def optMLA {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (mlaCost G))

/-- `π` is an optimal linear arrangement (MLA) of `G`. -/
def IsOptimalMLA {V : Type*} [Fintype V] (G : SimpleGraph V) (π : LinearArrangement V) : Prop :=
  ∀ π' : LinearArrangement V, mlaCost G π ≤ mlaCost G π'

theorem isOptimalMLA_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {π : LinearArrangement V} :
    IsOptimalMLA G π ↔ ∀ π' : LinearArrangement V, mlaCost G π ≤ mlaCost G π' :=
  Iff.rfl

/-- `π` is an `α`-approximate linear arrangement for MLA on `G`. -/
def IsApproxMLA {V : Type*} [Fintype V] (α : ℝ)
    (G : SimpleGraph V) (π : LinearArrangement V) : Prop :=
  ∀ π' : LinearArrangement V, (mlaCost G π : ℝ) ≤ α * (mlaCost G π' : ℝ)

theorem isApproxMLA_iff {V : Type*} [Fintype V] {α : ℝ} {G : SimpleGraph V}
    {π : LinearArrangement V} :
    IsApproxMLA α G π ↔ ∀ π' : LinearArrangement V, (mlaCost G π : ℝ) ≤ α * (mlaCost G π' : ℝ) :=
  Iff.rfl

theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (SimpleGraph.pathGraph n).dist i j = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  have hle : (SimpleGraph.pathGraph n).dist i j ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    suffices ∀ d (a b : Fin n), a.val + d = b.val →
        ∃ p : (SimpleGraph.pathGraph n).Walk a b, p.length = d by
      rcases le_total i.val j.val with hij | hji
      · obtain ⟨p, hp⟩ := this (j.val - i.val) i j (Nat.add_sub_of_le hij)
        have h1 := (SimpleGraph.pathGraph n).dist_le p
        have h2 : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.val - i.val := by omega
        omega
      · obtain ⟨p, hp⟩ := this (i.val - j.val) j i (Nat.add_sub_of_le hji)
        have h1 := (SimpleGraph.pathGraph n).dist_le p
        rw [SimpleGraph.dist_comm] at h1
        have h2 : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.val - j.val := by omega
        omega
    intro d
    induction d with
    | zero =>
      intro a b hab
      have h : a = b := Fin.ext (by omega)
      subst h
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ d ih =>
      intro a b hab
      have hlt : a.val + 1 < n := by omega
      let a' : Fin n := ⟨a.val + 1, hlt⟩
      have hadj : (SimpleGraph.pathGraph n).Adj a a' := by
        simp [SimpleGraph.pathGraph_adj, a']
      obtain ⟨q, hq⟩ := ih a' b (by simp [a']; omega)
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩
  have hge : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ (SimpleGraph.pathGraph n).dist i j := by
    have hreach : (SimpleGraph.pathGraph n).Reachable i j :=
      SimpleGraph.preconnected_pathGraph n i j
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    rw [← hp]
    clear hp hreach hle
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      have hstep : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
        rw [SimpleGraph.pathGraph_adj] at hab
        omega
      simp only [SimpleGraph.Walk.length_cons]
      omega
  exact le_antisymm hle hge

theorem dist_pathOfArrangement {V : Type*} [Fintype V] (π : LinearArrangement V) (u v : V) :
    (pathOfArrangement π).dist u v = Int.natAbs ((π u : ℤ) - (π v : ℤ)) := by
  let iso : pathOfArrangement π ≃g SimpleGraph.pathGraph (Fintype.card V) :=
    { toEquiv := π
      map_rel_iff' := fun {a b} ↦ by simp [pathOfArrangement] }
  rw [← iso.dist_eq, dist_pathGraph]
  rfl

theorem mlaCost_eq_graphCost_pathOfArrangement {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : LinearArrangement V) :
    mlaCost G π = graphCost G (pathOfArrangement π) := by
  classical
  unfold mlaCost
  rw [graphCost_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [dist_pathOfArrangement]

theorem exists_isOptimalMLA {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ π : LinearArrangement V, IsOptimalMLA G π := by
  have hne : (Set.range (mlaCost G)).Nonempty :=
    ⟨mlaCost G (Fintype.equivFin V), Fintype.equivFin V, rfl⟩
  obtain ⟨π, hπ⟩ := Nat.sInf_mem hne
  exact ⟨π, fun π' ↦ by rw [hπ]; exact Nat.sInf_le ⟨π', rfl⟩⟩

theorem isOptimalMLA_iff_optMLA {V : Type*} [Fintype V] {G : SimpleGraph V}
    {π : LinearArrangement V} :
    IsOptimalMLA G π ↔ mlaCost G π = optMLA G := by
  constructor
  · intro h
    refine le_antisymm ?_ (Nat.sInf_le ⟨π, rfl⟩)
    exact le_csInf ⟨mlaCost G π, π, rfl⟩ (by rintro _ ⟨π', rfl⟩; exact h π')
  · intro h π'
    rw [h]
    exact Nat.sInf_le ⟨π', rfl⟩

/-! ### Graph-theoretic caterpillar classes -/

/-- The set of non-leaf vertices of a finite simple graph `C` (vertices of degree `≠ 1`). -/
def nonLeafSet {V : Type*} [Fintype V] (C : SimpleGraph V) : Set V :=
  by classical exact {v : V | C.degree v ≠ 1}

theorem mem_nonLeafSet_iff {V : Type*} [Fintype V] {C : SimpleGraph V} {v : V}
    [Fintype (C.neighborSet v)] :
    v ∈ nonLeafSet C ↔ C.degree v ≠ 1 := by
  classical
  simp only [nonLeafSet, Set.mem_ofPred_eq]
  congr!

/-- The number of leaf neighbors of `v` in `C`. -/
noncomputable def leafNeighborCount {V : Type*} [Fintype V] (C : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact ((C.neighborFinset v).filter fun u ↦ C.degree u = 1).card

theorem leafNeighborCount_eq {V : Type*} [Fintype V] (C : SimpleGraph V) (v : V)
    [DecidableRel C.Adj] :
    leafNeighborCount C v = ((C.neighborFinset v).filter fun u ↦ C.degree u = 1).card := by
  classical
  unfold leafNeighborCount
  congr 1
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  congr!

/-- A **caterpillar** is a tree whose non-leaf vertices induce a path (`main.tex:424-425`). -/
def IsCaterpillar {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  C.IsTree ∧ ∃ k : ℕ, Nonempty ((C.induce (nonLeafSet C)) ≃g SimpleGraph.pathGraph k)

theorem isCaterpillar_iff {V : Type*} [Fintype V] {C : SimpleGraph V} :
    IsCaterpillar C ↔
      C.IsTree ∧ ∃ k : ℕ, Nonempty ((C.induce (nonLeafSet C)) ≃g SimpleGraph.pathGraph k) :=
  Iff.rfl

/-- A **degree-`Δ` caterpillar** is a caterpillar of maximum degree at most `Δ` (`main.tex:429`). -/
def IsDegreeCaterpillar {V : Type*} [Fintype V] (Δ : ℕ) (C : SimpleGraph V) : Prop :=
  IsCaterpillar C ∧ ∀ v : V, (by classical exact C.degree v) ≤ Δ

theorem isDegreeCaterpillar_iff {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V}
    [DecidableRel C.Adj] :
    IsDegreeCaterpillar Δ C ↔ IsCaterpillar C ∧ ∀ v : V, C.degree v ≤ Δ := by
  classical
  unfold IsDegreeCaterpillar
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  congr!

/-- A **`Δ`-legged caterpillar** is a caterpillar in which each segment has at most `Δ` legs
(`main.tex:430`). -/
def IsLeggedCaterpillar {V : Type*} [Fintype V] (Δ : ℕ) (C : SimpleGraph V) : Prop :=
  IsCaterpillar C ∧ ∀ v ∈ nonLeafSet C, leafNeighborCount C v ≤ Δ

theorem isLeggedCaterpillar_iff {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V} :
    IsLeggedCaterpillar Δ C ↔
      IsCaterpillar C ∧ ∀ v ∈ nonLeafSet C, leafNeighborCount C v ≤ Δ :=
  Iff.rfl

/-- A degree-`Δ` caterpillar is **full** if every spine vertex except possibly one outermost
spine vertex has full degree `Δ` (`main.tex:432-433`). -/
def IsFullDegreeCaterpillar {V : Type*} [Fintype V] (Δ : ℕ) (C : SimpleGraph V) : Prop :=
  IsDegreeCaterpillar Δ C ∧
  ∃ o : V, ∀ v ∈ nonLeafSet C,
    (by classical exact C.degree v) = Δ ∨
      (v = o ∧
        (by classical exact ((C.neighborFinset v).filter fun w ↦ w ∈ nonLeafSet C).card) ≤ 1)

theorem isFullDegreeCaterpillar_iff {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V}
    [DecidableRel C.Adj] :
    IsFullDegreeCaterpillar Δ C ↔
      IsDegreeCaterpillar Δ C ∧
      ∃ o : V, ∀ v ∈ nonLeafSet C,
        C.degree v = Δ ∨
          (v = o ∧
            (by classical exact
              ((C.neighborFinset v).filter fun w ↦ w ∈ nonLeafSet C).card) ≤ 1) := by
  classical
  unfold IsFullDegreeCaterpillar
  refine and_congr_right fun _ ↦ exists_congr fun o ↦ forall_congr' fun v ↦
    imp_congr_right fun _ ↦ ?_
  congr!

/-- A `Δ`-legged caterpillar is **full** if every spine vertex except possibly one outermost
spine vertex has `Δ` legs (`main.tex:432-433`). -/
def IsFullLeggedCaterpillar {V : Type*} [Fintype V] (Δ : ℕ) (C : SimpleGraph V) : Prop :=
  IsLeggedCaterpillar Δ C ∧
  ∃ o : V, ∀ v ∈ nonLeafSet C,
    leafNeighborCount C v = Δ ∨
      (v = o ∧
        (by classical exact ((C.neighborFinset v).filter fun w ↦ w ∈ nonLeafSet C).card) ≤ 1)

/-- The class `\Cater_\Delta` of all degree-`Δ` caterpillars on vertex set `V`. -/
def degreeCaterpillars (V : Type*) [Fintype V] (Δ : ℕ) : Set (SimpleGraph V) :=
  {C | IsDegreeCaterpillar Δ C}

theorem mem_degreeCaterpillars {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V} :
    C ∈ degreeCaterpillars V Δ ↔ IsDegreeCaterpillar Δ C :=
  Iff.rfl

/-- The class of all `Δ`-legged caterpillars on vertex set `V`. -/
def leggedCaterpillars (V : Type*) [Fintype V] (Δ : ℕ) : Set (SimpleGraph V) :=
  {C | IsLeggedCaterpillar Δ C}

theorem mem_leggedCaterpillars {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V} :
    C ∈ leggedCaterpillars V Δ ↔ IsLeggedCaterpillar Δ C :=
  Iff.rfl

theorem isDegreeCaterpillar_iff_maxDegree {V : Type*} [Fintype V] {Δ : ℕ} {C : SimpleGraph V}
    [DecidableRel C.Adj] :
    IsDegreeCaterpillar Δ C ↔ IsCaterpillar C ∧ C.maxDegree ≤ Δ := by
  classical
  constructor
  · rintro ⟨hcat, hdeg⟩
    refine ⟨hcat, ?_⟩
    unfold SimpleGraph.maxDegree
    cases hm : (Finset.image (fun v ↦ C.degree v) Finset.univ).max with
    | bot => simp
    | coe m =>
      simp only [WithBot.unbotD_coe]
      have hmem : m ∈ Finset.image (fun v ↦ C.degree v) Finset.univ := Finset.mem_of_max hm
      rcases Finset.mem_image.mp hmem with ⟨v, -, rfl⟩
      have hv := hdeg v
      convert hv
  · rintro ⟨hcat, hmax⟩
    refine ⟨hcat, fun v ↦ ?_⟩
    have hv : C.degree v ≤ C.maxDegree := C.degree_le_maxDegree v
    have hv' : C.degree v ≤ Δ := hv.trans hmax
    convert hv'

theorem isDegreeCaterpillar_mono {V : Type*} [Fintype V] {Δ₁ Δ₂ : ℕ} {C : SimpleGraph V}
    (hΔ : Δ₁ ≤ Δ₂) (hC : IsDegreeCaterpillar Δ₁ C) : IsDegreeCaterpillar Δ₂ C :=
  ⟨hC.1, fun v ↦ (hC.2 v).trans hΔ⟩

theorem isCaterpillar_iso {V W : Type*} [Fintype V] [Fintype W]
    {C : SimpleGraph V} {D : SimpleGraph W} (e : C ≃g D) :
    IsCaterpillar C ↔ IsCaterpillar D := by
  classical
  have hdeg : ∀ v : V, C.degree v = D.degree (e v) := fun v ↦ (e.degree_eq v).symm
  have hmem : ∀ v : V, v ∈ nonLeafSet C ↔ e v ∈ nonLeafSet D := fun v ↦ by
    rw [mem_nonLeafSet_iff, mem_nonLeafSet_iff, hdeg]
  let eNL : C.induce (nonLeafSet C) ≃g D.induce (nonLeafSet D) :=
    { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  constructor
  · rintro ⟨htree, k, ⟨hiso⟩⟩
    exact ⟨e.isTree_iff.mp htree, k, ⟨eNL.symm.trans hiso⟩⟩
  · rintro ⟨htree, k, ⟨hiso⟩⟩
    exact ⟨e.isTree_iff.mpr htree, k, ⟨eNL.trans hiso⟩⟩

theorem isDegreeCaterpillar_iso {V W : Type*} [Fintype V] [Fintype W] {Δ : ℕ}
    {C : SimpleGraph V} {D : SimpleGraph W} (e : C ≃g D) :
    IsDegreeCaterpillar Δ C ↔ IsDegreeCaterpillar Δ D := by
  classical
  constructor
  · rintro ⟨hcat, hdeg⟩
    refine ⟨(isCaterpillar_iso e).mp hcat, fun w ↦ ?_⟩
    have h1 := hdeg (e.symm w)
    have h2 : C.degree (e.symm w) = D.degree w := by
      have h := e.degree_eq (e.symm w)
      rw [e.apply_symm_apply] at h
      exact h.symm
    convert h2 ▸ h1
  · rintro ⟨hcat, hdeg⟩
    refine ⟨(isCaterpillar_iso e).mpr hcat, fun v ↦ ?_⟩
    have h1 := hdeg (e v)
    have h2 : C.degree v = D.degree (e v) := (e.degree_eq v).symm
    convert h2.symm ▸ h1

theorem isLeggedCaterpillar_iso {V W : Type*} [Fintype V] [Fintype W] {Δ : ℕ}
    {C : SimpleGraph V} {D : SimpleGraph W} (e : C ≃g D) :
    IsLeggedCaterpillar Δ C ↔ IsLeggedCaterpillar Δ D := by
  classical
  have hleaf : ∀ v : V, leafNeighborCount C v = leafNeighborCount D (e v) := fun v ↦ by
    unfold leafNeighborCount
    refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
      refine ⟨e.map_rel_iff.mpr hu.1, ?_⟩
      simpa [e.degree_eq u] using hu.2
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨by simpa using e.symm.map_rel_iff.mpr hw.1, ?_⟩
      have hd := e.degree_eq (e.symm w)
      rw [e.apply_symm_apply] at hd
      exact hd.symm.trans hw.2
  have hmem : ∀ v : V, v ∈ nonLeafSet C ↔ e v ∈ nonLeafSet D := fun v ↦ by
    rw [mem_nonLeafSet_iff, mem_nonLeafSet_iff, e.degree_eq]
  constructor
  · rintro ⟨hcat, hleg⟩
    refine ⟨(isCaterpillar_iso e).mp hcat, fun w hw ↦ ?_⟩
    have h1 := hleg (e.symm w) ((hmem (e.symm w)).mpr (by rw [e.apply_symm_apply]; exact hw))
    have h2 := hleaf (e.symm w)
    rw [e.apply_symm_apply] at h2
    omega
  · rintro ⟨hcat, hleg⟩
    refine ⟨(isCaterpillar_iso e).mpr hcat, fun v hv ↦ ?_⟩
    rw [hleaf v]
    exact hleg (e v) ((hmem v).mp hv)

/-! ### Constructive spine-and-legs layout of a caterpillar -/

/-- A constructive spine-and-legs decomposition of a caterpillar on vertex set `V`:
a nonempty duplicate-free spine list `spine` together with a segment assignment `segIdx`
sending each spine vertex `spine.get i` to `i`. -/
@[ext]
structure CaterpillarLayout (V : Type*) where
  /-- The ordered spine vertices `s_0, ..., s_{k-1}`. -/
  spine : List V
  /-- The segment index assigned to each vertex `v : V`. -/
  segIdx : V → Fin spine.length
  /-- The spine has at least one vertex. -/
  spine_ne_nil : spine ≠ []
  /-- Spine vertices are pairwise distinct. -/
  spine_nodup : spine.Nodup
  /-- Each spine vertex is assigned to its own segment. -/
  segIdx_spine : ∀ i : Fin spine.length, segIdx (spine.get i) = i

namespace CaterpillarLayout

/-- The spine vertex of segment `i`. -/
@[expose] def spineVert {V : Type*} (L : CaterpillarLayout V) (i : Fin L.spine.length) : V :=
  L.spine.get i

/-- Indexing characterization of `CaterpillarLayout.spineVert`. -/
theorem spineVert_eq_get {V : Type*} (L : CaterpillarLayout V) (i : Fin L.spine.length) :
    L.spineVert i = L.spine.get i :=
  rfl

/-- Whether `v` is the spine vertex of its segment. -/
def IsSpine {V : Type*} (L : CaterpillarLayout V) (v : V) : Prop :=
  L.spineVert (L.segIdx v) = v

theorem isSpine_iff {V : Type*} (L : CaterpillarLayout V) (v : V) :
    L.IsSpine v ↔ L.spineVert (L.segIdx v) = v :=
  Iff.rfl

/-- Whether `v` is a leg (not the spine vertex of its segment). -/
def IsLeg {V : Type*} (L : CaterpillarLayout V) (v : V) : Prop :=
  L.spineVert (L.segIdx v) ≠ v

theorem isLeg_iff {V : Type*} (L : CaterpillarLayout V) (v : V) :
    L.IsLeg v ↔ L.spineVert (L.segIdx v) ≠ v :=
  Iff.rfl

theorem isLeg_iff_not_isSpine {V : Type*} (L : CaterpillarLayout V) (v : V) :
    L.IsLeg v ↔ ¬L.IsSpine v :=
  Iff.rfl

/-- The set of vertices in segment `i`. -/
noncomputable def segVerts {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ L.segIdx v = i

theorem mem_segVerts {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) (v : V) :
    v ∈ L.segVerts i ↔ L.segIdx v = i := by
  classical
  simp [segVerts]

/-- The set of legs attached to spine vertex `i`. -/
noncomputable def legs {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ L.segIdx v = i ∧ v ≠ L.spineVert i

theorem mem_legs {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i : Fin L.spine.length) (v : V) :
    v ∈ L.legs i ↔ L.segIdx v = i ∧ v ≠ L.spineVert i := by
  classical
  simp [legs]

/-- Whether the layout satisfies the degree bound `Δ` at every spine vertex. -/
def HasMaxDegree {V : Type*} [Fintype V] (L : CaterpillarLayout V) (Δ : ℕ) : Prop :=
  ∀ i : Fin L.spine.length,
    (L.legs i).card + (if 0 < i.val then 1 else 0) +
      (if i.val + 1 < L.spine.length then 1 else 0) ≤ Δ

theorem hasMaxDegree_iff {V : Type*} [Fintype V] (L : CaterpillarLayout V) (Δ : ℕ) :
    L.HasMaxDegree Δ ↔
      ∀ i : Fin L.spine.length,
        (L.legs i).card + (if 0 < i.val then 1 else 0) +
          (if i.val + 1 < L.spine.length then 1 else 0) ≤ Δ :=
  Iff.rfl

/-- Whether every segment of the layout has at most `Δ` legs. -/
def HasMaxLegs {V : Type*} [Fintype V] (L : CaterpillarLayout V) (Δ : ℕ) : Prop :=
  ∀ i : Fin L.spine.length, (L.legs i).card ≤ Δ

theorem hasMaxLegs_iff {V : Type*} [Fintype V] (L : CaterpillarLayout V) (Δ : ℕ) :
    L.HasMaxLegs Δ ↔ ∀ i : Fin L.spine.length, (L.legs i).card ≤ Δ :=
  Iff.rfl

/-- The underlying simple graph of a caterpillar layout: consecutive spine vertices are
adjacent, and each leg is adjacent to the spine vertex of its segment. -/
def toSimpleGraph {V : Type*} (L : CaterpillarLayout V) : SimpleGraph V where
  Adj u v :=
    (L.IsSpine u ∧ L.IsSpine v ∧
      ((L.segIdx u).val + 1 = (L.segIdx v).val ∨ (L.segIdx v).val + 1 = (L.segIdx u).val)) ∨
    (L.IsSpine u ∧ L.IsLeg v ∧ L.segIdx u = L.segIdx v) ∨
    (L.IsLeg u ∧ L.IsSpine v ∧ L.segIdx u = L.segIdx v)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, hstep⟩ | ⟨hu, hv, hseg⟩ | ⟨hu, hv, hseg⟩
    · exact Or.inl ⟨hv, hu, hstep.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu, hseg.symm⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hseg.symm⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hstep⟩ | ⟨hu, hlu, _⟩ | ⟨hlu, hu, _⟩
    · omega
    · exact hlu hu
    · exact hlu hu⟩

theorem toSimpleGraph_adj {V : Type*} (L : CaterpillarLayout V) (u v : V) :
    L.toSimpleGraph.Adj u v ↔
      (L.IsSpine u ∧ L.IsSpine v ∧
        ((L.segIdx u).val + 1 = (L.segIdx v).val ∨ (L.segIdx v).val + 1 = (L.segIdx u).val)) ∨
      (L.IsSpine u ∧ L.IsLeg v ∧ L.segIdx u = L.segIdx v) ∨
      (L.IsLeg u ∧ L.IsSpine v ∧ L.segIdx u = L.segIdx v) :=
  Iff.rfl

end CaterpillarLayout

/-! ### Complexity-theoretic decision problem definitions -/

/-- An instance of **Graph in Caterpillar** (`GiC`, `main.tex:324-326`): an encoded graph `graph`,
maximum degree bound `maxDeg`, and target cost `bound`. -/
@[ext]
structure GiCInstance where
  /-- Input undirected graph, read as `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- Maximum degree bound `\Delta`. -/
  maxDeg : ℕ
  /-- Upper bound `W` on the embedding cost. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `GiCInstance`. -/
enc_structure encGiC : GiCInstance where
  graph : encGraph, maxDeg : encNat, bound : encNat

/-- **Graph in Caterpillar (`GiC`)**: does `x.graph.induced` admit a degree-`x.maxDeg`
caterpillar of embedding cost at most `x.bound`? -/
def GiC : Set GiCInstance :=
  {x | 2 ≤ x.maxDeg ∧ ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
    IsDegreeCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound}

theorem mem_GiC {x : GiCInstance} :
    x ∈ GiC ↔ 2 ≤ x.maxDeg ∧ ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
      IsDegreeCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound :=
  Iff.rfl

/-- An instance of **Graph in Caterpillar** for a fixed degree bound `Δ` (`main.tex:728-732`). -/
@[ext]
structure GiCFixedInstance where
  /-- Input undirected graph, read as `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- Upper bound `W` on the embedding cost. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `GiCFixedInstance`. -/
enc_structure encGiCFixed : GiCFixedInstance where
  graph : encGraph, bound : encNat

/-- **Graph in Caterpillar with fixed maximum degree `Δ`**: does `x.graph.induced` admit a
degree-`Δ` caterpillar of cost at most `x.bound`? -/
def GiCFixed (Δ : ℕ) : Set GiCFixedInstance :=
  {x | ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
    IsDegreeCaterpillar Δ C ∧ graphCost x.graph.induced C ≤ x.bound}

theorem mem_GiCFixed {Δ : ℕ} {x : GiCFixedInstance} :
    x ∈ GiCFixed Δ ↔ ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
      IsDegreeCaterpillar Δ C ∧ graphCost x.graph.induced C ≤ x.bound :=
  Iff.rfl

/-- **Tree in Caterpillar (`TiC`, `main.tex:1064-1069`)**: restriction of `GiC` to input graphs
that are trees. -/
def TiC : Set GiCInstance :=
  {x | x.graph.induced.IsTree ∧ 2 ≤ x.maxDeg ∧
    ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
      IsDegreeCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound}

theorem mem_TiC {x : GiCInstance} :
    x ∈ TiC ↔ x.graph.induced.IsTree ∧ 2 ≤ x.maxDeg ∧
      ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
        IsDegreeCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound :=
  Iff.rfl

/-- **Tree in `Δ`-legged Caterpillar** (`main.tex:1071`): variant of `TiC` bounding the number of
legs per segment instead of the maximum degree. -/
def TiCLegged : Set GiCInstance :=
  {x | x.graph.induced.IsTree ∧
    ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
      IsLeggedCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound}

theorem mem_TiCLegged {x : GiCInstance} :
    x ∈ TiCLegged ↔ x.graph.induced.IsTree ∧
      ∃ C : SimpleGraph {v // v ∈ x.graph.vertices},
        IsLeggedCaterpillar x.maxDeg C ∧ graphCost x.graph.induced C ≤ x.bound :=
  Iff.rfl

/-- An instance of the fixed-host variant of `TiC` (`main.tex:1742-1745`, Remark 2): an input
tree `tree`, an input host caterpillar `host`, and a cost bound `bound`. -/
@[ext]
structure TiCFixedHostInstance where
  /-- Input tree, read as `tree.induced`. -/
  tree : Graph
  /-- Input host caterpillar, read as `host.induced`. -/
  host : Graph
  /-- Upper bound `W` on the embedding cost. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `TiCFixedHostInstance`. -/
enc_structure encTiCFixedHost : TiCFixedHostInstance where
  tree : encGraph, host : encGraph, bound : encNat

/-- **Fixed-host Tree in Caterpillar** (`main.tex:1742-1745`): given a tree `T`, a caterpillar
`C'`, and `W ∈ ℕ`, is there a bijection `π : V(T) ≃ V(C')` with
`\sum_{uv \in E(T)} \dist_{C'}(\pi(u), \pi(v)) \le W`? -/
def TiCFixedHost : Set TiCFixedHostInstance :=
  {x | x.tree.induced.IsTree ∧ IsCaterpillar x.host.induced ∧
    ∃ π : {v // v ∈ x.tree.vertices} ≃ {w // w ∈ x.host.vertices},
      graphCost x.tree.induced (x.host.induced.comap π) ≤ x.bound}

theorem mem_TiCFixedHost {x : TiCFixedHostInstance} :
    x ∈ TiCFixedHost ↔ x.tree.induced.IsTree ∧ IsCaterpillar x.host.induced ∧
      ∃ π : {v // v ∈ x.tree.vertices} ≃ {w // w ∈ x.host.vertices},
        graphCost x.tree.induced (x.host.induced.comap π) ≤ x.bound :=
  Iff.rfl

end Papers.arxiv_2608_24510
