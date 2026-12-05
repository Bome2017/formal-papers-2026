module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_22828.AppendixDisjointPairs
public import Papers.arxiv_2606_22828.AppendixHamilton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six-Vertex Complement-Pair Hypergraphs and Equality-Case Rigidity

This module formalizes, in Lean with standard axioms, the complement-pair bijection between
simple graphs and `4`-uniform hypergraphs on six vertices (`complementPairHypergraph`,
`complementPairGraph`), along with the equality-case characterization showing that any six-vertex
`P_6`-free graph achieving `2M = 3m` gives a complete odd-bipartite `4`-graph
(`parityLabeling_of_two_mul_disjointEdgePairs_eq`). It also re-exports all six-vertex graph lemmas
from `AppendixHamilton` and `AppendixDisjointPairs`.

## Main declarations

- `Papers.arxiv_2606_22828.complementPairHypergraph`,
  `Papers.arxiv_2606_22828.complementPairGraph`,
  `Papers.arxiv_2606_22828.card_edgeFinset_complementPairGraph`,
  `Papers.arxiv_2606_22828.complementPairHypergraph_complementPairGraph`,
  `Papers.arxiv_2606_22828.parityLabeling_of_two_mul_disjointEdgePairs_eq`:
  complement-pair bijection between simple graphs and `4`-graphs on six vertices, and rigidity of
  the equality case `2M = 3m` as complete odd-bipartite `4`-graphs.

## Source correspondence

- `\label{APP:C6minus-direct-upper}`: Appendix A overview, `complementPairHypergraph`,
  `complementPairGraph`, `card_edgeFinset_complementPairGraph`,
  `complementPairHypergraph_complementPairGraph`, and
  `parityLabeling_of_two_mul_disjointEdgePairs_eq`.
- `\label{LEM:appendix-path-chvatal}`, `\label{LEM:appendix-P6-disjoint-pairs}`:
  re-exported via `Papers.arxiv_2606_22828.AppendixHamilton` and
  `Papers.arxiv_2606_22828.AppendixDisjointPairs`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2606_22828

/-! ### Complement-pair `4`-hypergraphs and equality-case rigidity -/

/-- The `4`-uniform complement-pair hypergraph associated to a finite simple graph `G`, whose
hyperedges are the `4`-element subsets `e ⊆ V` whose complement `V \ e` is an edge `{x, y}` of
`G`. -/
def complementPairHypergraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : TauCeti.UniformHypergraph 4 V where
  edges := (Finset.univ.powersetCard 4).filter fun e =>
    ∃ x y : V, x ≠ y ∧ Finset.univ \ e = {x, y} ∧ G.Adj x y
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `complementPairHypergraph G`. -/
lemma complementPairHypergraph_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    complementPairHypergraph G =
      ⟨(Finset.univ.powersetCard 4).filter
          (fun e => ∃ x y : V, x ≠ y ∧ Finset.univ \ e = {x, y} ∧ G.Adj x y),
        fun _ he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := rfl

/-- Membership characterization for hyperedges of `complementPairHypergraph G`. -/
@[simp, grind =] lemma mem_edges_complementPairHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Finset V} :
    e ∈ (complementPairHypergraph G).edges ↔
      #e = 4 ∧ ∃ x y : V, x ≠ y ∧ Finset.univ \ e = {x, y} ∧ G.Adj x y := by
  simp [complementPairHypergraph_def, Finset.mem_powersetCard]

/-- The simple graph of complement pairs associated to a `4`-uniform hypergraph `H` on `V`, where
distinct vertices `x ≠ y` are adjacent iff `V \ {x, y} ∈ H.edges`. -/
def complementPairGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 4 V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Finset.univ \ {x, y} ∈ H.edges
  symm.symm _ _ h := ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of `complementPairGraph H`. -/
lemma complementPairGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 4 V) :
    complementPairGraph H =
      { Adj := fun x y => x ≠ y ∧ Finset.univ \ {x, y} ∈ H.edges
        symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `complementPairGraph H`. -/
@[simp, grind =] lemma complementPairGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 4 V} {x y : V} :
    (complementPairGraph H).Adj x y ↔ x ≠ y ∧ Finset.univ \ {x, y} ∈ H.edges := Iff.rfl

/-- Decidable adjacency instance for `complementPairGraph H`. -/
instance instDecidableRelComplementPairGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 4 V) : DecidableRel (complementPairGraph H).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ Finset.univ \ {x, y} ∈ H.edges))

/-- On six vertices, `complementPairGraph H` has the same number of edges as `H`. -/
theorem card_edgeFinset_complementPairGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 4 V) [DecidableRel (complementPairGraph H).Adj]
    (hV : Fintype.card V = 6) :
    #(complementPairGraph H).edgeFinset = #H.edges := by
  refine Finset.card_bij (fun p _ => Finset.univ \ p.toFinset) (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun e he => ?_)
  · induction p using Sym2.ind with
    | h x y =>
      have hadj : (complementPairGraph H).Adj x y := (complementPairGraph H).mem_edgeFinset.mp hp
      rw [Sym2.toFinset_mk_eq]
      exact (complementPairGraph_adj.mp hadj).2
  · have hcomp : p₁.toFinset = p₂.toFinset := by
      have h1 : Finset.univ \ (Finset.univ \ p₁.toFinset) = p₁.toFinset := by ext z; simp
      have h2 : Finset.univ \ (Finset.univ \ p₂.toFinset) = p₂.toFinset := by ext z; simp
      rw [← h1, ← h2, h]
    induction p₁ using Sym2.ind with
    | h x₁ y₁ =>
      induction p₂ using Sym2.ind with
      | h x₂ y₂ =>
        have hne₁ : x₁ ≠ y₁ :=
          (complementPairGraph_adj.mp ((complementPairGraph H).mem_edgeFinset.mp hp₁)).1
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hcomp
        have hx₁ : x₁ ∈ ({x₂, y₂} : Finset V) := by rw [← hcomp]; simp
        have hy₁ : y₁ ∈ ({x₂, y₂} : Finset V) := by rw [← hcomp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
        rw [Sym2.eq_iff]
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
        · exact absurd rfl hne₁
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl hne₁
  · have he4 : #e = 4 := H.edge_card e he
    have hcard2 : #(Finset.univ \ e) = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, he4]
    rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hxy_eq⟩
    have he_eq : Finset.univ \ {x, y} = e := by rw [← hxy_eq]; ext z; simp
    refine ⟨s(x, y), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, complementPairGraph_adj]
      exact ⟨hxy, he_eq.symm ▸ he⟩
    · rw [Sym2.toFinset_mk_eq, he_eq]

/-- On six vertices, `complementPairHypergraph` is a left inverse to `complementPairGraph`. -/
@[simp] theorem complementPairHypergraph_complementPairGraph {V : Type*} [Fintype V]
    [DecidableEq V] (H : TauCeti.UniformHypergraph 4 V)
    [DecidableRel (complementPairGraph H).Adj] (hV : Fintype.card V = 6) :
    complementPairHypergraph (complementPairGraph H) = H := by
  ext e
  rw [mem_edges_complementPairHypergraph]
  constructor
  · rintro ⟨_, x, y, _, hcomp, hadj⟩
    have he_eq : Finset.univ \ {x, y} = e := by rw [← hcomp]; ext z; simp
    exact he_eq ▸ (complementPairGraph_adj.mp hadj).2
  · intro he
    have he4 : #e = 4 := H.edge_card e he
    have hcard2 : #(Finset.univ \ e) = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, he4]
    rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hxy_eq⟩
    have he_eq : Finset.univ \ {x, y} = e := by rw [← hxy_eq]; ext z; simp
    exact ⟨he4, x, y, hxy, hxy_eq, complementPairGraph_adj.mpr ⟨hxy, he_eq.symm ▸ he⟩⟩

/-- On six vertices, `complementPairGraph` is a left inverse to `complementPairHypergraph`. -/
@[simp] theorem complementPairGraph_complementPairHypergraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6) :
    complementPairGraph (complementPairHypergraph G) = G := by
  ext x y
  rw [complementPairGraph_adj, mem_edges_complementPairHypergraph]
  constructor
  · rintro ⟨hxy_ne, _, a, b, hab, hcomp, hadj⟩
    have hpair : ({x, y} : Finset V) = {a, b} := by
      have h : Finset.univ \ (Finset.univ \ ({x, y} : Finset V)) = {x, y} := by ext z; simp
      rw [← h, hcomp]
    have hx : x ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
    have hy : y ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy_ne
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy_ne
  · intro hadj
    have hxy : x ≠ y := hadj.ne
    have hcard4 : #(Finset.univ \ ({x, y} : Finset V)) = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
        Finset.card_pair hxy]
    have hcomp : Finset.univ \ (Finset.univ \ ({x, y} : Finset V)) = {x, y} := by ext z; simp
    exact ⟨hxy, hcard4, x, y, hxy, hcomp, hadj⟩

/-- Helper converting a subset `S ⊆ V` whose indicator `χ : V → ZMod 2` determines edges of `G`
via `(#S : ZMod 2) + χ x + χ y = 1` into a parity characterization of
`complementPairHypergraph G`. -/
private lemma parityLabeling_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6) (S : Finset V)
    (hadj_iff : ∀ x y : V, x ≠ y →
      (G.Adj x y ↔
        (#S : ZMod 2) + (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) = 1)) :
    ∃ χ : V → ZMod 2, ∀ e : Finset V, #e = 4 →
      (e ∈ (complementPairHypergraph G).edges ↔ ∑ u ∈ e, χ u = 1) := by
  let χ : V → ZMod 2 := fun z => if z ∈ S then 1 else 0
  have hzmod2_self : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
  have hsum_univ : ∑ w : V, χ w = (#S : ZMod 2) := by
    dsimp [χ]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun w => w ∈ S) = S := by ext w; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨χ, fun e he4 => ?_⟩
  have hcard2 : #(Finset.univ \ e) = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, he4]
  rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hxy_eq⟩
  have hdisj : Disjoint e {x, y} := by
    rw [← hxy_eq]; exact disjoint_sdiff_self_right
  have hunion : e ∪ {x, y} = Finset.univ := by
    rw [← hxy_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsum_split : (#S : ZMod 2) = (∑ u ∈ e, χ u) + χ x + χ y := by
    rw [← hsum_univ, ← hunion, Finset.sum_union hdisj, Finset.sum_pair hxy, add_assoc]
  have hsum_e : ∑ u ∈ e, χ u = (#S : ZMod 2) + χ x + χ y := by
    rw [hsum_split]
    have : (∑ u ∈ e, χ u) + χ x + χ y + χ x + χ y =
        (∑ u ∈ e, χ u) + (χ x + χ x) + (χ y + χ y) := by ring
    rw [this, hzmod2_self, hzmod2_self, add_zero, add_zero]
  rw [hsum_e, mem_edges_complementPairHypergraph]
  refine ⟨fun ⟨_, a, b, hab, hab_eq, hadj⟩ => ?_, fun hpar => ?_⟩
  · have hpair : ({a, b} : Finset V) = {x, y} := hab_eq.symm.trans hxy_eq
    have ha : a ∈ ({x, y} : Finset V) := by rw [← hpair]; simp
    have hb : b ∈ ({x, y} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact (hadj_iff a b hab).mp hadj
    · exact (hadj_iff b a hab.symm).mp hadj.symm
    · exact absurd rfl hab
  · exact ⟨he4, x, y, hxy, hxy_eq, (hadj_iff x y hxy).mpr hpar⟩

/-- Structure of six-vertex graphs with degree sequence `(2, 2, 2, 2, 4, 4)` and no Hamilton path:
the two degree-`4` vertices `u, v` must be non-adjacent, so `G` is `K_{2, 4}` with parts `{u, v}`
and `V \ {u, v}`. -/
private lemma k24_of_degrees_222244 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) {u v : V} (huv : u ≠ v)
    (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hdW : ∀ w : V, w ≠ u → w ≠ v → G.degree w = 2) :
    ∀ x y : V, x ≠ y →
      (G.Adj x y ↔ (x ∈ ({u, v} : Finset V) ↔ y ∉ ({u, v} : Finset V))) := by
  let W : Finset V := Finset.univ \ {u, v}
  have hW_card : #W = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_pair huv]
  -- First prove `¬ G.Adj u v`; otherwise `G` contains a Hamilton path `w₃ - u - w₂ - w₁ - v - w₄`.
  have hnot_uv : ¬ G.Adj u v := by
    intro hadj_uv
    have huW_card : #(W \ G.neighborFinset u) = 1 := by
      have hinter : W ∩ G.neighborFinset u = G.neighborFinset u \ {v} := by
        ext z
        simp only [W, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.mem_neighborFinset, true_and, not_or]
        exact ⟨fun ⟨⟨_, hzv⟩, hzu⟩ => ⟨hzu, hzv⟩,
          fun ⟨hzu, hzv⟩ => ⟨⟨hzu.ne.symm, hzv⟩, hzu⟩⟩
      have hcard_inter : #(W ∩ G.neighborFinset u) = 3 := by
        rw [hinter, Finset.card_sdiff_of_subset (by simp [hadj_uv]),
          G.card_neighborFinset_eq_degree, hdu, Finset.card_singleton]
      have := Finset.card_sdiff_add_card_inter W (G.neighborFinset u)
      omega
    have hvW_card : #(W \ G.neighborFinset v) = 1 := by
      have hinter : W ∩ G.neighborFinset v = G.neighborFinset v \ {u} := by
        ext z
        simp only [W, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.mem_neighborFinset, true_and, not_or]
        exact ⟨fun ⟨⟨hzu, _⟩, hzv⟩ => ⟨hzv, hzu⟩,
          fun ⟨hzv, hzu⟩ => ⟨⟨hzu, hzv.ne.symm⟩, hzv⟩⟩
      have hcard_inter : #(W ∩ G.neighborFinset v) = 3 := by
        rw [hinter, Finset.card_sdiff_of_subset (by simp [hadj_uv.symm]),
          G.card_neighborFinset_eq_degree, hdv, Finset.card_singleton]
      have := Finset.card_sdiff_add_card_inter W (G.neighborFinset v)
      omega
    rcases Finset.card_eq_one.mp huW_card with ⟨w₁, hw₁_eq⟩
    rcases Finset.card_eq_one.mp hvW_card with ⟨w₂, hw₂_eq⟩
    have hw₁_mem : w₁ ∈ W \ G.neighborFinset u := by rw [hw₁_eq]; simp
    have hw₂_mem : w₂ ∈ W \ G.neighborFinset v := by rw [hw₂_eq]; simp
    have hw₁W : w₁ ∈ W := (Finset.mem_sdiff.mp hw₁_mem).1
    have hw₂W : w₂ ∈ W := (Finset.mem_sdiff.mp hw₂_mem).1
    have hnot_uw₁ : ¬ G.Adj u w₁ :=
      (SimpleGraph.mem_neighborFinset G u w₁).not.mp (Finset.mem_sdiff.mp hw₁_mem).2
    have hnot_vw₂ : ¬ G.Adj v w₂ :=
      (SimpleGraph.mem_neighborFinset G v w₂).not.mp (Finset.mem_sdiff.mp hw₂_mem).2
    have hu_adj_of_ne : ∀ w ∈ W, w ≠ w₁ → G.Adj u w := by
      intro w hwW hne
      by_contra hnadj
      have : w ∈ W \ G.neighborFinset u :=
        Finset.mem_sdiff.mpr ⟨hwW, (SimpleGraph.mem_neighborFinset G u w).not.mpr hnadj⟩
      rw [hw₁_eq, Finset.mem_singleton] at this
      exact hne this
    have hv_adj_of_ne : ∀ w ∈ W, w ≠ w₂ → G.Adj v w := by
      intro w hwW hne
      by_contra hnadj
      have : w ∈ W \ G.neighborFinset v :=
        Finset.mem_sdiff.mpr ⟨hwW, (SimpleGraph.mem_neighborFinset G v w).not.mpr hnadj⟩
      rw [hw₂_eq, Finset.mem_singleton] at this
      exact hne this
    -- Any `w ∈ W` with `w ≠ w₁` and `w ≠ w₂` has `G.neighborFinset w = {u, v}`.
    have hN_other : ∀ w ∈ W, w ≠ w₁ → w ≠ w₂ → G.neighborFinset w = {u, v} := by
      intro w hwW h1 h2
      have hw_ne : w ≠ u ∧ w ≠ v := by simpa [W, not_or] using hwW
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact (hu_adj_of_ne w hwW h1).symm
        · exact (hv_adj_of_ne w hwW h2).symm
      · rw [G.card_neighborFinset_eq_degree, hdW w hw_ne.1 hw_ne.2, Finset.card_pair huv]
    have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v := by simpa [W, not_or] using hw₁W
    have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v := by simpa [W, not_or] using hw₂W
    -- `w₁` cannot equal `w₂`, or else `w₁` would have degree `0 ≠ 2`.
    have hw₁₂ : w₁ ≠ w₂ := by
      intro heq
      have hemp : G.neighborFinset w₁ = ∅ := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hadj
        by_cases hzu : z = u
        · exact hnot_uw₁ (hzu ▸ hadj.symm)
        · by_cases hzv : z = v
          · exact hnot_vw₂ (heq ▸ hzv ▸ hadj.symm)
          · by_cases hzw₁ : z = w₁
            · exact G.loopless.irrefl w₁ (hzw₁ ▸ hadj)
            · have hzW : z ∈ W := by simp [W, hzu, hzv]
              have hNz := hN_other z hzW hzw₁ (heq ▸ hzw₁)
              have hmem_z : w₁ ∈ G.neighborFinset z :=
                (SimpleGraph.mem_neighborFinset G z w₁).mpr hadj.symm
              rw [hNz] at hmem_z
              simp [hw₁_ne.1, hw₁_ne.2] at hmem_z
      have h0 : G.degree w₁ = 0 := by rw [← G.card_neighborFinset_eq_degree, hemp]; simp
      have h2 := hdW w₁ hw₁_ne.1 hw₁_ne.2
      omega
    -- Now `G.neighborFinset w₁ ⊆ {v, w₂}`, forcing `G.Adj w₁ w₂`.
    have hw₁_sub : G.neighborFinset w₁ ⊆ {v, w₂} := by
      intro z hz
      have hadj : G.Adj w₁ z := (SimpleGraph.mem_neighborFinset G w₁ z).mp hz
      by_cases hzu : z = u
      · exact absurd (hzu ▸ hadj.symm) hnot_uw₁
      · by_cases hzv : z = v
        · simp [hzv]
        · by_cases hzw₁ : z = w₁
          · exact absurd (hzw₁ ▸ hadj) (G.loopless.irrefl w₁)
          · by_cases hzw₂ : z = w₂
            · simp [hzw₂]
            · have hzW : z ∈ W := by simp [W, hzu, hzv]
              have hNz := hN_other z hzW hzw₁ hzw₂
              have hmem_z : w₁ ∈ G.neighborFinset z :=
                (SimpleGraph.mem_neighborFinset G z w₁).mpr hadj.symm
              rw [hNz] at hmem_z
              simp [hw₁_ne.1, hw₁_ne.2] at hmem_z
    have hw₁_N : G.neighborFinset w₁ = {v, w₂} := by
      apply Finset.eq_of_subset_of_card_le hw₁_sub
      rw [Finset.card_pair hw₂_ne.2.symm, G.card_neighborFinset_eq_degree,
        hdW w₁ hw₁_ne.1 hw₁_ne.2]
    have hadj_w₁w₂ : G.Adj w₁ w₂ :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (by rw [hw₁_N]; simp)
    -- Pick the remaining two vertices `{w₃, w₄} = W \ {w₁, w₂}`.
    have hrem_card : #(W \ {w₁, w₂}) = 2 := by
      have hsub : ({w₁, w₂} : Finset V) ⊆ W := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, hW_card, Finset.card_pair hw₁₂]
    rcases Finset.card_eq_two.mp hrem_card with ⟨w₃, w₄, hw₃₄, hw₃₄_eq⟩
    have hw₃_mem : w₃ ∈ W \ {w₁, w₂} := by rw [hw₃₄_eq]; simp
    have hw₄_mem : w₄ ∈ W \ {w₁, w₂} := by rw [hw₃₄_eq]; simp
    rcases Finset.mem_sdiff.mp hw₃_mem with ⟨hw₃W, hw₃_not⟩
    rcases Finset.mem_sdiff.mp hw₄_mem with ⟨hw₄W, hw₄_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₃_not hw₄_not
    have hw₃_ne : w₃ ≠ u ∧ w₃ ≠ v := by simpa [W, not_or] using hw₃W
    have hw₄_ne : w₄ ≠ u ∧ w₄ ≠ v := by simpa [W, not_or] using hw₄W
    -- `w₃ - u - w₂ - w₁ - v - w₄` is a Hamilton path in `G`.
    let path6 : Fin 6 → V := ![w₃, u, w₂, w₁, v, w₄]
    have hpath6_inj : Function.Injective path6 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [path6] at hab
      · rfl
      · exact absurd hab hw₃_ne.1
      · exact absurd hab hw₃_not.2
      · exact absurd hab hw₃_not.1
      · exact absurd hab hw₃_ne.2
      · exact absurd hab hw₃₄
      · exact absurd hab.symm hw₃_ne.1
      · rfl
      · exact absurd hab.symm hw₂_ne.1
      · exact absurd hab.symm hw₁_ne.1
      · exact absurd hab huv
      · exact absurd hab.symm hw₄_ne.1
      · exact absurd hab.symm hw₃_not.2
      · exact absurd hab hw₂_ne.1
      · rfl
      · exact absurd hab.symm hw₁₂
      · exact absurd hab hw₂_ne.2
      · exact absurd hab.symm hw₄_not.2
      · exact absurd hab.symm hw₃_not.1
      · exact absurd hab hw₁_ne.1
      · exact absurd hab hw₁₂
      · rfl
      · exact absurd hab hw₁_ne.2
      · exact absurd hab.symm hw₄_not.1
      · exact absurd hab.symm hw₃_ne.2
      · exact absurd hab.symm huv
      · exact absurd hab.symm hw₂_ne.2
      · exact absurd hab.symm hw₁_ne.2
      · rfl
      · exact absurd hab.symm hw₄_ne.2
      · exact absurd hab.symm hw₃₄
      · exact absurd hab hw₄_ne.1
      · exact absurd hab hw₄_not.2
      · exact absurd hab hw₄_not.1
      · exact absurd hab hw₄_ne.2
      · rfl
    exact hnoP6 (hasHamiltonPath_of_six_verts hV path6 hpath6_inj
      (hu_adj_of_ne w₃ hw₃W hw₃_not.1).symm
      (hu_adj_of_ne w₂ hw₂W hw₁₂.symm)
      hadj_w₁w₂.symm
      (hv_adj_of_ne w₁ hw₁W hw₁₂).symm
      (hv_adj_of_ne w₄ hw₄W hw₄_not.2))
  -- From `¬ G.Adj u v`, both `u` and `v` have neighbor set `W`, and every `w ∈ W` has `{u, v}`.
  have hNu : G.neighborFinset u = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have huz := (SimpleGraph.mem_neighborFinset G u z).mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huz.ne.symm, fun hzv => hnot_uv (hzv ▸ huz)⟩
    · rw [hW_card, G.card_neighborFinset_eq_degree, hdu]
  have hNv : G.neighborFinset v = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hvz := (SimpleGraph.mem_neighborFinset G v z).mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hzu => hnot_uv (hzu ▸ hvz.symm), hvz.ne.symm⟩
    · rw [hW_card, G.card_neighborFinset_eq_degree, hdv]
  have hNw : ∀ w ∈ W, G.neighborFinset w = {u, v} := by
    intro w hwW
    have hw_ne : w ≠ u ∧ w ≠ v := by simpa [W, not_or] using hwW
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ((SimpleGraph.mem_neighborFinset G z w).mp (hNu.symm ▸ hwW)).symm
      · exact ((SimpleGraph.mem_neighborFinset G z w).mp (hNv.symm ▸ hwW)).symm
    · rw [G.card_neighborFinset_eq_degree, hdW w hw_ne.1 hw_ne.2, Finset.card_pair huv]
  intro x y hxy
  by_cases hx : x ∈ ({u, v} : Finset V)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [← SimpleGraph.mem_neighborFinset, hNu]
      simp [W, huv, hxy.symm]
    · rw [← SimpleGraph.mem_neighborFinset, hNv]
      simp [W, huv.symm, hxy.symm]
  · have hxW : x ∈ W := by simpa [W] using hx
    rw [← SimpleGraph.mem_neighborFinset, hNw x hxW]
    simp only [Finset.mem_insert, Finset.mem_singleton, hx, false_iff, not_not]

/-- **Equality-case rigidity for six-vertex `P_6`-free graphs**: if `Fintype.card V = 6`,
`G` has no Hamiltonian path, and `2 * disjointEdgePairs G = 3 * #G.edgeFinset`, then the
complement-pair `4`-graph `complementPairHypergraph G` is complete odd-bipartite, i.e., there exists
a coloring `χ : V → ZMod 2` such that for every `4`-element subset `e ⊆ V`,
`e ∈ (complementPairHypergraph G).edges ↔ ∑ u ∈ e, χ u = 1`. -/
theorem parityLabeling_of_two_mul_disjointEdgePairs_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hnoP6 : ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian)
    (heq : 2 * disjointEdgePairs G = 3 * #G.edgeFinset) :
    ∃ χ : V → ZMod 2, ∀ e : Finset V, #e = 4 →
      (e ∈ (complementPairHypergraph G).edges ↔ ∑ u ∈ e, χ u = 1) := by
  have hid := two_mul_disjointEdgePairs_eq G
  have hsq_eq : ∑ v : V, (G.degree v : ℤ) ^ 2 =
      (#G.edgeFinset : ℤ) * ((#G.edgeFinset : ℤ) - 2) := by
    have heq_int : 2 * (disjointEdgePairs G : ℤ) = 3 * (#G.edgeFinset : ℤ) := by exact_mod_cast heq
    linarith
  obtain ⟨π6, hmono, hsort⟩ := exists_degreeSortEquiv6 G hV
  let d : Fin 6 → ℤ := fun i => (G.degree (π6 i) : ℤ)
  have hd_nonneg : ∀ i : Fin 6, 0 ≤ d i := fun i => Nat.cast_nonneg _
  have hd_le5 : ∀ i : Fin 6, d i ≤ 5 := by
    intro i
    have hlt : G.degree (π6 i) < 6 := by
      calc G.degree (π6 i) < Fintype.card V := G.degree_lt_card_verts (π6 i)
        _ = 6 := hV
    change (G.degree (π6 i) : ℤ) ≤ 5
    omega
  have hd_mono : ∀ i j : Fin 6, i ≤ j → d i ≤ d j := fun i j hij =>
    Int.ofNat_le.mpr (hmono hij)
  have hd01 := hd_mono 0 1 (by decide)
  have hd12 := hd_mono 1 2 (by decide)
  have hd23 := hd_mono 2 3 (by decide)
  have hd34 := hd_mono 3 4 (by decide)
  have hd45 := hd_mono 4 5 (by decide)
  let m : ℤ := (#G.edgeFinset : ℤ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hsum_d : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 2 * m := by
    have h1 : ∑ i : Fin 6, G.degree (π6 i) = ∑ v : V, G.degree v :=
      Equiv.sum_comp π6 (fun v => G.degree v)
    rw [G.sum_degrees_eq_twice_card_edges, Fin.sum_univ_six] at h1
    change (G.degree (π6 0) : ℤ) + (G.degree (π6 1) : ℤ) + (G.degree (π6 2) : ℤ) +
      (G.degree (π6 3) : ℤ) + (G.degree (π6 4) : ℤ) + (G.degree (π6 5) : ℤ) =
      2 * (#G.edgeFinset : ℤ)
    omega
  have hsum_sq : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 = m * (m - 2) := by
    rw [← hsq_eq, ← Equiv.sum_comp π6 (fun v => (G.degree v : ℤ) ^ 2), Fin.sum_univ_six]
  -- Helper for `m = 0` (`G` has no edges, take `S = ∅`, `χ = 0`).
  have case_m0 : m = 0 →
      ∃ χ : V → ZMod 2, ∀ e : Finset V, #e = 4 →
        (e ∈ (complementPairHypergraph G).edges ↔ ∑ u ∈ e, χ u = 1) := by
    intro hm0
    have hemp : #G.edgeFinset = 0 := Int.ofNat.inj hm0
    rw [Finset.card_eq_zero] at hemp
    refine parityLabeling_of_subset G hV ∅ fun x y _ => ?_
    have hnadj : ¬ G.Adj x y := fun h => by
      have : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
      rw [hemp] at this; exact Finset.notMem_empty _ this
    simp [hnadj]
  have hfail := chvatal_failure_six G hV hnoP6 hsort
  change (d 0 = 0 ∧ d 5 ≤ 4) ∨ (d 1 ≤ 1 ∧ d 4 ≤ 3) ∨ (d 2 ≤ 2 ∧ d 3 ≤ 2) at hfail
  have hd0 := hd_nonneg 0; have hd5 := hd_le5 5
  rcases hfail with ⟨hA0, hA5⟩ | ⟨hB1, hB4⟩ | ⟨hC2, hC3⟩
  · -- Case (A): `d 0 = 0, d 5 ≤ 4` forces `m = 0` or `m = 10` (`d = [0, 4, 4, 4, 4, 4]`).
    have hm10 : m ≤ 10 := by linarith
    have hs1 : d 1 + d 2 + d 3 + d 4 + d 5 = 2 * m := by linarith
    have hm_prod : m * (10 - m) = 0 := by
      have h1 : 0 ≤ m * (10 - m) := mul_nonneg hm_nonneg (by linarith)
      have hcs5 : 4 * m ^ 2 ≤ 5 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
        have hsq : 0 ≤ (5 * d 1 - 2 * m) ^ 2 + (5 * d 2 - 2 * m) ^ 2 +
            (5 * d 3 - 2 * m) ^ 2 + (5 * d 4 - 2 * m) ^ 2 + (5 * d 5 - 2 * m) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
        have hid : (5 * d 1 - 2 * m) ^ 2 + (5 * d 2 - 2 * m) ^ 2 +
            (5 * d 3 - 2 * m) ^ 2 + (5 * d 4 - 2 * m) ^ 2 + (5 * d 5 - 2 * m) ^ 2 =
            25 * (d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 20 * m ^ 2 := by
          linear_combination (-20 * m) * hs1
        linarith
      have h0sq : d 0 ^ 2 = 0 := by rw [hA0]; norm_num
      have h2 : 5 * (m * (10 - m)) ≤ 0 := by
        have : 5 * (m * (10 - m)) = 20 * m ^ 2 - 25 * (m * (m - 2)) := by ring
        linarith
      linarith
    rcases mul_eq_zero.mp hm_prod with hm0 | hm10_eq
    · exact case_m0 hm0
    · have hm_val : m = 10 := by linarith
      have hd_all4 : d 1 = 4 ∧ d 2 = 4 ∧ d 3 = 4 ∧ d 4 = 4 ∧ d 5 = 4 := by omega
      let v₀ := π6 0
      have hv₀_deg : G.degree v₀ = 0 := Int.ofNat.inj (show (G.degree v₀ : ℤ) = 0 from hA0)
      have hiso : ∀ w : V, ¬ G.Adj v₀ w := fun w h => by
        have := h.degree_pos_left; omega
      have hd_ne0 : ∀ i : Fin 6, i ≠ 0 → d i = 4 := by
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · exact hd_all4.1
        · exact hd_all4.2.1
        · exact hd_all4.2.2.1
        · exact hd_all4.2.2.2.1
        · exact hd_all4.2.2.2.2
      have hdeg4 : ∀ w : V, w ≠ v₀ → G.degree w = 4 := by
        intro w hw
        have hidx0 : π6.symm w ≠ 0 :=
          fun h => hw (by rw [← π6.apply_symm_apply w]; exact congrArg π6 h)
        have hval : (G.degree (π6 (π6.symm w)) : ℤ) = 4 := hd_ne0 (π6.symm w) hidx0
        have hnat : G.degree (π6 (π6.symm w)) = 4 := Int.ofNat.inj hval
        rwa [π6.apply_symm_apply] at hnat
      -- `G` is `K_5` on `univ \ {v₀}` and `v₀` is isolated; take `S = {v₀}`.
      refine parityLabeling_of_subset G hV {v₀} fun x y hxy => ?_
      rw [Finset.card_singleton, Nat.cast_one]
      simp only [Finset.mem_singleton]
      by_cases hxv : x = v₀
      · subst hxv
        simp [hxy.symm, hiso y]
      · by_cases hyv : y = v₀
        · subst hyv
          have hnot : ¬ G.Adj x v₀ := fun h => hiso x h.symm
          simp [hxv, hnot]
        · have hNx : G.neighborFinset x = (Finset.univ \ {v₀}) \ {x} := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              have hxz := (SimpleGraph.mem_neighborFinset G x z).mp hz
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · exact Finset.notMem_singleton.mpr (fun hzv => hiso x (hzv ▸ hxz).symm)
              · exact Finset.notMem_singleton.mpr hxz.ne.symm
            · rw [Finset.card_sdiff_of_subset (by simp [hxv]),
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
                Finset.card_singleton, Finset.card_singleton, G.card_neighborFinset_eq_degree,
                hdeg4 x hxv]
          have hadj : G.Adj x y := by
            rw [← SimpleGraph.mem_neighborFinset, hNx]
            simp [hyv, hxy.symm]
          simp [hxv, hyv, hadj]
  · -- Case (B): `d 1 ≤ 1, d 4 ≤ 3` forces `m = 0` (`m = 6, 7, 8` give contradictions).
    have hm8 : m ≤ 8 := by linarith
    by_cases hm6 : m ≤ 6
    · have hcs6 : 4 * m ^ 2 ≤ 6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
        have hsq : 0 ≤ (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
        have hid : (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 =
            9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
          linear_combination (-6 * m) * hsum_d
        linarith
      have hm_prod : 2 * m * (6 - m) = 0 := by
        have h1 : 0 ≤ 2 * m * (6 - m) := mul_nonneg (by linarith) (by linarith)
        have h2 : 2 * m * (6 - m) ≤ 0 := by
          have : 2 * m * (6 - m) = 4 * m ^ 2 - 6 * (m * (m - 2)) := by ring
          linarith
        linarith
      have hm0_or_6 : m = 0 ∨ m = 6 := by
        rcases mul_eq_zero.mp hm_prod with h | h <;> omega
      rcases hm0_or_6 with hm0 | hm6_eq
      · exact case_m0 hm0
      · exfalso
        rw [hm6_eq] at hsum_d hsum_sq
        have hsq_id : (3 * d 0 - 6) ^ 2 + (3 * d 1 - 6) ^ 2 + (3 * d 2 - 6) ^ 2 +
            (3 * d 3 - 6) ^ 2 + (3 * d 4 - 6) ^ 2 + (3 * d 5 - 6) ^ 2 = 0 := by
          linear_combination 9 * hsum_sq - 36 * hsum_d
        have hle0 : (3 * d 1 - 6) ^ 2 ≤ 0 := by
          linarith [sq_nonneg (3 * d 0 - 6), sq_nonneg (3 * d 2 - 6),
            sq_nonneg (3 * d 3 - 6), sq_nonneg (3 * d 4 - 6), sq_nonneg (3 * d 5 - 6)]
        have hzero : 3 * d 1 - 6 = 0 := sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
        omega
    · exfalso
      have hm78 : m = 7 ∨ m = 8 := by omega
      rcases hm78 with hm7 | hm8_eq
      · rw [hm7] at hsum_d hsum_sq
        let s := d 0 + d 1
        have hs0 : 0 ≤ s := by linarith
        have hs2 : s ≤ 2 := by linarith
        have hcs2 : s ^ 2 ≤ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
          have : 2 * (d 0 ^ 2 + d 1 ^ 2) - s ^ 2 = (d 0 - d 1) ^ 2 := by ring
          linarith [sq_nonneg (d 0 - d 1)]
        have hcs4 : (14 - s) ^ 2 ≤ 4 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
          have hs25 : d 2 + d 3 + d 4 + d 5 = 14 - s := by linarith
          have hsq : 0 ≤ (4 * d 2 - (14 - s)) ^ 2 + (4 * d 3 - (14 - s)) ^ 2 +
              (4 * d 4 - (14 - s)) ^ 2 + (4 * d 5 - (14 - s)) ^ 2 :=
            add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
              (sq_nonneg _)) (sq_nonneg _)
          have hid : (4 * d 2 - (14 - s)) ^ 2 + (4 * d 3 - (14 - s)) ^ 2 +
              (4 * d 4 - (14 - s)) ^ 2 + (4 * d 5 - (14 - s)) ^ 2 =
              16 * (d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 4 * (14 - s) ^ 2 := by
            linear_combination (-8 * (14 - s)) * hs25
          linarith
        have hmul : 0 ≤ (2 - s) * (22 - 3 * s) :=
          mul_nonneg (by linarith) (by linarith)
        have hcomb : 2 * s ^ 2 + (14 - s) ^ 2 - 140 = (2 - s) * (22 - 3 * s) + 12 := by ring
        linarith
      · rw [hm8_eq] at hsum_d hsum_sq
        have : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 ∧ d 5 = 5 := by omega
        rcases this with ⟨h0, h1, h2, h3, h4, h5⟩
        rw [h0, h1, h2, h3, h4, h5] at hsum_sq; norm_num at hsum_sq
  · -- Case (C): `d 2 ≤ 2, d 3 ≤ 2` gives `m = 0`, `m = 6` (`2 K_3`), or `m = 8` (`K_{2, 4}`).
    have hm9 : m ≤ 9 := by linarith
    by_cases hm6 : m ≤ 6
    · have hcs6 : 4 * m ^ 2 ≤ 6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) := by
        have hsq : 0 ≤ (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
        have hid : (3 * d 0 - m) ^ 2 + (3 * d 1 - m) ^ 2 + (3 * d 2 - m) ^ 2 +
            (3 * d 3 - m) ^ 2 + (3 * d 4 - m) ^ 2 + (3 * d 5 - m) ^ 2 =
            9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) - 6 * m ^ 2 := by
          linear_combination (-6 * m) * hsum_d
        linarith
      have hm_prod : 2 * m * (6 - m) = 0 := by
        have h1 : 0 ≤ 2 * m * (6 - m) := mul_nonneg (by linarith) (by linarith)
        have h2 : 2 * m * (6 - m) ≤ 0 := by
          have : 2 * m * (6 - m) = 4 * m ^ 2 - 6 * (m * (m - 2)) := by ring
          linarith
        linarith
      have hm0_or_6 : m = 0 ∨ m = 6 := by
        rcases mul_eq_zero.mp hm_prod with h | h <;> omega
      rcases hm0_or_6 with hm0 | hm6_eq
      · exact case_m0 hm0
      · -- `m = 6`: all degrees equal `2`, so `G` is two disjoint triangles `A` and `V \ A`.
        rw [hm6_eq] at hsum_d hsum_sq
        have hsq0 : (d 0 - 2) ^ 2 + (d 1 - 2) ^ 2 + (d 2 - 2) ^ 2 +
            (d 3 - 2) ^ 2 + (d 4 - 2) ^ 2 + (d 5 - 2) ^ 2 = 0 := by
          linear_combination hsum_sq - 4 * hsum_d
        have hd_reg : ∀ i : Fin 6, d i = 2 := by
          intro i
          have hle : (d i - 2) ^ 2 ≤ 0 := by
            fin_cases i <;> dsimp <;> linarith [sq_nonneg (d 0 - 2), sq_nonneg (d 1 - 2),
              sq_nonneg (d 2 - 2), sq_nonneg (d 3 - 2), sq_nonneg (d 4 - 2),
              sq_nonneg (d 5 - 2)]
          have := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
          omega
        have hdeg2 : ∀ v : V, G.degree v = 2 := by
          intro v
          have h : (G.degree (π6 (π6.symm v)) : ℤ) = 2 := hd_reg (π6.symm v)
          have hnat : G.degree (π6 (π6.symm v)) = 2 := Int.ofNat.inj h
          rwa [π6.apply_symm_apply] at hnat
        rcases exists_two_triangles_or_degree_ge_four G hV hnoP6 (fun v => (hdeg2 v).ge) with
          ⟨A, hA3, hAtri⟩ | ⟨u, hu4⟩
        · refine parityLabeling_of_subset G hV A fun x y hxy => ?_
          rw [hA3, hAtri x y]
          have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
          have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
          rw [h3]
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, hxy, h111]
        · have := hdeg2 u; omega
    · -- `m ∈ {7, 8, 9}`: `m = 7` and `m = 9` contradict parity or Cauchy–Schwarz;
      -- `m = 8` forces `d = (2, 2, 2, 2, 4, 4)` and `K_{2, 4}`.
      let s := d 0 + d 1 + d 2 + d 3
      have hs0 : 0 ≤ s := by linarith
      have hs8 : s ≤ 8 := by linarith
      have hcs4 : s ^ 2 ≤ 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) := by
        have hsq : 0 ≤ (4 * d 0 - s) ^ 2 + (4 * d 1 - s) ^ 2 +
            (4 * d 2 - s) ^ 2 + (4 * d 3 - s) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (sq_nonneg _)) (sq_nonneg _)
        have hid : (4 * d 0 - s) ^ 2 + (4 * d 1 - s) ^ 2 +
            (4 * d 2 - s) ^ 2 + (4 * d 3 - s) ^ 2 =
            16 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) - 4 * s ^ 2 := by
          have hs_eq : d 0 + d 1 + d 2 + d 3 = s := rfl
          linear_combination (-8 * s) * hs_eq
        linarith
      have hcs2 : (2 * m - s) ^ 2 ≤ 2 * (d 4 ^ 2 + d 5 ^ 2) := by
        have hsum45 : d 4 + d 5 = 2 * m - s := by linarith
        have hid : 2 * (d 4 ^ 2 + d 5 ^ 2) - (2 * m - s) ^ 2 = (d 4 - d 5) ^ 2 := by
          rw [← hsum45]; ring
        linarith [sq_nonneg (d 4 - d 5)]
      have hm789 : m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hm789 with hm7 | hm8_eq | hm9_eq
      · -- `m = 7`: `m * (m - 2) = 35` is odd, while `∑ dᵢ^2 ≡ ∑ dᵢ = 14 ≡ 0 (mod 2)`!
        exfalso
        rw [hm7] at hsum_d hsum_sq
        have hpar : ∀ x : ℤ, 2 ∣ x ^ 2 - x := fun x => by
          rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨2 * k ^ 2 - k, by ring⟩
          · exact ⟨2 * k ^ 2 + k, by ring⟩
        have hdiff : (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
            (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) =
            (d 0 ^ 2 - d 0) + (d 1 ^ 2 - d 1) + (d 2 ^ 2 - d 2) +
              (d 3 ^ 2 - d 3) + (d 4 ^ 2 - d 4) + (d 5 ^ 2 - d 5) := by ring
        have hdvd : 2 ∣ (35 : ℤ) - 14 := by
          have h35 : (35 : ℤ) - 14 =
              (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) -
                (d 0 + d 1 + d 2 + d 3 + d 4 + d 5) := by linarith
          rw [h35, hdiff]
          exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hpar _) (hpar _))
            (hpar _)) (hpar _)) (hpar _)) (hpar _)
        omega
      · -- `m = 8`: `(8 - s) * (40 - 3 * s) ≤ 0` forces `s = 8`, so `d = (2, 2, 2, 2, 4, 4)`.
        rw [hm8_eq] at hsum_d hsum_sq hcs2
        have hs_eq8 : s = 8 := by
          have hle0 : (8 - s) * (40 - 3 * s) ≤ 0 := by
            have h1 : 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) ≥ s ^ 2 := hcs4
            have h2 : 4 * (d 4 ^ 2 + d 5 ^ 2) ≥ 2 * (2 * 8 - s) ^ 2 := by linarith
            have h3 : 4 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) = 192 := by
              linarith
            have hid40 : s ^ 2 + 2 * (2 * 8 - s) ^ 2 - 192 = (8 - s) * (40 - 3 * s) := by ring
            linarith
          by_contra hne8
          have hpos : 0 < (8 - s) * (40 - 3 * s) := mul_pos (by omega) (by omega)
          omega
        have hd03 : d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 2 ∧ d 3 = 2 := by omega
        have hd45_eq : d 4 = 4 ∧ d 5 = 4 := by
          have hsum45 : d 4 + d 5 = 8 := by omega
          have hsq45 : d 4 ^ 2 + d 5 ^ 2 = 32 := by
            rw [hd03.1, hd03.2.1, hd03.2.2.1, hd03.2.2.2] at hsum_sq
            linarith
          have hsq0 : (d 4 - d 5) ^ 2 = 0 := by
            have hid : (d 4 - d 5) ^ 2 = 2 * (d 4 ^ 2 + d 5 ^ 2) - (d 4 + d 5) ^ 2 := by ring
            rw [hid, hsq45, hsum45]; norm_num
          have hdiff0 : d 4 - d 5 = 0 := sq_eq_zero_iff.mp hsq0
          omega
        let u := π6 4
        let v := π6 5
        have huv : u ≠ v := fun h => by have := π6.injective h; simp at this
        have hdu : G.degree u = 4 := Int.ofNat.inj (show (G.degree u : ℤ) = 4 from hd45_eq.1)
        have hdv : G.degree v = 4 := Int.ofNat.inj (show (G.degree v : ℤ) = 4 from hd45_eq.2)
        have hd_lt4 : ∀ i : Fin 6, i ≠ 4 → i ≠ 5 → d i = 2 := by
          intro i hi4 hi5
          fin_cases i
          · exact hd03.1
          · exact hd03.2.1
          · exact hd03.2.2.1
          · exact hd03.2.2.2
          · exact absurd rfl hi4
          · exact absurd rfl hi5
        have hdW : ∀ w : V, w ≠ u → w ≠ v → G.degree w = 2 := by
          intro w hwu hwv
          have hidx4 : π6.symm w ≠ 4 :=
            fun h => hwu (by rw [← π6.apply_symm_apply w]; exact congrArg π6 h)
          have hidx5 : π6.symm w ≠ 5 :=
            fun h => hwv (by rw [← π6.apply_symm_apply w]; exact congrArg π6 h)
          have hval : (G.degree (π6 (π6.symm w)) : ℤ) = 2 := hd_lt4 (π6.symm w) hidx4 hidx5
          have hnat : G.degree (π6 (π6.symm w)) = 2 := Int.ofNat.inj hval
          rwa [π6.apply_symm_apply] at hnat
        have hk24 := k24_of_degrees_222244 G hV hnoP6 huv hdu hdv hdW
        refine parityLabeling_of_subset G hV {u, v} fun x y hxy => ?_
        rw [Finset.card_pair huv, hk24 x y hxy]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, zero_add]
        by_cases hx : x ∈ ({u, v} : Finset V) <;>
          by_cases hy : y ∈ ({u, v} : Finset V) <;> simp [hx, hy]
      · -- `m = 9`: `s = 8` gives `∑ dᵢ^2 ≥ 66 > 63 = 9 * 7`, contradiction.
        exfalso
        rw [hm9_eq] at hsum_d hsum_sq hcs2
        have hs_eq8 : s = 8 := by linarith
        rw [hs_eq8] at hcs4 hcs2
        linarith

end Papers.arxiv_2606_22828
