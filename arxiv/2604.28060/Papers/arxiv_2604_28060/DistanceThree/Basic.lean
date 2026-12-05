module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle-Free Distance-Three Graphs: Basic Setup and Structural Bounds

Foundational structural lemmas for triangle-free distance-three graphs under standard Lean axioms:

- Shortest-path and non-adjacency helpers (`exists_path_of_edist_eq_three`,
  `edist_le_two_of_adj_adj`) for `G.distGraph 3`, plus exact edge counting for a
  bipartite-plus-three partition `univ = X ⊔ Y ⊔ {v₁, v₂, v₃}`.
- Maximum-degree lower bound `2 * Δ ≥ n - 3`, neighbor degree bounds on `N₃(v)`, and elimination
  of `d_{G₃}(u) = n - Δ - 2` via a five-bucket injection into non-edges across the bipartition.
- Triangle-free edge-counting inequalities (`claim_2_1_Y`, `claim_2_1_X`) with single-vertex degree
  deficit refinements and surplus bounds (`eq_X_1_large`, `eq_X_1_large_odd`).
- Matching-of-size-3 and `C₅`-blowup elimination for all `n ≥ 18`, forcing `|X₂| = |X₃| = 1` and
  `X₂ = X₃` whenever `X₃` is nonempty.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Distance-3 Graph Helpers and Partition Edge Counting -/

private theorem enat_eq_two_of_bounds {a : ℕ∞} (hle : a ≤ 2) (hge : (3 : ℕ∞) ≤ a + 1) : a = 2 := by
  cases a with
  | top => simp at hle
  | coe n => norm_cast at hle hge ⊢; omega

/-- A pair of vertices at extended distance `3` in `G` is joined by a shortest path of length `3`,
whose two internal vertices have exact distances `1` and `2` from the endpoints. -/
theorem exists_path_of_edist_eq_three {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.edist a b = 3) :
    ∃ x y, G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧
      G.edist a x = 1 ∧ G.edist a y = 2 ∧ G.edist x b = 2 ∧ G.edist y b = 1 := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (k := 3) h
  cases p with
  | nil => simp at hp
  | cons hax p1 => cases p1 with
    | nil => simp at hp
    | cons hxy p2 => cases p2 with
      | nil => simp at hp
      | cons hyb p3 => cases p3 with
        | nil =>
          rename_i x y
          have h1 : G.edist a x = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hax
          have h4 : G.edist y b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hyb
          have ht1 := SimpleGraph.edist_triangle (G := G) (u := a) (v := y) (w := b)
          have ht2 := SimpleGraph.edist_triangle (G := G) (u := a) (v := x) (w := b)
          exact ⟨x, y, hax, hxy, hyb, h1,
            enat_eq_two_of_bounds
              (by simpa using (SimpleGraph.Walk.cons hax (.cons hxy .nil)).edist_le)
              (by simpa [h, h4] using ht1),
            enat_eq_two_of_bounds
              (by simpa using (SimpleGraph.Walk.cons hxy (.cons hyb .nil)).edist_le)
              (by simpa [h, h1, add_comm] using ht2), h4⟩
        | cons _ _ => simp at hp

/-- Vertices at extended distance `2` are distinct. -/
theorem ne_of_edist_eq_two {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.edist a b = 2) :
    a ≠ b := fun heq ↦ by simp [heq] at h

/-- Vertices at extended distance `3` are distinct. -/
theorem ne_of_edist_eq_three {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.edist a b = 3) :
    a ≠ b := fun heq ↦ by simp [heq] at h

/-- Two vertices sharing a common neighbor in `G` have extended distance at most `2`. -/
theorem edist_le_two_of_adj_adj {V : Type*} {G : SimpleGraph V} {a x b : V}
    (hax : G.Adj a x) (hxb : G.Adj x b) : G.edist a b ≤ 2 := by
  simpa using (SimpleGraph.Walk.cons hax (.cons hxb .nil)).edist_le

/-- Vertices at extended distance at most `2` in `G` are not adjacent in `G.distGraph 3`. -/
theorem not_adj_distGraph_three_of_edist_le_two {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.edist a b ≤ 2) : ¬ (G.distGraph 3).Adj a b := by
  rw [SimpleGraph.distGraph_adj]; rintro ⟨_, h3⟩; rw [h3] at h; exact absurd h (by decide)

/-- Adjacent vertices in `G` are not adjacent in `G.distGraph 3`. -/
theorem not_adj_distGraph_three_of_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) : ¬ (G.distGraph 3).Adj a b :=
  not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr h]; decide)

/-- Vertices sharing a common neighbor in `G` are not adjacent in `G.distGraph 3`. -/
theorem not_adj_distGraph_three_of_common_adj {V : Type*} {G : SimpleGraph V} {a x b : V}
    (hax : G.Adj a x) (hxb : G.Adj x b) : ¬ (G.distGraph 3).Adj a b :=
  not_adj_distGraph_three_of_edist_le_two (edist_le_two_of_adj_adj hax hxb)

/-- In a triangle-free graph `H`, two neighbors of a common vertex are non-adjacent. -/
theorem not_adj_of_cliqueFree_three {V : Type*} {H : SimpleGraph V}
    (hcf : H.CliqueFree 3) {u x y : V} (hux : H.Adj u x) (huy : H.Adj u y) : ¬ H.Adj x y := by
  classical
  intro hxy
  refine hcf {u, x, y} ⟨fun a ha b hb hab ↦ ?_, ?_⟩
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact hux | exact huy | exact hxy |
        exact hux.symm | exact huy.symm | exact hxy.symm
  · rw [card_insert_of_notMem (by simp [hux.ne, huy.ne]), card_pair hxy.ne]

/-- In a triangle-free graph `H`, the neighborhood of any vertex is an independent set. -/
theorem neighborFinset_indep_of_cliqueFree_three {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hcf : H.CliqueFree 3) (v : V) :
    ∀ x ∈ H.neighborFinset v, ∀ y ∈ H.neighborFinset v, ¬ H.Adj x y := fun _ hx _ hy ↦
  not_adj_of_cliqueFree_three hcf ((H.mem_neighborFinset v _).mp hx)
    ((H.mem_neighborFinset v _).mp hy)

/-- In a triangle-free graph `H`, adjacent vertices have disjoint neighborhoods. -/
theorem disjoint_neighborFinset_of_cliqueFree_three {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hcf : H.CliqueFree 3) {v u : V} (hvu : H.Adj v u) :
    Disjoint (H.neighborFinset u) (H.neighborFinset v) :=
  Finset.disjoint_left.mpr fun _ hwu hwv ↦
    not_adj_of_cliqueFree_three hcf ((H.mem_neighborFinset v _).mp hwv) hvu
      ((H.mem_neighborFinset u _).mp hwu).symm

/-- The number of edges of `H` inside the triple `{v₁, v₂, v₃}`. -/
def remEdges {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (v₁ v₂ v₃ : V) : ℕ :=
  (if H.Adj v₁ v₂ then 1 else 0) + (if H.Adj v₁ v₃ then 1 else 0) +
    (if H.Adj v₂ v₃ then 1 else 0)

/-- Definitional expansion of `remEdges`. -/
theorem remEdges_def {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (v₁ v₂ v₃ : V) :
    remEdges H v₁ v₂ v₃ =
      (if H.Adj v₁ v₂ then 1 else 0) + (if H.Adj v₁ v₃ then 1 else 0) +
        (if H.Adj v₂ v₃ then 1 else 0) := rfl

/-- In a triangle-free graph `H`, at most `2` edges lie among three vertices. -/
theorem remEdges_le_two_of_cliqueFree_three {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcf : H.CliqueFree 3) (v₁ v₂ v₃ : V) : remEdges H v₁ v₂ v₃ ≤ 2 := by
  rw [remEdges_def]
  by_cases h12 : H.Adj v₁ v₂ <;> by_cases h13 : H.Adj v₁ v₃ <;> by_cases h23 : H.Adj v₂ v₃
  · exact absurd h23 (not_adj_of_cliqueFree_three hcf h12 h13)
  all_goals simp [h12, h13, h23]

section PartitionCounting
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private theorem sum_card_inter_comm (S T : Finset V) :
    ∑ a ∈ S, #(H.neighborFinset a ∩ T) = ∑ b ∈ T, #(H.neighborFinset b ∩ S) := by
  have hc : ∀ (B : Finset V) (a : V), #(H.neighborFinset a ∩ B) =
      ∑ b ∈ B, if H.Adj a b then 1 else 0 := fun B a ↦ by
    rw [← Finset.card_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
  simp_rw [hc T, hc S]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [H.adj_comm]

private theorem degree_eq_part3 {X Y W : Finset V}
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hcov : X ∪ Y ∪ W = Finset.univ) (u : V) :
    H.degree u =
      #(H.neighborFinset u ∩ X) + #(H.neighborFinset u ∩ Y) + #(H.neighborFinset u ∩ W) := by
  have h1 : #(H.neighborFinset u ∩ (X ∪ Y)) =
      #(H.neighborFinset u ∩ X) + #(H.neighborFinset u ∩ Y) := by
    rw [Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hXY.mono inter_subset_right inter_subset_right)]
  have h2 : #(H.neighborFinset u ∩ (X ∪ Y ∪ W)) =
      #(H.neighborFinset u ∩ (X ∪ Y)) + #(H.neighborFinset u ∩ W) := by
    rw [Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hXW, hYW⟩).mono
        inter_subset_right inter_subset_right)]
  rw [hcov, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree, h1] at h2; exact h2

private theorem sum_deg_indep {S T W : Finset V}
    (hST : Disjoint S T) (hSW : Disjoint S W) (hTW : Disjoint T W)
    (hcov : S ∪ T ∪ W = Finset.univ) (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ H.Adj a b) :
    ∑ a ∈ S, H.degree a =
      (∑ a ∈ S, #(H.neighborFinset a ∩ T)) + ∑ a ∈ S, #(H.neighborFinset a ∩ W) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [degree_eq_part3 H hST hSW hTW hcov a]
  have h0 : H.neighborFinset a ∩ S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    hSind a ha z (mem_inter.mp hz).2 ((H.mem_neighborFinset a z).mp (mem_inter.mp hz).1)
  simp [h0]

private theorem two_mul_edges_bipartite_plus {X Y W : Finset V}
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hcov : X ∪ Y ∪ W = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) :
    2 * #H.edgeFinset = 2 * (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) +
      2 * (∑ w ∈ W, #(H.neighborFinset w ∩ Y)) + 2 * (∑ w ∈ W, #(H.neighborFinset w ∩ X)) +
      ∑ w ∈ W, #(H.neighborFinset w ∩ W) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, ← hcov,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hXW, hYW⟩), Finset.sum_union hXY,
    sum_deg_indep H hXY hXW hYW hcov hXind,
    sum_deg_indep H hXY.symm hYW hXW (by rwa [Finset.union_comm Y X]) hYind]
  have hW : ∑ w ∈ W, H.degree w = (∑ w ∈ W, #(H.neighborFinset w ∩ X)) +
      (∑ w ∈ W, #(H.neighborFinset w ∩ Y)) + ∑ w ∈ W, #(H.neighborFinset w ∩ W) := by
    simp_rw [degree_eq_part3 H hXY hXW hYW hcov, Finset.sum_add_distrib]
  rw [hW, sum_card_inter_comm H X Y, sum_card_inter_comm H X W, sum_card_inter_comm H Y W]; omega

/-- Exact edge count of a graph `H` whose vertex set partitions into two independent sets `X`, `Y`
and three distinct vertices `v₁, v₂, v₃`. -/
theorem card_edgeFinset_bipartite_plus_three {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) :
    #H.edgeFinset = (∑ y ∈ Y, #(H.neighborFinset y ∩ X)) +
      #(H.neighborFinset v₁ ∩ Y) + #(H.neighborFinset v₂ ∩ Y) + #(H.neighborFinset v₃ ∩ Y) +
      #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) + #(H.neighborFinset v₃ ∩ X) +
      remEdges H v₁ v₂ v₃ := by
  have h2 := two_mul_edges_bipartite_plus H hXY hXV hYV hcov hXind hYind
  have hsum : ∀ f : V → ℕ, ∑ w ∈ ({v₁, v₂, v₃} : Finset V), f w = f v₁ + f v₂ + f v₃ := fun f ↦ by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
  have hW : ∑ w ∈ ({v₁, v₂, v₃} : Finset V), #(H.neighborFinset w ∩ {v₁, v₂, v₃}) =
      2 * remEdges H v₁ v₂ v₃ := by
    have hc : ∀ u : V, #(H.neighborFinset u ∩ {v₁, v₂, v₃}) = (if H.Adj u v₁ then 1 else 0) +
        (if H.Adj u v₂ then 1 else 0) + (if H.Adj u v₃ then 1 else 0) := fun u ↦ by
      have hs : H.neighborFinset u ∩ {v₁, v₂, v₃} = ({v₁, v₂, v₃} : Finset V).filter (H.Adj u) :=
        by ext z; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hs, Finset.card_filter, hsum]
    rw [hsum, hc, hc, hc, remEdges_def]
    simp only [SimpleGraph.irrefl, ↓reduceIte, H.adj_comm v₂ v₁, H.adj_comm v₃ v₁, H.adj_comm v₃ v₂]
    omega
  rw [hsum, hsum, hW] at h2; omega

/-- In a bipartite-plus-three partition `univ = X ⊔ Y ⊔ {v₁, v₂, v₃}` with independent sets `X`,
`Y`, `#H.edgeFinset` equals `∑ y ∈ Y, H.degree y` plus edges from `{v₁, v₂, v₃}` to `X` and
inside `{v₁, v₂, v₃}`. -/
theorem card_edgeFinset_eq_sum_degree_add {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) :
    #H.edgeFinset = (∑ y ∈ Y, H.degree y) +
      #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) + #(H.neighborFinset v₃ ∩ X) +
      remEdges H v₁ v₂ v₃ := by
  have hY := sum_deg_indep H hXY.symm hYV hXV (by rwa [Finset.union_comm Y X]) hYind
  rw [sum_card_inter_comm H Y {v₁, v₂, v₃}, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_pair h23] at hY
  rw [card_edgeFinset_bipartite_plus_three H h12 h13 h23 hXY hXV hYV hcov hXind hYind]; omega

end PartitionCounting

/-! ## Section 2: Maximum-Degree Lower Bound and Layer Structure -/

private theorem four_mul_mul_sub_le_sq (a b : ℕ) : 4 * (a * (b - a)) ≤ b ^ 2 := by
  by_cases h : a ≤ b
  · zify [h]; nlinarith [sq_nonneg ((b : ℤ) - 2 * a)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]; simp

private theorem shortest_path_disjoint_nbhds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u : V}
    (hvu : (G.distGraph 3).Adj v u) :
    ∃ w₁ w₂, G.Adj v w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ u ∧
      G.edist v w₁ = 1 ∧ G.edist v w₂ = 2 ∧ G.edist w₁ u = 2 ∧ G.edist w₂ u = 1 ∧ w₁ ≠ w₂ ∧
      Disjoint ((G.distGraph 3).neighborFinset u) {w₁, w₂} ∧
      Disjoint ((G.distGraph 3).neighborFinset v) {w₁, w₂} := by
  obtain ⟨w₁, w₂, h1, h2, h3, hvw1, hvw2, hw1u, hw2u⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hvu).2
  refine ⟨w₁, w₂, h1, h2, h3, hvw1, hvw2, hw1u, hw2u,
    fun h ↦ by rw [h, hvw2] at hvw1; exact absurd hvw1 (by decide), ?_, ?_⟩
  · refine Finset.disjoint_right.mpr fun w hw hmem ↦ ?_
    have hadj := ((G.distGraph 3).mem_neighborFinset u w).mp hmem
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hw1u]) hadj
    · exact not_adj_distGraph_three_of_edist_le_two
        (by rw [SimpleGraph.edist_comm, hw2u]; decide) hadj
  · refine Finset.disjoint_right.mpr fun w hw hmem ↦ ?_
    have hadj := ((G.distGraph 3).mem_neighborFinset v w).mp hmem
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact not_adj_distGraph_three_of_edist_le_two (by rw [hvw1]; decide) hadj
    · exact not_adj_distGraph_three_of_edist_le_two hvw2.le hadj

/-- Any graph on `n ≥ 5` vertices whose distance-3 graph has at least `⌊(n - 2)² / 4⌋ + 1` edges
contains a vertex of maximum degree `Δ` in `G.distGraph 3` satisfying `2 * Δ ≥ n - 3` and
`Δ ≥ 1`. -/
theorem exists_max_deg_distGraph_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 5 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset) :
    ∃ v : V, (∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v) ∧
      Fintype.card V - 3 ≤ 2 * (G.distGraph 3).degree v ∧ 1 ≤ (G.distGraph 3).degree v := by
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun w ↦ (G.distGraph 3).degree w)
    (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v :=
    fun w ↦ hv w (Finset.mem_univ w)
  have hsum : 2 * #(G.distGraph 3).edgeFinset ≤ Fintype.card V * (G.distGraph 3).degree v := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun w _ ↦ hmax w).trans (by simp)
  have hΔ : Fintype.card V - 3 ≤ 2 * (G.distGraph 3).degree v := by
    by_contra hlt
    have h4 : 4 * #(G.distGraph 3).edgeFinset ≤ Fintype.card V * (Fintype.card V - 4) := by
      have := Nat.mul_le_mul_left (Fintype.card V)
        (show 2 * (G.distGraph 3).degree v ≤ Fintype.card V - 4 by omega)
      linarith
    have hsq : Fintype.card V * (Fintype.card V - 4) < (Fintype.card V - 2) ^ 2 + 1 := by
      zify [show 4 ≤ Fintype.card V by omega, show 2 ≤ Fintype.card V by omega]; nlinarith
    omega
  exact ⟨v, hmax, hΔ, by omega⟩

/-- If `G.distGraph 3` is triangle-free, every neighbor `u` of `v` in `G.distGraph 3` has degree
at most `n - d_{G₃}(v) - 2`. -/
theorem deg_distGraph_three_le_sub_two_of_mem_N3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hcf : (G.distGraph 3).CliqueFree 3) {v u : V}
    (hu : u ∈ (G.distGraph 3).neighborFinset v) :
    (G.distGraph 3).degree u ≤ Fintype.card V - (G.distGraph 3).degree v - 2 := by
  let _ := Classical.decEq V
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp hu
  obtain ⟨w₁, w₂, _, _, _, _, _, _, _, hw12, hnu, hnv⟩ := shortest_path_disjoint_nbhds G hvu
  have hc : #(((G.distGraph 3).neighborFinset u) ∪ ((G.distGraph 3).neighborFinset v) ∪
      {w₁, w₂}) ≤ Fintype.card V := by simpa using Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hnu, hnv⟩),
    Finset.card_union_of_disjoint (disjoint_neighborFinset_of_cliqueFree_three hcf hvu),
    Finset.card_pair hw12, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- Under the extremal edge lower bound, some neighbor `u` of a maximum-degree vertex `v` in
`G.distGraph 3` has degree at least `n - Δ - 3`. -/
theorem exists_mem_N3_deg_ge_sub_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hn : 5 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    {v : V} (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v) :
    ∃ u ∈ (G.distGraph 3).neighborFinset v,
      Fintype.card V - (G.distGraph 3).degree v - 3 ≤ (G.distGraph 3).degree u := by
  let _ := Classical.decEq V
  have hΔpos : 1 ≤ (G.distGraph 3).degree v := by
    obtain ⟨v', _, _, h1⟩ := exists_max_deg_distGraph_three G hn he; exact h1.trans (hmax v')
  by_contra hall; push Not at hall
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
    0 < #((G.distGraph 3).neighborFinset v))
  have hΔle : (G.distGraph 3).degree v + 4 ≤ Fintype.card V := by have := hall u₀ hu₀; omega
  have hsum : 2 * #(G.distGraph 3).edgeFinset ≤
      2 * ((G.distGraph 3).degree v * (Fintype.card V - 2 - (G.distGraph 3).degree v)) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_sum_compl ((G.distGraph 3).neighborFinset v)]
    have h1 : ∑ u ∈ (G.distGraph 3).neighborFinset v, (G.distGraph 3).degree u ≤
        (G.distGraph 3).degree v * (Fintype.card V - (G.distGraph 3).degree v - 4) :=
      calc ∑ u ∈ (G.distGraph 3).neighborFinset v, (G.distGraph 3).degree u
          ≤ ∑ _ ∈ (G.distGraph 3).neighborFinset v,
              (Fintype.card V - (G.distGraph 3).degree v - 4) :=
            Finset.sum_le_sum fun u hu ↦ by have := hall u hu; omega
        _ = (G.distGraph 3).degree v * (Fintype.card V - (G.distGraph 3).degree v - 4) := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : ∑ w ∈ ((G.distGraph 3).neighborFinset v)ᶜ, (G.distGraph 3).degree w ≤
        (Fintype.card V - (G.distGraph 3).degree v) * (G.distGraph 3).degree v :=
      (Finset.sum_le_sum fun w _ ↦ hmax w).trans (by
        simp [Finset.card_compl, SimpleGraph.card_neighborFinset_eq_degree])
    set d := (G.distGraph 3).degree v; set m := Fintype.card V
    have hmul : d * (m - d - 4) + (m - d) * d = 2 * (d * (m - 2 - d)) := by
      have : m - d - 4 + (m - d) = 2 * (m - 2 - d) := by omega
      calc d * (m - d - 4) + (m - d) * d = d * ((m - d - 4) + (m - d)) := by ring
        _ = d * (2 * (m - 2 - d)) := by rw [this]
        _ = 2 * (d * (m - 2 - d)) := by ring
    omega
  have := four_mul_mul_sub_le_sq ((G.distGraph 3).degree v) (Fintype.card V - 2); omega

/-! ## Section 3: Ruling Out `d_{G₃}(u) = n - Δ - 2` and Canonical Partition -/

/-- No neighbor `u` of `v` in a triangle-free `G.distGraph 3` with at least `⌊(n - 2)² / 4⌋ + 1`
edges can have degree `n - d_{G₃}(v) - 2`; hence every `u ∈ N_{G₃}(v)` satisfies
`d_{G₃}(u) ≤ n - d_{G₃}(v) - 3`. -/
theorem deg_distGraph_three_le_sub_three_of_mem_N3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    {v u : V} (hu : u ∈ (G.distGraph 3).neighborFinset v) :
    (G.distGraph 3).degree u ≤ Fintype.card V - (G.distGraph 3).degree v - 3 := by
  let _ := Classical.decEq V
  have hle2 := deg_distGraph_three_le_sub_two_of_mem_N3 G hcf hu
  by_contra hgt
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp hu
  have hdu_pos : 1 ≤ (G.distGraph 3).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm⟩
  have hdu : (G.distGraph 3).degree u = Fintype.card V - (G.distGraph 3).degree v - 2 := by omega
  obtain ⟨w₁, w₂, _, hw1w2a, hw2ua, hvw1, hvw2, hw1u, hw2u, hw12, hAW, hBW⟩ :=
    shortest_path_disjoint_nbhds G hvu
  let A := (G.distGraph 3).neighborFinset u
  let B := (G.distGraph 3).neighborFinset v
  have hAB : Disjoint A B := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hcov : A ∪ B ∪ {w₁, w₂} = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAW, hBW⟩),
      Finset.card_union_of_disjoint hAB, Finset.card_pair hw12,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hmem_A : ∀ x : V, x ∉ B → x ≠ w₁ → x ≠ w₂ → x ∈ A := fun x hB h1 h2 ↦ by
    have hx : x ∈ A ∪ B ∪ {w₁, w₂} := hcov ▸ Finset.mem_univ x
    simp only [mem_union, mem_insert, mem_singleton] at hx; tauto
  have hmem_B : ∀ x : V, x ∉ A → x ≠ w₁ → x ≠ w₂ → x ∈ B := fun x hA h1 h2 ↦ by
    have hx : x ∈ A ∪ B ∪ {w₁, w₂} := hcov ▸ Finset.mem_univ x
    simp only [mem_union, mem_insert, mem_singleton] at hx; tauto
  have hN1_adj : ∀ x : V, G.edist v x = 1 → x ≠ w₁ → G.Adj w₁ x := fun x hx1 hxw1 ↦ by
    have hxA : x ∈ A := hmem_A x (fun h ↦ not_adj_distGraph_three_of_edist_le_two
      (by rw [hx1]; decide) (((G.distGraph 3).mem_neighborFinset v x).mp h))
      hxw1 (fun h ↦ by rw [h, hvw2] at hx1; exact absurd hx1 (by decide))
    obtain ⟨_, b, _, _, hbx, _, hub, _, hbx1⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset u x).mp hxA)).2
    have hbA : b ∉ A := fun h ↦ not_adj_distGraph_three_of_edist_le_two hub.le
      (((G.distGraph 3).mem_neighborFinset u b).mp h)
    have hbB : b ∉ B := fun h ↦ not_adj_distGraph_three_of_edist_le_two (by
      have ht := SimpleGraph.edist_triangle (G := G) (u := v) (v := x) (w := b)
      rw [hx1, SimpleGraph.edist_comm (u := x) (v := b), hbx1] at ht; exact ht.trans (by decide))
      (((G.distGraph 3).mem_neighborFinset v b).mp h)
    have hbw2 : b ≠ w₂ := fun h ↦ by
      rw [h, SimpleGraph.edist_comm, hw2u] at hub; exact absurd hub (by decide)
    have hbw1 : b = w₁ := by by_contra hne; exact hbA (hmem_A b hbB hne hbw2)
    exact hbw1 ▸ hbx
  have hN2_not_w1 : ∀ z : V, G.edist v z = 2 → ¬ (G.distGraph 3).Adj z w₁ := fun z hz2 ↦ by
    obtain ⟨_, _, ⟨x, hvx, hzx⟩⟩ := SimpleGraph.edist_eq_two_iff.mp hz2
    by_cases hxw1 : x = w₁
    · exact not_adj_distGraph_three_of_adj (hxw1 ▸ hzx)
    · exact not_adj_distGraph_three_of_common_adj hzx
        (hN1_adj x (SimpleGraph.edist_eq_one_iff_adj.mpr hvx) hxw1).symm
  have h2e := two_mul_edges_bipartite_plus (G.distGraph 3) hAB hAW hBW hcov
    (neighborFinset_indep_of_cliqueFree_three hcf u)
    (neighborFinset_indep_of_cliqueFree_three hcf v)
  have hww : ∑ w ∈ ({w₁, w₂} : Finset V), #((G.distGraph 3).neighborFinset w ∩ {w₁, w₂}) = 0 := by
    have h0 : ∀ a b : V, ¬ (G.distGraph 3).Adj a b →
        (G.distGraph 3).neighborFinset a ∩ {a, b} = ∅ := fun a b hab ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rcases mem_inter.mp hz with ⟨ha, hm⟩
        have ha' := ((G.distGraph 3).mem_neighborFinset a z).mp ha
        rcases mem_insert.mp hm with rfl | hm'
        · exact ha'.ne rfl
        · exact hab (mem_singleton.mp hm' ▸ ha')
    have hw12n : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2a
    rw [Finset.sum_pair hw12, h0 w₁ w₂ hw12n, Finset.pair_comm, h0 w₂ w₁ (fun h ↦ hw12n h.symm)]
    simp
  have hedge : #(G.distGraph 3).edgeFinset = (∑ b ∈ B, #((G.distGraph 3).neighborFinset b ∩ A)) +
      #((G.distGraph 3).neighborFinset w₁ ∩ B) + #((G.distGraph 3).neighborFinset w₂ ∩ B) +
      #((G.distGraph 3).neighborFinset w₁ ∩ A) + #((G.distGraph 3).neighborFinset w₂ ∩ A) := by
    rw [Finset.sum_pair hw12, Finset.sum_pair hw12, hww] at h2e; omega
  let nonEdges := (A ×ˢ B).filter fun p ↦ ¬ (G.distGraph 3).Adj p.1 p.2
  have hAB_split : (∑ b ∈ B, #((G.distGraph 3).neighborFinset b ∩ A)) + #nonEdges = #A * #B := by
    have h1 : ∑ b ∈ B, #((G.distGraph 3).neighborFinset b ∩ A) =
        #((A ×ˢ B).filter fun p ↦ (G.distGraph 3).Adj p.1 p.2) := by
      rw [← sum_card_inter_comm (G.distGraph 3) A B, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_product]
  -- Five disjoint buckets in `nonEdges` via `tag (a, b) = (min (edist v a) 4, edist a b)`.
  let tag : V × V → ℕ∞ × ℕ∞ := fun p ↦ (min (G.edist v p.1) 4, G.edist p.1 p.2)
  let S : ℕ∞ × ℕ∞ → Finset (V × V) := fun k ↦ nonEdges.filter fun p ↦ tag p = k
  have hS_sum :
      #(S (2, 2)) + #(S (4, 1)) + #(S (4, 2)) + #(S (2, 1)) + #(S (1, 2)) ≤ #nonEdges := by
    let ks : Finset (ℕ∞ × ℕ∞) := {(2, 2), (4, 1), (4, 2), (2, 1), (1, 2)}
    have hdisj : Set.PairwiseDisjoint ks S := fun _ _ _ _ hij ↦
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle : #(ks.biUnion S) ≤ #nonEdges := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun k _ ↦ Finset.filter_subset (fun p ↦ tag p = k) nonEdges)
    rw [Finset.card_biUnion hdisj, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
    omega
  have hmin4 : ∀ {d : ℕ∞}, 3 < d → min d 4 = 4 := fun {d} hd ↦ min_eq_right <| by
    cases d with
    | top => exact le_top
    | coe k => norm_cast at hd ⊢
  have hlayer : ∀ z ∈ A, G.edist v z ≠ 0 → G.edist v z ≠ 1 → G.edist v z = 2 ∨ 3 < G.edist v z :=
    fun z hzA h0 h1 ↦ by
      cases hed : G.edist v z with
      | top => right; decide
      | coe k =>
        have hk0 : k ≠ 0 := fun h ↦ h0 (by rw [hed, h]; rfl)
        have hk1 : k ≠ 1 := fun h ↦ h1 (by rw [hed, h]; rfl)
        have hk3 : k ≠ 3 := fun hk ↦ Finset.disjoint_left.mp hAB hzA <|
          ((G.distGraph 3).mem_neighborFinset v z).mpr <| SimpleGraph.distGraph_adj.mpr
            ⟨ne_of_edist_eq_three (by rw [hed, hk]; rfl), by rw [hed, hk]⟩
        by_cases hk2 : k = 2
        · left; exact_mod_cast hk2
        · right; exact_mod_cast show 3 < k by omega
  have hB2 : #((G.distGraph 3).neighborFinset w₁ ∩ A) ≤ #(S (4, 1)) := by
    refine (Finset.card_le_card (t := (S (4, 1)).image Prod.fst) ?_).trans Finset.card_image_le
    intro z hz; rcases mem_inter.mp hz with ⟨hw1z, hzA⟩
    have hw1z' := ((G.distGraph 3).mem_neighborFinset w₁ z).mp hw1z
    have hzgt : 3 < G.edist v z := (hlayer z hzA
      (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by
        rw [← SimpleGraph.edist_eq_zero_iff.mp h, SimpleGraph.edist_comm, hvw1]; decide) hw1z')
      (fun h ↦ not_adj_distGraph_three_of_adj (hN1_adj z h hw1z'.ne.symm) hw1z')).resolve_left
      (fun h2 ↦ hN2_not_w1 z h2 hw1z'.symm)
    obtain ⟨x, _, _, _, _, hzx, _, hxw1, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hw1z'.symm).2
    have hvx3 : G.edist v x = 3 := by
      have hle : G.edist v x ≤ 3 := by
        have ht := SimpleGraph.edist_triangle (G := G) (u := v) (v := w₁) (w := x)
        rw [hvw1, SimpleGraph.edist_comm (u := w₁) (v := x), hxw1] at ht; exact ht.trans (by decide)
      have hge : ¬ G.edist v x ≤ 2 := fun h2 ↦ by
        have ht := SimpleGraph.edist_triangle (G := G) (u := v) (v := x) (w := z)
        rw [SimpleGraph.edist_comm (u := x) (v := z), hzx] at ht
        have h3 : G.edist v x + 1 ≤ 3 := calc
          G.edist v x + 1 ≤ 2 + 1 := add_le_add h2 le_rfl
          _ = 3 := by decide
        exact absurd (lt_of_lt_of_le hzgt (ht.trans h3)) (lt_irrefl _)
      cases h' : G.edist v x with
      | top => simp [h'] at hle
      | coe k => rw [h'] at hle hge; norm_cast at hle hge ⊢; omega
    have hxB : x ∈ B := ((G.distGraph 3).mem_neighborFinset v x).mpr <|
      SimpleGraph.distGraph_adj.mpr ⟨ne_of_edist_eq_three hvx3, hvx3⟩
    exact Finset.mem_image.mpr ⟨(z, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hzA, hxB⟩, not_adj_distGraph_three_of_edist_le_two
        (by rw [hzx]; decide)⟩, Prod.ext (hmin4 hzgt) hzx⟩, rfl⟩
  have hB13 : #((G.distGraph 3).neighborFinset w₂ ∩ A) ≤ #(S (2, 2)) + #(S (4, 2)) := by
    have hsub : (G.distGraph 3).neighborFinset w₂ ∩ A ⊆
        (S (2, 2)).image Prod.fst ∪ (S (4, 2)).image Prod.fst := fun z hz ↦ by
      rcases mem_inter.mp hz with ⟨hw2z, hzA⟩
      have hw2z' := ((G.distGraph 3).mem_neighborFinset w₂ z).mp hw2z
      rcases hlayer z hzA
        (fun h ↦ not_adj_distGraph_three_of_edist_le_two
          (by rw [← SimpleGraph.edist_eq_zero_iff.mp h, SimpleGraph.edist_comm, hvw2]) hw2z')
        (fun h ↦ not_adj_distGraph_three_of_common_adj hw1w2a.symm
          (hN1_adj z h fun heq ↦ not_adj_distGraph_three_of_adj hw1w2a.symm (heq ▸ hw2z'))
          hw2z') with hz2 | hzgt
      · refine Finset.mem_union_left _ ?_
        obtain ⟨a, _, _, _, _, hua, _, haz, _⟩ := exists_path_of_edist_eq_three
          (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset u z).mp hzA)).2
        have haB : a ∈ B := hmem_B a
          (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by rw [hua]; decide)
            (((G.distGraph 3).mem_neighborFinset u a).mp h))
          (fun h ↦ by rw [h, SimpleGraph.edist_comm, hw1u] at hua; exact absurd hua (by decide))
          (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by rw [← h, haz]) hw2z')
        have hza : G.edist z a = 2 := by rw [SimpleGraph.edist_comm, haz]
        exact Finset.mem_image.mpr ⟨(z, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hzA, haB⟩, not_adj_distGraph_three_of_edist_le_two hza.le⟩,
          Prod.ext (by dsimp [tag]; rw [hz2]; decide) hza⟩, rfl⟩
      · refine Finset.mem_union_right _ ?_
        obtain ⟨_, y, _, _, hyw2, _, hzy, _, _⟩ :=
          exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hw2z'.symm).2
        have hyB : y ∈ B := hmem_B y
          (fun h ↦ not_adj_distGraph_three_of_common_adj hw2ua.symm hyw2.symm
            (((G.distGraph 3).mem_neighborFinset u y).mp h))
          (fun h ↦ by
            subst h
            have ht := SimpleGraph.edist_triangle (G := G) (u := v) (v := y) (w := z)
            rw [hvw1, SimpleGraph.edist_comm (u := y) (v := z), hzy] at ht
            exact absurd (lt_of_lt_of_le hzgt (ht.trans (by decide))) (lt_irrefl _)) hyw2.ne
        exact Finset.mem_image.mpr ⟨(z, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hzA, hyB⟩, not_adj_distGraph_three_of_edist_le_two hzy.le⟩,
          Prod.ext (hmin4 hzgt) hzy⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hB4 : #((G.distGraph 3).neighborFinset w₂ ∩ B) ≤ #(S (2, 1)) := by
    refine (Finset.card_le_card (t := (S (2, 1)).image Prod.snd) ?_).trans Finset.card_image_le
    intro u' hu'; rcases mem_inter.mp hu' with ⟨hw2u', hu'B⟩
    have hw2u'' := ((G.distGraph 3).mem_neighborFinset w₂ u').mp hw2u'
    obtain ⟨_, x₂, _, _, _, _, hvx2, _, hx2u'⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v u').mp hu'B)).2
    have hx2A : x₂ ∈ A := hmem_A x₂
      (fun h ↦ not_adj_distGraph_three_of_edist_le_two hvx2.le
        (((G.distGraph 3).mem_neighborFinset v x₂).mp h))
      (fun h ↦ by rw [h, hvw1] at hvx2; exact absurd hvx2 (by decide))
      (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by rw [← h, hx2u']; decide) hw2u'')
    exact Finset.mem_image.mpr ⟨(x₂, u'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx2A, hu'B⟩, not_adj_distGraph_three_of_edist_le_two
        (by rw [hx2u']; decide)⟩, Prod.ext (by dsimp [tag]; rw [hvx2]; decide) hx2u'⟩, rfl⟩
  have hB5 : #((G.distGraph 3).neighborFinset w₁ ∩ B) ≤ #(S (1, 2)) := by
    refine (Finset.card_le_card (t := (S (1, 2)).image Prod.snd) ?_).trans Finset.card_image_le
    intro u' hu'; rcases mem_inter.mp hu' with ⟨hw1u', hu'B⟩
    have hw1u'' := ((G.distGraph 3).mem_neighborFinset w₁ u').mp hw1u'
    obtain ⟨x₁, _, _, _, _, hvx1, _, hx1u', _⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v u').mp hu'B)).2
    have hx1A : x₁ ∈ A := hmem_A x₁
      (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by rw [hvx1]; decide)
        (((G.distGraph 3).mem_neighborFinset v x₁).mp h))
      (fun h ↦ not_adj_distGraph_three_of_edist_le_two (by rw [← h, hx1u']) hw1u'')
      (fun h ↦ by rw [h, hvw2] at hvx1; exact absurd hvx1 (by decide))
    exact Finset.mem_image.mpr ⟨(x₁, u'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx1A, hu'B⟩, not_adj_distGraph_three_of_edist_le_two hx1u'.le⟩,
      Prod.ext (by dsimp [tag]; rw [hvx1]; decide) hx1u'⟩, rfl⟩
  have hAcard : #A = Fintype.card V - 2 - (G.distGraph 3).degree v := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hBcard : #B = (G.distGraph 3).degree v :=
    SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v
  have hprod : #A * #B =
      (G.distGraph 3).degree v * (Fintype.card V - 2 - (G.distGraph 3).degree v) := by
    rw [hAcard, hBcard, mul_comm]
  have := four_mul_mul_sub_le_sq ((G.distGraph 3).degree v) (Fintype.card V - 2); omega

private theorem exists_perm_three_sorted {V : Type*} (f : V → ℕ) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (∀ x, x = v₁ ∨ x = v₂ ∨ x = v₃ ↔ x = a ∨ x = b ∨ x = c) ∧
      f v₂ ≤ f v₁ ∧ f v₃ ≤ f v₂ := by
  by_cases h1 : f b ≤ f a
  · by_cases h2 : f c ≤ f b
    · exact ⟨a, b, c, hab, hac, hbc, fun _ ↦ Iff.rfl, h1, h2⟩
    · by_cases h3 : f c ≤ f a
      · exact ⟨a, c, b, hac, hab, hbc.symm, fun _ ↦ by tauto, h3, by omega⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hab, fun _ ↦ by tauto, by omega, h1⟩
  · by_cases h2 : f c ≤ f a
    · exact ⟨b, a, c, hab.symm, hbc, hac, fun _ ↦ by tauto, by omega, h2⟩
    · by_cases h3 : f c ≤ f b
      · exact ⟨b, c, a, hbc, hab.symm, hac.symm, fun _ ↦ by tauto, h3, by omega⟩
      · exact ⟨c, b, a, hbc.symm, hac.symm, hab.symm, fun _ ↦ by tauto, by omega, by omega⟩

/-- Every graph on `n ≥ 5` vertices whose triangle-free distance-3 graph has at least
`⌊(n - 2)² / 4⌋ + 1` edges admits a partition `univ = X ⊔ Y ⊔ {v₁, v₂, v₃}` with
`Y = N_{G₃}(v)` (`v` of maximum degree `Δ`, `2 * Δ ≥ n - 3`), `X = N_{G₃}(u)` (`u ∈ Y`,
`#X = n - Δ - 3`, every `y ∈ Y` has degree `≤ n - Δ - 3`), and `#X₁ ≥ #X₂ ≥ #X₃`. -/
theorem exists_distThree_partition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] (hcf : (G.distGraph 3).CliqueFree 3)
    (hn : 5 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset) :
    ∃ v u v₁ v₂ v₃ : V,
      (∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v) ∧
      Fintype.card V - 3 ≤ 2 * (G.distGraph 3).degree v ∧
      u ∈ (G.distGraph 3).neighborFinset v ∧
      #((G.distGraph 3).neighborFinset u) = Fintype.card V - (G.distGraph 3).degree v - 3 ∧
      (∀ y ∈ (G.distGraph 3).neighborFinset v,
        (G.distGraph 3).degree y ≤ Fintype.card V - (G.distGraph 3).degree v - 3) ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v) ∧
      Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃} ∧
      Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃} ∧
      (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {v₁, v₂, v₃} = Finset.univ ∧
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
        #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) ∧
      #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) ≤
        #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) := by
  obtain ⟨v, hmax, hΔ, _⟩ := exists_max_deg_distGraph_three G hn he
  obtain ⟨u, huY, hge⟩ := exists_mem_N3_deg_ge_sub_three G hn he hmax
  have hYdeg : ∀ y ∈ (G.distGraph 3).neighborFinset v,
      (G.distGraph 3).degree y ≤ Fintype.card V - (G.distGraph 3).degree v - 3 :=
    fun _ hy ↦ deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXpos : 1 ≤ #((G.distGraph 3).neighborFinset u) :=
    Finset.card_pos.mpr ⟨v, ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm⟩
  have hXcard : #((G.distGraph 3).neighborFinset u) =
      Fintype.card V - (G.distGraph 3).degree v - 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact le_antisymm (hYdeg u huY) hge
  have hrem : #(Finset.univ \
      ((G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v)) = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_union_of_disjoint hXY, hXcard, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp hrem
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hperm, hord12, hord23⟩ := exists_perm_three_sorted
    (fun w ↦ #((G.distGraph 3).neighborFinset w ∩ (G.distGraph 3).neighborFinset u)) hab hac hbc
  have hset : ({v₁, v₂, v₃} : Finset V) =
      Finset.univ \ ((G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v) := by
    rw [habc]; ext x; simp [hperm x]
  refine ⟨v, u, v₁, v₂, v₃, hmax, hΔ, huY, hXcard, hYdeg, h12, h13, h23, hXY, ?_, ?_, ?_,
    hord12, hord23⟩
  · rw [hset, Finset.disjoint_left]; intro x hx; simp [hx]
  · rw [hset, Finset.disjoint_left]; intro x hx; simp [hx]
  · rw [hset, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-! ## Section 4: Neighborhood Masks, Exact Counts, Edge-Counting Bound, and Deficit Refinements -/

/-- Index three elements by `Fin 3`. -/
def tripleVert {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] theorem tripleVert_zero {α : Type*} (a b c : α) : tripleVert a b c 0 = a := rfl
@[simp] theorem tripleVert_one {α : Type*} (a b c : α) : tripleVert a b c 1 = b := rfl
@[simp] theorem tripleVert_two {α : Type*} (a b c : α) : tripleVert a b c 2 = c := rfl

/-- The index set in `Fin 3` of vertices among `v₁, v₂, v₃` adjacent to `w` in `H`. -/
def nbhdMask {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (v₁ v₂ v₃ w : V) :
    Finset (Fin 3) := Finset.univ.filter fun i ↦ H.Adj w (tripleVert v₁ v₂ v₃ i)

/-- Definitional expansion of `nbhdMask`. -/
theorem nbhdMask_def {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (v₁ v₂ v₃ w : V) :
    nbhdMask H v₁ v₂ v₃ w = Finset.univ.filter fun i ↦ H.Adj w (tripleVert v₁ v₂ v₃ i) := rfl

/-- Membership characterization of `nbhdMask`. -/
@[simp]
theorem mem_nbhdMask {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} {i : Fin 3} :
    i ∈ nbhdMask H v₁ v₂ v₃ w ↔ H.Adj w (tripleVert v₁ v₂ v₃ i) := by simp [nbhdMask]

/-- The number of vertices in `S` whose `H`-neighborhood among `{v₁, v₂, v₃}` has exact index
set `A ⊆ Fin 3`. -/
def countExact {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (v₁ v₂ v₃ : V) (A : Finset (Fin 3)) : ℕ :=
  #(S.filter fun w ↦ nbhdMask H v₁ v₂ v₃ w = A)

/-- Definitional expansion of `countExact`. -/
theorem countExact_def {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (v₁ v₂ v₃ : V) (A : Finset (Fin 3)) :
    countExact H S v₁ v₂ v₃ A = #(S.filter fun w ↦ nbhdMask H v₁ v₂ v₃ w = A) := rfl

/-- The per-vertex degree savings term for a vertex whose neighborhood mask in `{v₁, v₂, v₃}`
is `A`. -/
def claimBound {V : Type*} [DecidableEq V] (S₁ S₂ S₃ : Finset V) (A : Finset (Fin 3)) : ℤ :=
  min (-((#(A.biUnion fun i ↦ tripleVert S₁ S₂ S₃ i) : ℤ)) + (#A : ℤ)) 0

/-- Definitional expansion of `claimBound`. -/
theorem claimBound_def {V : Type*} [DecidableEq V] (S₁ S₂ S₃ : Finset V) (A : Finset (Fin 3)) :
    claimBound S₁ S₂ S₃ A =
      min (-((#(A.biUnion fun i ↦ tripleVert S₁ S₂ S₃ i) : ℤ)) + (#A : ℤ)) 0 := rfl

/-- Every `claimBound` term is nonpositive. -/
theorem claimBound_nonpos {V : Type*} [DecidableEq V] (S₁ S₂ S₃ : Finset V) (A : Finset (Fin 3)) :
    claimBound S₁ S₂ S₃ A ≤ 0 := min_le_right _ _

/-- The `claimBound` for the empty mask is zero. -/
@[simp]
theorem claimBound_empty {V : Type*} [DecidableEq V] (S₁ S₂ S₃ : Finset V) :
    claimBound S₁ S₂ S₃ ∅ = 0 := by simp [claimBound]

section Claim21
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {X Y : Finset V} {v₁ v₂ v₃ : V}

private theorem degree_le_add_claimBound (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) {y : V} (hy : y ∈ Y) :
    (H.degree y : ℤ) ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y) := by
  rw [claimBound_def, add_min, add_zero]
  refine le_min ?_ (by exact_mod_cast hYdeg y hy)
  have hmask : #(nbhdMask H v₁ v₂ v₃ y) = #(H.neighborFinset y ∩ {v₁, v₂, v₃}) := by
    have hinj : Function.Injective (tripleVert v₁ v₂ v₃) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [← Finset.card_image_of_injective _ hinj]; congr 1; ext z
    simp only [Finset.mem_image, mem_nbhdMask, mem_inter, SimpleGraph.mem_neighborFinset,
      mem_insert, mem_singleton]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ⟨heq ▸ hi, by fin_cases i <;> simp [← heq]⟩, ?_⟩
    rintro ⟨hadj, rfl | rfl | rfl⟩
    · exact ⟨0, hadj, rfl⟩
    · exact ⟨1, hadj, rfl⟩
    · exact ⟨2, hadj, rfl⟩
  have hdeg : H.degree y = #(H.neighborFinset y ∩ X) + #(nbhdMask H v₁ v₂ v₃ y) := by
    rw [degree_eq_part3 H hXY hXV hYV hcov y, hmask]
    have h0 : H.neighborFinset y ∩ Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      hYind y hy z (mem_inter.mp hz).2 ((H.mem_neighborFinset y z).mp (mem_inter.mp hz).1)
    simp [h0]
  have hdisj : Disjoint (H.neighborFinset y ∩ X) ((nbhdMask H v₁ v₂ v₃ y).biUnion fun i ↦
      tripleVert (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) i) :=
    Finset.disjoint_left.mpr fun x hx hbu ↦ by
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hbu
      have hix : H.Adj (tripleVert v₁ v₂ v₃ i) x := by
        fin_cases i <;> exact (H.mem_neighborFinset _ _).mp (mem_inter.mp hxi).1
      exact not_adj_of_cliqueFree_three hcf (mem_nbhdMask.mp hiA)
        ((H.mem_neighborFinset y x).mp (mem_inter.mp hx).1) hix
  have hsub : (H.neighborFinset y ∩ X) ∪ ((nbhdMask H v₁ v₂ v₃ y).biUnion fun i ↦
      tripleVert (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) i) ⊆ X :=
    Finset.union_subset inter_subset_right
      (Finset.biUnion_subset.mpr fun i _ ↦ by fin_cases i <;> exact inter_subset_right)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard; omega

private theorem claim_2_1_raw (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) (defic : V → ℤ)
    (hdef : ∀ y ∈ Y, (H.degree y : ℤ) + defic y ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y)) :
    (#H.edgeFinset : ℤ) + ∑ y ∈ Y, defic y ≤
      (∑ y ∈ Y, claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y)) +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have hez : (#H.edgeFinset : ℤ) = (∑ y ∈ Y, (H.degree y : ℤ)) +
      (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
    exact_mod_cast card_edgeFinset_eq_sum_degree_add H h12 h13 h23 hXY hXV hYV hcov hXind hYind
  have hsum := Finset.sum_le_sum hdef
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

omit [Fintype V] in
private theorem sum_claimBound_expanded (S : Finset V) (v₁ v₂ v₃ : V) (S₁ S₂ S₃ : Finset V) :
    ∑ w ∈ S, claimBound S₁ S₂ S₃ (nbhdMask H v₁ v₂ v₃ w) =
      (countExact H S v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#(S₁ ∪ S₂ ∪ S₃) : ℤ)) + 3) 0 +
      (countExact H S v₁ v₂ v₃ {0, 1} : ℤ) * min (-((#(S₁ ∪ S₂) : ℤ)) + 2) 0 +
      (countExact H S v₁ v₂ v₃ {0, 2} : ℤ) * min (-((#(S₁ ∪ S₃) : ℤ)) + 2) 0 +
      (countExact H S v₁ v₂ v₃ {1, 2} : ℤ) * min (-((#(S₂ ∪ S₃) : ℤ)) + 2) 0 +
      (countExact H S v₁ v₂ v₃ {0} : ℤ) * min (-((#S₁ : ℤ)) + 1) 0 +
      (countExact H S v₁ v₂ v₃ {1} : ℤ) * min (-((#S₂ : ℤ)) + 1) 0 +
      (countExact H S v₁ v₂ v₃ {2} : ℤ) * min (-((#S₃ : ℤ)) + 1) 0 := by
  have hfib : ∑ w ∈ S, claimBound S₁ S₂ S₃ (nbhdMask H v₁ v₂ v₃ w) =
      ∑ A : Finset (Fin 3), (countExact H S v₁ v₂ v₃ A : ℤ) * claimBound S₁ S₂ S₃ A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := nbhdMask H v₁ v₂ v₃)
      (t := (Finset.univ : Finset (Finset (Fin 3)))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]),
      Finset.sum_const, nsmul_eq_mul, countExact_def]
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}, {2}} := by decide
  rw [hfib, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    claimBound_empty, mul_zero, zero_add]
  have h012 : ({0, 1, 2} : Finset (Fin 3)).biUnion (tripleVert S₁ S₂ S₃) = S₁ ∪ S₂ ∪ S₃ := by
    ext z; simp
  have h01 : ({0, 1} : Finset (Fin 3)).biUnion (tripleVert S₁ S₂ S₃) = S₁ ∪ S₂ := by ext z; simp
  have h02 : ({0, 2} : Finset (Fin 3)).biUnion (tripleVert S₁ S₂ S₃) = S₁ ∪ S₃ := by ext z; simp
  have h12 : ({1, 2} : Finset (Fin 3)).biUnion (tripleVert S₁ S₂ S₃) = S₂ ∪ S₃ := by ext z; simp
  simp only [claimBound_def, h012, h01, h02, h12, Finset.singleton_biUnion, tripleVert_zero,
    tripleVert_one, tripleVert_two]
  rw [show #({0, 1, 2} : Finset (Fin 3)) = 3 by decide,
    show #({0, 1} : Finset (Fin 3)) = 2 by decide, show #({0, 2} : Finset (Fin 3)) = 2 by decide,
    show #({1, 2} : Finset (Fin 3)) = 2 by decide, card_singleton, card_singleton, card_singleton]
  simp only [Nat.cast_ofNat, Nat.cast_one]; ring

/-- Edge-counting upper bound on `Y` with a single-vertex degree deficit `d` at `y₀ ∈ Y` relative
to its `claimBound` upper bound. -/
theorem claim_2_1_Y_with_deficit (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) {y₀ : V} (hy₀ : y₀ ∈ Y) (d : ℕ)
    (hdef : (H.degree y₀ : ℤ) + d ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y₀)) :
    (#H.edgeFinset : ℤ) + d ≤
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ X) ∪
        (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ X) : ℤ)) + 1) 0 +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have hraw := claim_2_1_raw H h12 h13 h23 hXY hXV hYV hcov hXind hYind
    (fun y ↦ if y = y₀ then (d : ℤ) else 0) (fun y hy ↦ by
      split_ifs with heq
      · exact heq ▸ hdef
      · rw [add_zero]
        exact degree_le_add_claimBound H hcf h12 h13 h23 hXY hXV hYV hcov hYind hYdeg hy)
  rw [Finset.sum_ite_eq' Y y₀, ite_eq_left_iff.mpr (fun h ↦ absurd hy₀ h),
    sum_claimBound_expanded] at hraw; exact hraw

/-- First inequality of the triangle-free edge-counting bound, summing over `Y`. -/
theorem claim_2_1_Y (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) :
    (#H.edgeFinset : ℤ) ≤
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ X) ∪
        (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ X) : ℤ)) + 1) 0 +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have hraw := claim_2_1_raw H h12 h13 h23 hXY hXV hYV hcov hXind hYind (fun _ ↦ 0) (fun y hy ↦ by
    rw [add_zero]
    exact degree_le_add_claimBound H hcf h12 h13 h23 hXY hXV hYV hcov hYind hYdeg hy)
  rw [Finset.sum_const_zero, add_zero, sum_claimBound_expanded] at hraw; exact hraw

/-- Edge-counting upper bound on `X` with a single-vertex degree deficit `d` at `x₀ ∈ X` relative
to its `claimBound` upper bound. -/
theorem claim_2_1_X_with_deficit (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) {x₀ : V} (hx₀ : x₀ ∈ X) (d : ℕ)
    (hdef : (H.degree x₀ : ℤ) + d ≤ (#Y : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x₀)) :
    (#H.edgeFinset : ℤ) + d ≤
      (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ Y) ∪
        (H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 3) 0 +
      (countExact H X v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₂ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ Y) : ℤ)) + 1) 0 +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ Y) : ℤ) + (#(H.neighborFinset v₂ ∩ Y) : ℤ) +
      (#(H.neighborFinset v₃ ∩ Y) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have := claim_2_1_Y_with_deficit H hcf h12 h13 h23 hXY.symm hYV hXV
    (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg hx₀ d hdef
  linarith

/-- Second inequality of the triangle-free edge-counting bound, summing over `X`. -/
theorem claim_2_1_X (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) :
    (#H.edgeFinset : ℤ) ≤
      (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ Y) ∪
        (H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 3) 0 +
      (countExact H X v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₂ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ Y) : ℤ)) + 1) 0 +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ Y) : ℤ) + (#(H.neighborFinset v₂ ∩ Y) : ℤ) +
      (#(H.neighborFinset v₃ ∩ Y) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have := claim_2_1_Y H hcf h12 h13 h23 hXY.symm hYV hXV
    (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg
  linarith

/-- Dropping the nonpositive savings terms yields `#H.edgeFinset ≤ #Y * #X + #X₁ + #X₂ + #X₃ + ℓ`.
-/
theorem card_edgeFinset_le_mul_add_X_add_remEdges (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂) (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) +
      #(H.neighborFinset v₃ ∩ X) + remEdges H v₁ v₂ v₃ := by
  rw [card_edgeFinset_eq_sum_degree_add H h12 h13 h23 hXY hXV hYV hcov hXind hYind]
  have : ∑ y ∈ Y, H.degree y ≤ #Y * #X :=
    (Finset.sum_le_sum fun y hy ↦ hYdeg y hy).trans (by simp)
  omega

end Claim21

/-- Arithmetic surplus lower bound when `2 * Δ ≥ n - 2`. -/
theorem surplus_ge_half_succ {n Δ : ℕ} (hn : 4 ≤ n) (hΔ : n - 2 ≤ 2 * Δ) :
    Δ * (n - Δ - 3) + (n + 1) / 2 ≤ (n - 2) ^ 2 / 4 + 1 := by
  by_cases hle : Δ + 3 ≤ n
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k - 2) ^ 2 / 4 = (k - 1) ^ 2 := by
        have : (2 * k - 2) ^ 2 = 4 * (k - 1) ^ 2 := by
          zify [show 2 ≤ 2 * k by omega, show 1 ≤ k by omega]; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [h1, show (2 * k + 1) / 2 = k by omega]
      zify [show 1 ≤ k by omega, show Δ ≤ 2 * k by omega, show 3 ≤ 2 * k - Δ by omega]
      nlinarith [show (k : ℤ) - 1 ≤ Δ by omega]
    · have h1 : (2 * k + 1 - 2) ^ 2 / 4 = k * (k - 1) := by
        have : (2 * k + 1 - 2) ^ 2 = 4 * (k * (k - 1)) + 1 := by
          zify [show 2 ≤ 2 * k + 1 by omega, show 1 ≤ k by omega]; ring
        rw [this]; omega
      rw [h1, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      zify [show 1 ≤ k by omega, show Δ ≤ 2 * k + 1 by omega, show 3 ≤ 2 * k + 1 - Δ by omega]
      nlinarith [show (k : ℤ) ≤ Δ by omega]
  · rw [show n - Δ - 3 = 0 by omega, mul_zero, zero_add]
    by_cases hn6 : 6 ≤ n
    · have : 2 * (n + 1) ≤ (n - 2) ^ 2 + 4 := by
        zify [show 2 ≤ n by omega]; nlinarith [show (6 : ℤ) ≤ n by omega]
      omega
    · have : n = 4 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> decide

/-- Arithmetic surplus lower bound when `2 * Δ = n - 3` (forcing `n` odd). -/
theorem surplus_ge_half_pred {n Δ : ℕ} (hn : 3 ≤ n) (hΔ : 2 * Δ = n - 3) :
    Δ * (n - Δ - 3) + (n - 1) / 2 ≤ (n - 2) ^ 2 / 4 + 1 := by
  have hn_eq : n = 2 * Δ + 3 := by omega
  subst hn_eq
  have h1 : (2 * Δ + 3 - 2) ^ 2 / 4 = Δ * Δ + Δ := by
    have : (2 * Δ + 3 - 2) ^ 2 = 4 * (Δ * Δ + Δ) + 1 := by
      rw [show 2 * Δ + 3 - 2 = 2 * Δ + 1 by omega]; ring
    rw [this]; omega
  rw [h1, show (2 * Δ + 3 - 1) / 2 = Δ + 1 by omega, show 2 * Δ + 3 - Δ - 3 = Δ by omega]; omega

/-- For all `n ≥ 18` and `2 * Δ ≥ n - 3`, the edge surplus over `Δ * (n - Δ - 3)` is at least `9`.
-/
theorem surplus_ge_nine {n Δ : ℕ} (hn : 18 ≤ n) (hΔ : n - 3 ≤ 2 * Δ) :
    Δ * (n - Δ - 3) + 9 ≤ (n - 2) ^ 2 / 4 + 1 := by
  by_cases h2 : n - 2 ≤ 2 * Δ
  · exact (Nat.add_le_add_left (by omega : 9 ≤ (n + 1) / 2) _).trans
      (surplus_ge_half_succ (by omega) h2)
  · exact (Nat.add_le_add_left (by omega : 9 ≤ (n - 1) / 2) _).trans
      (surplus_ge_half_pred (by omega) (by omega))

private theorem card_partition_three {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V}
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ) : #X + #Y + 3 = Fintype.card V := by
  have hc := congrArg Finset.card hcov
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
    Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23, Finset.card_univ] at hc
  omega

/-- Lower bound `|X₁| + |X₂| + |X₃| + ℓ ≥ ⌊(n + 1) / 2⌋` when `2 * Δ ≥ n - 2`. -/
theorem eq_X_1_large {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hn : 4 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset) (hΔ : Fintype.card V - 2 ≤ 2 * #Y) :
    (Fintype.card V + 1) / 2 ≤ #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) +
      #(H.neighborFinset v₃ ∩ X) + remEdges H v₁ v₂ v₃ := by
  have hpart := card_partition_three h12 h13 h23 hXY hXV hYV hcov
  have hsurp := surplus_ge_half_succ hn hΔ
  rw [show Fintype.card V - #Y - 3 = #X by omega] at hsurp
  have := card_edgeFinset_le_mul_add_X_add_remEdges H h12 h13 h23 hXY hXV hYV hcov
    hXind hYind hYdeg; omega

/-- Lower bound `|X₁| + |X₂| + |X₃| + ℓ ≥ (n - 1) / 2` when `2 * Δ = n - 3`. -/
theorem eq_X_1_large_odd {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hn : 3 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset) (hΔ : 2 * #Y = Fintype.card V - 3) :
    (Fintype.card V - 1) / 2 ≤ #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) +
      #(H.neighborFinset v₃ ∩ X) + remEdges H v₁ v₂ v₃ := by
  have hpart := card_partition_three h12 h13 h23 hXY hXV hYV hcov
  have hsurp := surplus_ge_half_pred hn hΔ
  rw [show Fintype.card V - #Y - 3 = #X by omega] at hsurp
  have := card_edgeFinset_le_mul_add_X_add_remEdges H h12 h13 h23 hXY hXV hYV hcov
    hXind hYind hYdeg; omega

/-! ## Section 5: Matching-of-Size-3 and `C₅`-Blowup Elimination -/

section MatchingElim
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {X Y : Finset V} {v₁ v₂ v₃ : V}

private theorem keep_count123 (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (defic : V → ℤ) (hdef : ∀ y ∈ Y, (H.degree y : ℤ) + defic y ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y)) :
    (#H.edgeFinset : ℤ) + ∑ y ∈ Y, defic y ≤
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ X) ∪
        (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3) 0 +
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have hraw := claim_2_1_raw H h12 h13 h23 hXY hXV hYV hcov hXind hYind defic hdef
  have hsub := Finset.sum_le_sum_of_subset_of_nonpos
    (Finset.filter_subset (fun y ↦ nbhdMask H v₁ v₂ v₃ y = {0, 1, 2}) Y)
    (fun y _ _ ↦ claimBound_nonpos (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
      (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y))
  have hfilt : ∑ y ∈ Y.filter (fun y ↦ nbhdMask H v₁ v₂ v₃ y = {0, 1, 2}),
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y) =
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ X) ∪
        (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3) 0 := by
    rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
      Finset.sum_const, nsmul_eq_mul, countExact_def, claimBound_def]
    have h012 : ({0, 1, 2} : Finset (Fin 3)).biUnion (tripleVert (H.neighborFinset v₁ ∩ X)
        (H.neighborFinset v₂ ∩ X) (H.neighborFinset v₃ ∩ X)) =
        (H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X) := by
      ext z; simp
    rw [h012]; rfl
  linarith

private theorem matching_forces_c5 (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hsurp9 : (#Y : ℤ) * (#X : ℤ) + 9 ≤ (#H.edgeFinset : ℤ))
    {a₁ a₂ a₃ : V} (ha₁ : a₁ ∈ H.neighborFinset v₁ ∩ X) (ha₂ : a₂ ∈ H.neighborFinset v₂ ∩ X)
    (ha₃ : a₃ ∈ H.neighborFinset v₃ ∩ X) (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) :
    remEdges H v₁ v₂ v₃ = 0 ∧ 3 ≤ countExact H X v₁ v₂ v₃ {0, 1, 2} ∧
      3 ≤ countExact H Y v₁ v₂ v₃ {0, 1, 2} ∧ 3 ≤ #(H.neighborFinset v₁ ∩ Y) ∧
      H.neighborFinset v₁ ∩ Y = H.neighborFinset v₂ ∩ Y ∧
      H.neighborFinset v₂ ∩ Y = H.neighborFinset v₃ ∩ Y := by
  have hcov' : Y ∪ X ∪ {v₁, v₂, v₃} = Finset.univ := by rw [Finset.union_comm Y X]; exact hcov
  have hdegB : ∀ x ∈ X, (H.degree x : ℤ) + 0 ≤ (#Y : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x) := fun x hx ↦ by
    rw [add_zero]
    exact degree_le_add_claimBound H hcf h12 h13 h23 hXY.symm hYV hXV hcov' hXind hXdeg hx
  have hrawX := claim_2_1_raw H h12 h13 h23 hXY.symm hYV hXV hcov' hYind hXind (fun _ ↦ 0) hdegB
  rw [Finset.sum_const_zero, add_zero] at hrawX
  have hsub3 : ({a₁, a₂, a₃} : Finset V) ⊆ X := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_inter.mp ha₁).2
    · exact (mem_inter.mp ha₂).2
    · exact (mem_inter.mp ha₃).2
  have hsum3 : ∑ x ∈ X, claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
      (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x) ≤
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y) (H.neighborFinset v₃ ∩ Y)
        (nbhdMask H v₁ v₂ v₃ a₁) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y) (H.neighborFinset v₃ ∩ Y)
        (nbhdMask H v₁ v₂ v₃ a₂) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y) (H.neighborFinset v₃ ∩ Y)
        (nbhdMask H v₁ v₂ v₃ a₃) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonpos hsub3
      (fun x _ _ ↦ claimBound_nonpos (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x))
    rw [Finset.sum_insert (by simp [ha12, ha13]), Finset.sum_pair ha23] at hle; linarith
  have hcb_le : ∀ (a : V) (i : Fin 3), i ∈ nbhdMask H v₁ v₂ v₃ a →
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y) (H.neighborFinset v₃ ∩ Y)
        (nbhdMask H v₁ v₂ v₃ a) ≤
        -((#(tripleVert (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
          (H.neighborFinset v₃ ∩ Y) i) : ℤ)) + (#(nbhdMask H v₁ v₂ v₃ a) : ℤ) := fun a i hi ↦ by
    have hc : #(tripleVert (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) i) ≤ #((nbhdMask H v₁ v₂ v₃ a).biUnion fun j ↦
          tripleVert (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
            (H.neighborFinset v₃ ∩ Y) j) :=
      Finset.card_le_card fun z hz ↦ Finset.mem_biUnion.mpr ⟨i, hi, hz⟩
    exact (min_le_left _ _).trans (by omega)
  have hA1 := hcb_le a₁ 0
    (mem_nbhdMask.mpr ((H.mem_neighborFinset v₁ a₁).mp (mem_inter.mp ha₁).1).symm)
  have hA2 := hcb_le a₂ 1
    (mem_nbhdMask.mpr ((H.mem_neighborFinset v₂ a₂).mp (mem_inter.mp ha₂).1).symm)
  have hA3 := hcb_le a₃ 2
    (mem_nbhdMask.mpr ((H.mem_neighborFinset v₃ a₃).mp (mem_inter.mp ha₃).1).symm)
  simp only [tripleVert_zero, tripleVert_one, tripleVert_two] at hA1 hA2 hA3
  have hmc : (#X : ℤ) * (#Y : ℤ) = (#Y : ℤ) * (#X : ℤ) := mul_comm _ _
  have h9le : (9 : ℤ) ≤ #(nbhdMask H v₁ v₂ v₃ a₁) + #(nbhdMask H v₁ v₂ v₃ a₂) +
      #(nbhdMask H v₁ v₂ v₃ a₃) + remEdges H v₁ v₂ v₃ := by linarith
  have hell2 := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hell0 : remEdges H v₁ v₂ v₃ = 0 := by
    by_contra hne0
    have hp : ∃ i j : Fin 3, i ≠ j ∧ H.Adj (tripleVert v₁ v₂ v₃ i) (tripleVert v₁ v₂ v₃ j) := by
      rw [remEdges_def] at hne0
      by_cases e12 : H.Adj v₁ v₂
      · exact ⟨0, 1, by decide, e12⟩
      · by_cases e13 : H.Adj v₁ v₃
        · exact ⟨0, 2, by decide, e13⟩
        · by_cases e23 : H.Adj v₂ v₃
          · exact ⟨1, 2, by decide, e23⟩
          · simp [e12, e13, e23] at hne0
    obtain ⟨i, j, _, hadj⟩ := hp
    have hle2 : ∀ a : V, #(nbhdMask H v₁ v₂ v₃ a) ≤ 2 := fun a ↦ by
      have hlt : #(nbhdMask H v₁ v₂ v₃ a) < #(Finset.univ : Finset (Fin 3)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
          not_adj_of_cliqueFree_three hcf
            (mem_nbhdMask.mp (by rw [heq]; exact Finset.mem_univ i))
            (mem_nbhdMask.mp (by rw [heq]; exact Finset.mem_univ j)) hadj⟩)
      simp at hlt; omega
    have := hle2 a₁; have := hle2 a₂; have := hle2 a₃; omega
  have hx123 : 3 ≤ countExact H X v₁ v₂ v₃ {0, 1, 2} := by
    have hle3 : ∀ a : V, #(nbhdMask H v₁ v₂ v₃ a) ≤ 3 :=
      fun a ↦ (Finset.card_le_univ _).trans (by simp)
    have hc := Finset.card_le_card (s := ({a₁, a₂, a₃} : Finset V))
      (t := X.filter (fun w ↦ nbhdMask H v₁ v₂ v₃ w = {0, 1, 2})) fun a ha ↦
        Finset.mem_filter.mpr ⟨hsub3 ha, by
          have hc3 : #(nbhdMask H v₁ v₂ v₃ a) = 3 := by
            have := hle3 a₁; have := hle3 a₂; have := hle3 a₃
            simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> omega
          rw [Finset.eq_univ_of_card (nbhdMask H v₁ v₂ v₃ a) (by simpa using hc3)]; decide⟩
    rw [Finset.card_insert_of_notMem (by simp [ha12, ha13]), Finset.card_pair ha23] at hc; exact hc
  have h123X := keep_count123 H h12 h13 h23 hXY.symm hYV hXV hcov' hYind hXind (fun _ ↦ 0) hdegB
  rw [Finset.sum_const_zero, add_zero, hell0, hmc] at h123X
  set U := (H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)
  have hY1_le : #(H.neighborFinset v₁ ∩ Y) ≤ #U :=
    Finset.card_le_card (subset_union_left.trans subset_union_left)
  have hY2_le : #(H.neighborFinset v₂ ∩ Y) ≤ #U :=
    Finset.card_le_card (subset_union_right.trans subset_union_left)
  have hY3_le : #(H.neighborFinset v₃ ∩ Y) ≤ #U := Finset.card_le_card subset_union_right
  have hU_ge3 : 3 ≤ #U := by
    by_contra hlt
    have : (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#U : ℤ)) + 3) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_right _ _)
    omega
  rw [min_eq_left (by omega : -((#U : ℤ)) + 3 ≤ 0)] at h123X
  have hmul : (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * (-((#U : ℤ)) + 3) ≤ 3 * (-((#U : ℤ)) + 3) :=
    mul_le_mul_of_nonpos_right (by exact_mod_cast hx123) (by omega)
  have hY1_eq : H.neighborFinset v₁ ∩ Y = U :=
    Finset.eq_of_subset_of_card_le (subset_union_left.trans subset_union_left) (by omega)
  have hY2_eq : H.neighborFinset v₂ ∩ Y = U :=
    Finset.eq_of_subset_of_card_le (subset_union_right.trans subset_union_left) (by omega)
  have hY3_eq : H.neighborFinset v₃ ∩ Y = U :=
    Finset.eq_of_subset_of_card_le subset_union_right (by omega)
  have hy123 : 3 ≤ countExact H Y v₁ v₂ v₃ {0, 1, 2} :=
    hU_ge3.trans <| Finset.card_le_card fun y hy ↦
      Finset.mem_filter.mpr ⟨(mem_inter.mp (hY1_eq ▸ hy)).2, by
        ext i; fin_cases i
        · simp [mem_nbhdMask, ((H.mem_neighborFinset v₁ y).mp (mem_inter.mp (hY1_eq ▸ hy)).1).symm]
        · simp [mem_nbhdMask, ((H.mem_neighborFinset v₂ y).mp (mem_inter.mp (hY2_eq ▸ hy)).1).symm]
        · simp [mem_nbhdMask, ((H.mem_neighborFinset v₃ y).mp (mem_inter.mp (hY3_eq ▸ hy)).1).symm]⟩
  exact ⟨hell0, hx123, hy123, by rw [hY1_eq]; exact hU_ge3, hY1_eq.trans hY2_eq.symm,
    hY2_eq.trans hY3_eq.symm⟩

private theorem c5_elim_of_witness (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X)
    (hsurp9 : (#Y : ℤ) * (#X : ℤ) + 9 ≤ (#H.edgeFinset : ℤ))
    (hX1ge3 : 3 ≤ #(H.neighborFinset v₁ ∩ X)) (hell0 : remEdges H v₁ v₂ v₃ = 0)
    (hx123 : 3 ≤ countExact H X v₁ v₂ v₃ {0, 1, 2}) (hy123 : 3 ≤ countExact H Y v₁ v₂ v₃ {0, 1, 2})
    (hY1ge3 : 3 ≤ #(H.neighborFinset v₁ ∩ Y))
    (hY12 : H.neighborFinset v₁ ∩ Y = H.neighborFinset v₂ ∩ Y)
    (hY23 : H.neighborFinset v₂ ∩ Y = H.neighborFinset v₃ ∩ Y)
    {r y w₁ : V} (hrX : r ∈ X) (hyY : y ∈ Y) (hw1 : w₁ ∈ ({v₁, v₂, v₃} : Finset V))
    (hr_nw1 : ¬ H.Adj r w₁) (hr_ny : ¬ H.Adj r y) : False := by
  let UX := (H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)
  by_cases hrU : r ∈ UX
  · have hsumX_lt : #(H.neighborFinset v₁ ∩ X) + #(H.neighborFinset v₂ ∩ X) +
        #(H.neighborFinset v₃ ∩ X) + 1 ≤ 3 * #UX := by
      have h1 : #(H.neighborFinset v₁ ∩ X) ≤ #UX :=
        Finset.card_le_card (subset_union_left.trans subset_union_left)
      have h2 : #(H.neighborFinset v₂ ∩ X) ≤ #UX :=
        Finset.card_le_card (subset_union_right.trans subset_union_left)
      have h3 : #(H.neighborFinset v₃ ∩ X) ≤ #UX := Finset.card_le_card subset_union_right
      have hlt_of : ∀ {S : Finset V}, S ⊆ UX → r ∉ S → #S < #UX := fun hsub hnr ↦
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hnr (heq ▸ hrU)⟩)
      have hnr : r ∉ H.neighborFinset w₁ ∩ X := fun h ↦
        hr_nw1 ((H.mem_neighborFinset w₁ r).mp (mem_inter.mp h).1).symm
      simp only [mem_insert, mem_singleton] at hw1
      rcases hw1 with h | h | h
      · have := hlt_of (subset_union_left.trans subset_union_left) (h ▸ hnr); omega
      · have := hlt_of (subset_union_right.trans subset_union_left) (h ▸ hnr); omega
      · have := hlt_of subset_union_right (h ▸ hnr); omega
    have hUX3 : 3 ≤ #UX :=
      hX1ge3.trans (Finset.card_le_card (subset_union_left.trans subset_union_left))
    have h123Y := keep_count123 H h12 h13 h23 hXY hXV hYV hcov hXind hYind (fun _ ↦ 0)
      fun y' hy' ↦ by
        rw [add_zero]
        exact degree_le_add_claimBound H hcf h12 h13 h23 hXY hXV hYV hcov hYind hYdeg hy'
    rw [Finset.sum_const_zero, add_zero, hell0,
      min_eq_left (by omega : -((#UX : ℤ)) + 3 ≤ 0)] at h123Y
    have : (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * (-((#UX : ℤ)) + 3) ≤
        3 * (-((#UX : ℤ)) + 3) :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hy123) (by omega)
    omega
  · have hr_mask : nbhdMask H v₁ v₂ v₃ r = ∅ := by
      ext i; simp only [mem_nbhdMask, notMem_empty, iff_false]; intro hadj; apply hrU
      fin_cases i
      · exact mem_union_left _ (mem_union_left _
          (mem_inter.mpr ⟨(H.mem_neighborFinset v₁ r).mpr hadj.symm, hrX⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨(H.mem_neighborFinset v₂ r).mpr hadj.symm, hrX⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨(H.mem_neighborFinset v₃ r).mpr hadj.symm, hrX⟩)
    have hr_deg : H.degree r + 1 ≤ #Y := by
      have hsub : H.neighborFinset r ⊆ Y.erase y := fun z hz ↦ by
        have hrz := (H.mem_neighborFinset r z).mp hz
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hr_ny (heq ▸ hrz), ?_⟩
        have hmem : z ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ z
        simp only [mem_union, mem_insert, mem_singleton] at hmem
        rcases hmem with (hX | hY) | (hz1 | hz2 | hz3)
        · exact absurd hrz (hXind r hrX z hX)
        · exact hY
        · exact absurd (mem_nbhdMask.mpr (hz1 ▸ hrz) : (0 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ r)
            (by rw [hr_mask]; simp)
        · exact absurd (mem_nbhdMask.mpr (hz2 ▸ hrz) : (1 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ r)
            (by rw [hr_mask]; simp)
        · exact absurd (mem_nbhdMask.mpr (hz3 ▸ hrz) : (2 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ r)
            (by rw [hr_mask]; simp)
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hyY] at hc
      have : 1 ≤ #Y := Finset.card_pos.mpr ⟨y, hyY⟩; omega
    have hcov' : Y ∪ X ∪ {v₁, v₂, v₃} = Finset.univ := by rw [Finset.union_comm Y X]; exact hcov
    have h123Xd := keep_count123 H h12 h13 h23 hXY.symm hYV hXV hcov' hYind hXind
      (fun x ↦ if x = r then (1 : ℤ) else 0) (fun x hx ↦ by
        split_ifs with heq
        · subst heq; rw [hr_mask, claimBound_empty, add_zero]; exact_mod_cast hr_deg
        · rw [add_zero]
          exact degree_le_add_claimBound H hcf h12 h13 h23 hXY.symm hYV hXV hcov' hXind hXdeg hx)
    rw [Finset.sum_ite_eq' X r, ite_eq_left_iff.mpr (fun h ↦ absurd hrX h), hell0,
      ← hY23, ← hY12, Finset.union_idempotent, Finset.union_idempotent,
      min_eq_left (by omega : -((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 3 ≤ 0),
      mul_comm (#X : ℤ)] at h123Xd
    have : (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 3) ≤
        3 * (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 3) :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hx123) (by omega)
    omega

end MatchingElim

/-- For all `n ≥ 18`, in the canonical partition `univ = X ⊔ Y ⊔ {v₁, v₂, v₃}` with
`#X₁ ≥ #X₂ ≥ #X₃ ≥ 1`, there is no matching of size `3` between `{v₁, v₂, v₃}` and `X`, forcing
`#X₂ = 1`, `#X₃ = 1`, and `X₂ = X₃`. -/
theorem card_X2_X3_eq_one_and_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 18 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hord12 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hord23 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3pos : 1 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u)) :
    #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) = 1 ∧
      #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 1 ∧
      (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u =
        (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u := by
  have hΔ : Fintype.card V - 3 ≤ 2 * (G.distGraph 3).degree v := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'; omega
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXind := neighborFinset_indep_of_cliqueFree_three hcf u
  have hYind := neighborFinset_indep_of_cliqueFree_three hcf v
  have hpart := card_partition_three h12 h13 h23 hXY hXV hYV hcov
  have hXeq : #((G.distGraph 3).neighborFinset u) =
      Fintype.card V - (G.distGraph 3).degree v - 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hYdeg' : ∀ y ∈ (G.distGraph 3).neighborFinset v,
      (G.distGraph 3).degree y ≤ #((G.distGraph 3).neighborFinset u) := fun _ hy ↦
    hXeq ▸ deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy
  have hXdeg' : ∀ x ∈ (G.distGraph 3).neighborFinset u,
      (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v) := fun x _ ↦ by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmax x
  have hsurp9 : (#((G.distGraph 3).neighborFinset v) : ℤ) *
      (#((G.distGraph 3).neighborFinset u) : ℤ) + 9 ≤ (#(G.distGraph 3).edgeFinset : ℤ) := by
    have hs := surplus_ge_nine hn hΔ
    rw [← hXeq, ← SimpleGraph.card_neighborFinset_eq_degree] at hs; exact_mod_cast hs.trans he
  have hX1ge3 : 3 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) := by
    have := card_edgeFinset_le_mul_add_X_add_remEdges (G.distGraph 3) h12 h13 h23
      hXY hXV hYV hcov hXind hYind hYdeg'
    have := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃; omega
  by_contra hnot
  have h23_pair : ∃ a₂ a₃ : V,
      a₂ ∈ (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u ∧
      a₃ ∈ (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u ∧ a₂ ≠ a₃ := by
    by_cases h2 : 2 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u)
    · obtain ⟨a₃, ha₃⟩ := Finset.card_pos.mp (by omega :
        0 < #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u))
      have := Finset.pred_card_le_card_erase
        (s := (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) (a := a₃)
      obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by omega :
        0 < #(((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u).erase a₃))
      exact ⟨a₂, a₃, (Finset.mem_erase.mp ha₂).2, ha₃, (Finset.mem_erase.mp ha₂).1⟩
    · obtain ⟨a₂, hX2eq⟩ := Finset.card_eq_one.mp (by omega :
        #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) = 1)
      obtain ⟨a₃, hX3eq⟩ := Finset.card_eq_one.mp (by omega :
        #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 1)
      exact ⟨a₂, a₃, by rw [hX2eq]; simp, by rw [hX3eq]; simp,
        fun h ↦ hnot ⟨by omega, by omega, by rw [hX2eq, hX3eq, h]⟩⟩
  obtain ⟨a₂, a₃, ha₂, ha₃, ha23⟩ := h23_pair
  have hpos1 : 0 < #(((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) \
      {a₂, a₃}) := by
    have := Finset.le_card_sdiff ({a₂, a₃} : Finset V)
      ((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u)
    have := Finset.card_pair ha23; omega
  obtain ⟨a₁, ha₁_mem⟩ := Finset.card_pos.mp hpos1
  rw [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at ha₁_mem
  obtain ⟨hell0, hx123, hy123, hY1ge3, hY12, hY23⟩ := matching_forces_c5 (G.distGraph 3)
    hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg' hsurp9
    ha₁_mem.1 ha₂ ha₃ ha₁_mem.2.1 ha₁_mem.2.2 ha23
  obtain ⟨y, hy1⟩ := Finset.card_pos.mp (by omega :
    0 < #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v))
  have hy2 : y ∈ (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v := hY12 ▸ hy1
  have hy3 : y ∈ (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v := hY23 ▸ hy2
  have hyY : y ∈ (G.distGraph 3).neighborFinset v := (mem_inter.mp hy1).2
  obtain ⟨r, _, hvr, _, _, hvr1, _, hry2, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y).mp hyY)).2
  obtain ⟨w₁, _, hvw1a, _, _, hvw1, _, hw1u, _⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hvu).2
  have hw1 : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := by
    have hmem : w₁ ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ w₁
    simp only [mem_union] at hmem
    rcases hmem with (hX | hY) | hV
    · exact absurd (((G.distGraph 3).mem_neighborFinset u w₁).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hw1u]))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v w₁).mp hY)
        (not_adj_distGraph_three_of_edist_le_two (by rw [hvw1]; decide))
    · exact hV
  have hrX : r ∈ (G.distGraph 3).neighborFinset u := by
    have hmem : r ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
        {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ r
    simp only [mem_union, mem_insert, mem_singleton] at hmem
    rcases hmem with (hX | hY) | (rfl | rfl | rfl)
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v r).mp hY)
        (not_adj_distGraph_three_of_edist_le_two (by rw [hvr1]; decide))
    · exact absurd (((G.distGraph 3).mem_neighborFinset r y).mp (mem_inter.mp hy1).1)
        (not_adj_distGraph_three_of_edist_le_two hry2.le)
    · exact absurd (((G.distGraph 3).mem_neighborFinset r y).mp (mem_inter.mp hy2).1)
        (not_adj_distGraph_three_of_edist_le_two hry2.le)
    · exact absurd (((G.distGraph 3).mem_neighborFinset r y).mp (mem_inter.mp hy3).1)
        (not_adj_distGraph_three_of_edist_le_two hry2.le)
  exact c5_elim_of_witness (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hXdeg' hYdeg' hsurp9 hX1ge3 hell0 hx123 hy123 hY1ge3 hY12 hY23 hrX hyY hw1
    (not_adj_distGraph_three_of_common_adj hvr.symm hvw1a)
    (not_adj_distGraph_three_of_edist_le_two hry2.le)

end Papers.arxiv_2604_28060
