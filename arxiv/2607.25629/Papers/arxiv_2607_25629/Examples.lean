module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.BaseCases
public import Papers.arxiv_2607_25629.MainTheorem

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Concrete Realizations, Figures, and the Counterexample of Remark `rem:v1`

This module formalizes the concrete realizing graphs from `fig_edge-girth-seq`,
`fig_same-seq-diff-vertices`, `fig_counterexample`, and Remark `rem:v1` of
*On the Realizability of Edge-Girth Sequences* (`arXiv:2607.25629`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_25629.fig1Graph`, `Papers.arxiv_2607_25629.fig1Graph_connected`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_fig1Graph`,
  `Papers.arxiv_2607_25629.realizable_fig1Seq`: concrete 6-vertex connected graph realizing
  `(3^(3), 4^(3), ⊤^(1))` (`fig_edge-girth-seq`).
* `Papers.arxiv_2607_25629.fig7LeftGraph`, `Papers.arxiv_2607_25629.fig7RightGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_fig7LeftGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_fig7RightGraph`,
  `Papers.arxiv_2607_25629.fig7_same_edgeGirthSeq_diff_vertices`: connected realizations of
  `(3^(9))` on `5` vertices and on `7` vertices (`fig_same-seq-diff-vertices`).
* `Papers.arxiv_2607_25629.petersenMinusGraph`,
  `Papers.arxiv_2607_25629.petersenMinusGraph_connected`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_petersenMinusGraph`,
  `Papers.arxiv_2607_25629.petersenMinusGraph_diam`,
  `Papers.arxiv_2607_25629.maxDiam_replicate_eleven_five`: the Petersen graph minus one vertex
  and one edge, realizing `(5^(11))` with exact maximum diameter `4` (`rem:v1`,
  `fig_counterexample`).
* `Papers.arxiv_2607_25629.remV1Step1Graph`, `Papers.arxiv_2607_25629.remV1MidVert`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_remV1Step1Graph`,
  `Papers.arxiv_2607_25629.remV1Step1Graph_dist_p_v`,
  `Papers.arxiv_2607_25629.seven_le_maxDiam_remV1Step1`: intermediate path-attachment graph `R`
  realizing `(5^(11), 11^(8))` with `d* ≥ 7` (`rem:v1`).
* `Papers.arxiv_2607_25629.remV1CounterexampleGraph`,
  `Papers.arxiv_2607_25629.edgeGirthSeq_remV1CounterexampleGraph`,
  `Papers.arxiv_2607_25629.finiteRealizable_five_11_eleven_12`: two-step path-attachment
  realization of `(5^(11), 11^(12))` refuting the simplified threshold (`rem:v1`,
  `fig_counterexample`).

## Source correspondence

Corresponds to `main.tex` lines 136--144 (`fig_edge-girth-seq`),
lines 1031--1072 (`rem:v1`, `fig_counterexample`), and lines 1129--1136
(`fig_same-seq-diff-vertices`), together with `figures/fig_edge_girth_seq.tex`,
`figures/fig_counterexample.tex`, and `figures/fig_last_example.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Combinatorial verification helpers for finite simple graphs -/

section Helpers

private lemma connected_of_adj_lt {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hstep : ∀ x : Fin (n + 1), x ≠ 0 → ∃ y : Fin (n + 1), y.val < x.val ∧ G.Adj y x) :
    G.Connected := by
  refine (connected_iff_exists_forall_reachable G).2 ⟨0, fun x => ?_⟩
  suffices ∀ k : ℕ, ∀ y : Fin (n + 1), y.val ≤ k → G.Reachable 0 y from this x.val x le_rfl
  intro k
  induction k with
  | zero =>
    intro y hy
    have hy0 : y = 0 := Fin.ext (Nat.eq_zero_of_le_zero hy)
    subst hy0
    exact Reachable.rfl
  | succ k ih =>
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact Reachable.rfl
    · obtain ⟨z, hzlt, hadj⟩ := hstep y hy0
      exact (ih z (by omega)).trans hadj.reachable

private lemma card_edgeFinset_of_sum_degrees {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hdeg : ∑ v : Fin n, G.degree v = 2 * m) :
    G.edgeFinset.card = m := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hdeg] at hsum
  omega

private lemma deleteEdges_adj_of_ne {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (hxy : G.Adj x y) (h1 : ¬(x = u ∧ y = v)) (h2 : ¬(x = v ∧ y = u)) :
    (G.deleteEdges {s(u, v)}).Adj x y := by
  rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨hxy, by rintro (h | h); exacts [h1 h, h2 h]⟩

private lemma edgeGirth_eq_three_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    edgeGirth G s(u, v) = 3 := by
  refine le_antisymm ?_ (three_le_edgeGirth G s(u, v))
  rw [edgeGirth_eq_one_add_edist_deleteEdges huv]
  have huw := deleteEdges_adj_of_ne (u := u) (v := v) hwu.symm
    (fun h => hvw.ne h.2.symm) (fun h => huv.ne h.1)
  have hwv := deleteEdges_adj_of_ne (u := u) (v := v) hvw.symm
    (fun h => hwu.ne h.1) (fun h => huv.ne h.2.symm)
  calc 1 + (G.deleteEdges {s(u, v)}).edist u v
      ≤ 1 + ((Walk.cons huw (Walk.cons hwv Walk.nil)).length : ℕ∞) :=
        add_le_add_right (edist_le _) 1
    _ = 3 := rfl

private lemma edgeGirth_le_four_of_quad {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hav : a ≠ v) (hbu : b ≠ u)
    (hua : G.Adj u a) (hab : G.Adj a b) (hbv : G.Adj b v) :
    edgeGirth G s(u, v) ≤ 4 := by
  rw [edgeGirth_eq_one_add_edist_deleteEdges huv]
  have hua' := deleteEdges_adj_of_ne (u := u) (v := v) hua
    (fun h => hav h.2) (fun h => huv.ne h.1)
  have hab' := deleteEdges_adj_of_ne (u := u) (v := v) hab
    (fun h => hua.ne h.1.symm) (fun h => hav h.1)
  have hbv' := deleteEdges_adj_of_ne (u := u) (v := v) hbv
    (fun h => hbu h.1) (fun h => huv.ne h.2.symm)
  calc 1 + (G.deleteEdges {s(u, v)}).edist u v
      ≤ 1 + ((Walk.cons hua' (Walk.cons hab' (Walk.cons hbv' Walk.nil))).length : ℕ∞) :=
        add_le_add_right (edist_le _) 1
    _ = 4 := rfl

private lemma edgeGirth_le_five_of_pent {V : Type*} {G : SimpleGraph V} {u v a b c : V}
    (huv : G.Adj u v) (hav : a ≠ v) (hcu : c ≠ u)
    (hua : G.Adj u a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcv : G.Adj c v) :
    edgeGirth G s(u, v) ≤ 5 := by
  rw [edgeGirth_eq_one_add_edist_deleteEdges huv]
  have hua' := deleteEdges_adj_of_ne (u := u) (v := v) hua
    (fun h => hav h.2) (fun h => huv.ne h.1)
  have hab' := deleteEdges_adj_of_ne (u := u) (v := v) hab
    (fun h => hua.ne h.1.symm) (fun h => hav h.1)
  have hbc' := deleteEdges_adj_of_ne (u := u) (v := v) hbc
    (fun h => hcv.ne h.2) (fun h => hcu h.2)
  have hcv' := deleteEdges_adj_of_ne (u := u) (v := v) hcv
    (fun h => hcu h.1) (fun h => huv.ne h.2.symm)
  let W := Walk.cons hua' (Walk.cons hab' (Walk.cons hbc' (Walk.cons hcv' Walk.nil)))
  calc 1 + (G.deleteEdges {s(u, v)}).edist u v
      ≤ 1 + (W.length : ℕ∞) := add_le_add_right (edist_le W) 1
    _ = 5 := rfl

private lemma enat_eq_of_le_lt {x : ℕ∞} {m : ℕ} (hle : (m : ℕ∞) ≤ x)
    (hlt : x < ((m + 1 : ℕ) : ℕ∞)) : x = (m : ℕ) := by
  cases x with
  | top => exact absurd hlt (not_lt_of_ge le_top)
  | coe k =>
    have h1 : m ≤ k := Nat.cast_le.mp hle
    have h2 : k < m + 1 := Nat.cast_lt.mp hlt
    exact congrArg Nat.cast (by omega : k = m)

private lemma four_le_edgeGirth_of_no_triangle {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hno3 : ∀ w : V, G.Adj v w → ¬G.Adj w u) :
    (4 : ℕ∞) ≤ edgeGirth G s(u, v) := by
  by_contra hlt; push Not at hlt
  have hg := enat_eq_of_le_lt (m := 3) (three_le_edgeGirth G s(u, v)) hlt
  obtain ⟨hreach, hdist⟩ := dist_deleteEdges_eq_of_edgeGirth_eq huv hg
  obtain ⟨p, _, hplen⟩ := hreach.exists_path_of_dist
  rw [hdist] at hplen
  rcases p with _ | ⟨huw, _ | ⟨hwz, _ | _⟩⟩ <;> simp at hplen
  exact hno3 _ (deleteEdges_adj.1 hwz).1.symm (deleteEdges_adj.1 huw).1.symm

private lemma five_le_edgeGirth_of_no_tri_quad {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hno3 : ∀ w : V, G.Adj v w → ¬G.Adj w u)
    (hno4 : ∀ a b : V, a ≠ v → b ≠ u → G.Adj u a → G.Adj a b → ¬G.Adj b v) :
    (5 : ℕ∞) ≤ edgeGirth G s(u, v) := by
  by_contra hlt; push Not at hlt
  have hg := enat_eq_of_le_lt (m := 4) (four_le_edgeGirth_of_no_triangle huv hno3) hlt
  obtain ⟨hreach, hdist⟩ := dist_deleteEdges_eq_of_edgeGirth_eq huv hg
  obtain ⟨p, _, hplen⟩ := hreach.exists_path_of_dist
  rw [hdist] at hplen
  rcases p with _ | ⟨hua, _ | ⟨hab, _ | ⟨hbz, _ | _⟩⟩⟩ <;> simp at hplen
  obtain ⟨huaG, hua_ne⟩ := deleteEdges_adj.1 hua
  obtain ⟨habG, _⟩ := deleteEdges_adj.1 hab
  obtain ⟨hbvG, hbv_ne⟩ := deleteEdges_adj.1 hbz
  exact hno4 _ _ (fun h => hua_ne (by simp [h])) (fun h => hbv_ne (by simp [h])) huaG habG hbvG

private lemma edgeGirth_eq_top_of_pendant {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hdeg1 : ∀ w : V, G.Adj v w → w = u) :
    edgeGirth G s(u, v) = ⊤ := by
  rw [edgeGirth_eq_one_add_edist_deleteEdges huv]
  have hnr : ¬(G.deleteEdges {s(u, v)}).Reachable u v := by
    rintro ⟨p⟩
    have q := p.reverse
    cases q with
    | nil => exact huv.ne rfl
    | @cons _ w _ hvw _ =>
      obtain ⟨hvwG, hne⟩ := deleteEdges_adj.1 hvw
      have hwu : w = u := hdeg1 w hvwG
      exact hne (by simp [hwu, Sym2.eq_swap])
  simp [edist_eq_top_of_not_reachable hnr]

private lemma edgeGirthSeq_eq_replicate_of_forall {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hcard : G.edgeFinset.card = m) {g : ℕ∞}
    (heg : ∀ u v : Fin n, G.Adj u v → edgeGirth G s(u, v) = g) :
    edgeGirthSeq G = Multiset.replicate m g := by
  rw [edgeGirthSeq_eq_map G]
  have hconst : G.edgeFinset.val.map (edgeGirth G) = G.edgeFinset.val.map (fun _ => g) := by
    refine Multiset.map_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v => exact heg u v ((G.mem_edgeSet).1 (mem_edgeFinset.1 he))
  rw [hconst, Multiset.map_const', Finset.card_val, hcard]

private lemma walk_length_ge_of_step {V : Type*} {G : SimpleGraph V} (D : V → V → ℕ)
    (hzero : ∀ x, D x x = 0)
    (hstep : ∀ a b y, G.Adj a b → D a y ≤ D b y + 1)
    {x y : V} (p : G.Walk x y) : D x y ≤ p.length := by
  induction p with
  | nil => simp [hzero]
  | @cons a b c hadj q ih =>
    have h := hstep a b c hadj
    rw [Walk.length_cons]
    omega

private lemma exists_walk_of_pred {V : Type*} {G : SimpleGraph V} (D : V → V → ℕ)
    (heq0 : ∀ x y, D x y = 0 → x = y)
    (hpred : ∀ x y, 0 < D x y → ∃ z, G.Adj x z ∧ D z y + 1 = D x y) :
    ∀ (k : ℕ) (x y : V), D x y = k → ∃ p : G.Walk x y, p.length = k
  | 0, x, y, h0 => by
    obtain rfl := heq0 x y h0
    exact ⟨Walk.nil, rfl⟩
  | k + 1, x, y, hk => by
    obtain ⟨z, hadj, hdz⟩ := hpred x y (by omega)
    obtain ⟨q, hq⟩ := exists_walk_of_pred D heq0 hpred k z y (by omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

end Helpers

/-! ### 2. Concrete realization of `(3^(3), 4^(3), ⊤^(1))` (`fig_edge-girth-seq`) -/

section Fig1

/-- Symmetric adjacency table on `Fin 6` for the graph of `fig_edge-girth-seq`
(`t1 = 0, t2 = 1, t3 = 2, q1 = 3, q2 = 4, b1 = 5`), with triangle `{0, 1, 2}`, square
`{0, 3, 4, 1}` sharing `{0, 1}`, and bridge `{2, 5}`. -/
def fig1Adj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0
  | 1, 2 | 2, 1
  | 0, 2 | 2, 0
  | 0, 3 | 3, 0
  | 3, 4 | 4, 3
  | 4, 1 | 1, 4
  | 2, 5 | 5, 2 => true
  | _, _ => false

/-- Concrete 6-vertex graph `G` from `fig_edge-girth-seq` realizing `(3^(3), 4^(3), ⊤^(1))`. -/
def fig1Graph : SimpleGraph (Fin 6) where
  Adj u v := fig1Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem fig1Graph_adj (u v : Fin 6) : fig1Graph.Adj u v ↔ fig1Adj u v = true := Iff.rfl

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (fig1Adj u v = true))

/-- Connectivity of the graph `fig1Graph` (`fig_edge-girth-seq`). -/
theorem fig1Graph_connected : fig1Graph.Connected :=
  connected_of_adj_lt (by decide)

private def fig1EdgeEnum : Fin 7 → Sym2 (Fin 6)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(0, 2)
  | 3 => s(0, 3)
  | 4 => s(3, 4)
  | 5 => s(4, 1)
  | 6 => s(2, 5)

private lemma fig1EdgeEnum_injective : Function.Injective fig1EdgeEnum := by decide

private lemma fig1Graph_edgeFinset_eq :
    fig1Graph.edgeFinset = Finset.univ.map ⟨fig1EdgeEnum, fig1EdgeEnum_injective⟩ := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro e he
    rw [Finset.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    rw [mem_edgeFinset]
    revert i
    decide
  · rw [Finset.card_map, Finset.card_fin,
      card_edgeFinset_of_sum_degrees (G := fig1Graph) (m := 7) (by decide)]

/-- The triangle edges `{0, 1}`, `{1, 2}`, and `{0, 2}` of `fig1Graph` have edge-girth `3`
(`fig_edge-girth-seq`). -/
theorem edgeGirth_fig1Graph_triangle :
    edgeGirth fig1Graph s(0, 1) = 3 ∧
      edgeGirth fig1Graph s(1, 2) = 3 ∧
      edgeGirth fig1Graph s(0, 2) = 3 :=
  ⟨edgeGirth_eq_three_of_triangle (w := 2) (by decide) (by decide) (by decide),
    edgeGirth_eq_three_of_triangle (w := 0) (by decide) (by decide) (by decide),
    edgeGirth_eq_three_of_triangle (w := 1) (by decide) (by decide) (by decide)⟩

/-- The dashed 4-cycle edges `{0, 3}`, `{3, 4}`, and `{4, 1}` of `fig1Graph` have edge-girth `4`
(`fig_edge-girth-seq`). -/
theorem edgeGirth_fig1Graph_square :
    edgeGirth fig1Graph s(0, 3) = 4 ∧
      edgeGirth fig1Graph s(3, 4) = 4 ∧
      edgeGirth fig1Graph s(4, 1) = 4 := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact edgeGirth_le_four_of_quad (a := 1) (b := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact four_le_edgeGirth_of_no_triangle (by decide) (by decide)
  · exact edgeGirth_le_four_of_quad (a := 0) (b := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact four_le_edgeGirth_of_no_triangle (by decide) (by decide)
  · exact edgeGirth_le_four_of_quad (a := 3) (b := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact four_le_edgeGirth_of_no_triangle (by decide) (by decide)

/-- The bridge `{2, 5}` of `fig1Graph` has edge-girth `⊤` (`fig_edge-girth-seq`). -/
theorem edgeGirth_fig1Graph_bridge : edgeGirth fig1Graph s(2, 5) = ⊤ :=
  edgeGirth_eq_top_of_pendant (by decide) (by decide)

/-- The edge-girth sequence of `fig1Graph` is `(3^(3), 4^(3), ⊤^(1))` (`fig_edge-girth-seq`). -/
theorem edgeGirthSeq_fig1Graph :
    edgeGirthSeq fig1Graph =
      Multiset.replicate 3 3 + Multiset.replicate 3 4 + Multiset.replicate 1 ⊤ := by
  obtain ⟨ht1, ht2, ht3⟩ := edgeGirth_fig1Graph_triangle
  obtain ⟨hs1, hs2, hs3⟩ := edgeGirth_fig1Graph_square
  rw [edgeGirthSeq_eq_map fig1Graph, fig1Graph_edgeFinset_eq, Finset.map_val, Multiset.map_map]
  have huniv : (Finset.univ : Finset (Fin 7)).val =
      (0 : Fin 7) ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 6 ::ₘ 0 := by decide
  rw [huniv]
  simp only [Multiset.map_cons, Multiset.map_zero, Function.comp_apply,
    Function.Embedding.coeFn_mk, fig1EdgeEnum, ht1, ht2, ht3, hs1, hs2, hs3,
    edgeGirth_fig1Graph_bridge]
  rfl

/-- Realizability of `(3^(3), 4^(3), ⊤^(1))` witnessed by `fig1Graph` (`fig_edge-girth-seq`). -/
theorem realizable_fig1Seq :
    Realizable (Multiset.replicate 3 3 + Multiset.replicate 3 4 + Multiset.replicate 1 ⊤) :=
  edgeGirthSeq_fig1Graph ▸ realizable_of_connected fig1Graph_connected

end Fig1

/-! ### 3. Realizations of `(3^(9))` on `5` and `7` vertices (`fig_same-seq-diff-vertices`) -/

section Fig7

/-- Symmetric adjacency table on `Fin 5` for the 5-vertex graph of `fig_same-seq-diff-vertices`
(complete graph `K_5` minus the single edge `{0, 4}`, having `9` edges). -/
def fig7LeftAdj (u v : Fin 5) : Bool :=
  u != v && !((u == 0 && v == 4) || (u == 4 && v == 0))

/-- Concrete 5-vertex connected graph from `fig_same-seq-diff-vertices` realizing `(3^(9))`. -/
def fig7LeftGraph : SimpleGraph (Fin 5) where
  Adj u v := fig7LeftAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem fig7LeftGraph_adj (u v : Fin 5) : fig7LeftGraph.Adj u v ↔ fig7LeftAdj u v = true :=
  Iff.rfl

instance instDecidableRelFig7LeftGraphAdj : DecidableRel fig7LeftGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (fig7LeftAdj u v = true))

/-- Symmetric adjacency table on `Fin 7` for the 7-vertex graph of `fig_same-seq-diff-vertices`
(three triangles `{0, 1, 2}`, `{2, 3, 4}`, `{4, 5, 6}` chained at vertices `2` and `4`). -/
def fig7RightAdj (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2
  | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 2 | 2, 4
  | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 4 | 4, 6 => true
  | _, _ => false

/-- Concrete 7-vertex connected graph from `fig_same-seq-diff-vertices` realizing `(3^(9))`. -/
def fig7RightGraph : SimpleGraph (Fin 7) where
  Adj u v := fig7RightAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem fig7RightGraph_adj (u v : Fin 7) : fig7RightGraph.Adj u v ↔ fig7RightAdj u v = true :=
  Iff.rfl

instance instDecidableRelFig7RightGraphAdj : DecidableRel fig7RightGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (fig7RightAdj u v = true))

/-- Connectivity of the 5-vertex graph `fig7LeftGraph` (`fig_same-seq-diff-vertices`). -/
theorem fig7LeftGraph_connected : fig7LeftGraph.Connected :=
  connected_of_adj_lt (by decide)

/-- Connectivity of the 7-vertex graph `fig7RightGraph` (`fig_same-seq-diff-vertices`). -/
theorem fig7RightGraph_connected : fig7RightGraph.Connected :=
  connected_of_adj_lt (by decide)

/-- The 5-vertex graph `fig7LeftGraph` has edge-girth sequence `(3^(9))`
(`fig_same-seq-diff-vertices`). -/
theorem edgeGirthSeq_fig7LeftGraph :
    edgeGirthSeq fig7LeftGraph = Multiset.replicate 9 3 := by
  refine edgeGirthSeq_eq_replicate_of_forall
    (card_edgeFinset_of_sum_degrees (G := fig7LeftGraph) (m := 9) (by decide)) ?_
  have htri : ∀ u v : Fin 5, fig7LeftGraph.Adj u v →
      ∃ w : Fin 5, fig7LeftGraph.Adj v w ∧ fig7LeftGraph.Adj w u := by decide
  intro u v huv
  obtain ⟨w, hvw, hwu⟩ := htri u v huv
  exact edgeGirth_eq_three_of_triangle huv hvw hwu

/-- The 7-vertex graph `fig7RightGraph` has edge-girth sequence `(3^(9))`
(`fig_same-seq-diff-vertices`). -/
theorem edgeGirthSeq_fig7RightGraph :
    edgeGirthSeq fig7RightGraph = Multiset.replicate 9 3 := by
  refine edgeGirthSeq_eq_replicate_of_forall
    (card_edgeFinset_of_sum_degrees (G := fig7RightGraph) (m := 9) (by decide)) ?_
  have htri : ∀ u v : Fin 7, fig7RightGraph.Adj u v →
      ∃ w : Fin 7, fig7RightGraph.Adj v w ∧ fig7RightGraph.Adj w u := by decide
  intro u v huv
  obtain ⟨w, hvw, hwu⟩ := htri u v huv
  exact edgeGirth_eq_three_of_triangle huv hvw hwu

/-- Two connected graphs with different vertex counts (`5 ≠ 7`) realize the same edge-girth
sequence `(3^(9))` (`fig_same-seq-diff-vertices`). -/
theorem fig7_same_edgeGirthSeq_diff_vertices :
    fig7LeftGraph.Connected ∧
      fig7RightGraph.Connected ∧
      edgeGirthSeq fig7LeftGraph = Multiset.replicate 9 3 ∧
      edgeGirthSeq fig7RightGraph = Multiset.replicate 9 3 ∧
      Fintype.card (Fin 5) ≠ Fintype.card (Fin 7) :=
  ⟨fig7LeftGraph_connected, fig7RightGraph_connected,
    edgeGirthSeq_fig7LeftGraph, edgeGirthSeq_fig7RightGraph, by decide⟩

end Fig7

/-! ### 4. Remark `rem:v1` and `fig_counterexample`: `(5^(11), 11^(12))` -/

section RemV1

/-- Symmetric adjacency table on `Fin 9` for the Petersen graph minus one vertex and one edge
(`fig_counterexample`, `rem:v1`), drawn as the 9-cycle `0-4-8-3-6-1-5-2-7-0` with two chords
`{3, 7}` and `{5, 8}`. -/
def petersenMinusAdj (u v : Fin 9) : Bool :=
  match u.val, v.val with
  | 0, 4 | 4, 0
  | 1, 5 | 5, 1
  | 2, 5 | 5, 2
  | 1, 6 | 6, 1
  | 3, 6 | 6, 3
  | 0, 7 | 7, 0
  | 2, 7 | 7, 2
  | 3, 7 | 7, 3
  | 3, 8 | 8, 3
  | 4, 8 | 8, 4
  | 5, 8 | 8, 5 => true
  | _, _ => false

/-- The Petersen graph with one vertex and one edge removed (`fig_counterexample`, `rem:v1`),
having `9` vertices and `11` edges of edge-girth `5`. -/
def petersenMinusGraph : SimpleGraph (Fin 9) where
  Adj u v := petersenMinusAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

@[simp]
theorem petersenMinusGraph_adj (u v : Fin 9) :
    petersenMinusGraph.Adj u v ↔ petersenMinusAdj u v = true := Iff.rfl

instance instDecidableRelPetersenMinusGraphAdj : DecidableRel petersenMinusGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (petersenMinusAdj u v = true))

private def petersenMinusDistRow : ℕ → List ℕ
  | 0 => [0, 4, 2, 2, 1, 3, 3, 1, 2]
  | 1 => [4, 0, 2, 2, 3, 1, 1, 3, 2]
  | 2 => [2, 2, 0, 2, 3, 1, 3, 1, 2]
  | 3 => [2, 2, 2, 0, 2, 2, 1, 1, 1]
  | 4 => [1, 3, 3, 2, 0, 2, 3, 2, 1]
  | 5 => [3, 1, 1, 2, 2, 0, 2, 2, 1]
  | 6 => [3, 1, 3, 1, 3, 2, 0, 2, 2]
  | 7 => [1, 3, 1, 1, 2, 2, 2, 0, 2]
  | _ => [2, 2, 2, 1, 1, 1, 2, 2, 0]

private def petersenMinusDist (x y : Fin 9) : ℕ :=
  (petersenMinusDistRow x.val).getD y.val 0

private lemma petersenMinusDist_zero : ∀ x : Fin 9, petersenMinusDist x x = 0 := by decide

private lemma petersenMinusDist_eq_zero :
    ∀ x y : Fin 9, petersenMinusDist x y = 0 → x = y := by decide

private lemma petersenMinusDist_step :
    ∀ a b y : Fin 9, petersenMinusGraph.Adj a b →
      petersenMinusDist a y ≤ petersenMinusDist b y + 1 := by decide

private lemma petersenMinusDist_pred :
    ∀ x y : Fin 9, 0 < petersenMinusDist x y →
      ∃ z : Fin 9, petersenMinusGraph.Adj x z ∧
        petersenMinusDist z y + 1 = petersenMinusDist x y := by decide

/-- Connectivity of `petersenMinusGraph` (`rem:v1`, `fig_counterexample`). -/
theorem petersenMinusGraph_connected : petersenMinusGraph.Connected where
  preconnected x y := by
    obtain ⟨p, _⟩ := exists_walk_of_pred petersenMinusDist petersenMinusDist_eq_zero
      petersenMinusDist_pred (petersenMinusDist x y) x y rfl
    exact ⟨p⟩

private lemma petersenMinusGraph_dist_eq (x y : Fin 9) :
    petersenMinusGraph.dist x y = petersenMinusDist x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_of_pred petersenMinusDist petersenMinusDist_eq_zero
      petersenMinusDist_pred (petersenMinusDist x y) x y rfl
    exact hp ▸ dist_le p
  · obtain ⟨p, _, hp⟩ := petersenMinusGraph_connected.exists_path_of_dist x y
    rw [← hp]
    exact walk_length_ge_of_step petersenMinusDist petersenMinusDist_zero petersenMinusDist_step p

/-- Every edge of `petersenMinusGraph` has edge-girth `5` (`rem:v1`, `fig_counterexample`). -/
theorem edgeGirth_petersenMinusGraph {e : Sym2 (Fin 9)} (he : e ∈ petersenMinusGraph.edgeSet) :
    edgeGirth petersenMinusGraph e = 5 := by
  have hno3 : ∀ u v w : Fin 9, petersenMinusGraph.Adj u v →
      petersenMinusGraph.Adj v w → ¬petersenMinusGraph.Adj w u := by decide
  have hno4 : ∀ u v a b : Fin 9, petersenMinusGraph.Adj u v → a ≠ v → b ≠ u →
      petersenMinusGraph.Adj u a → petersenMinusGraph.Adj a b →
      ¬petersenMinusGraph.Adj b v := by decide
  have hex5 : ∀ u v : Fin 9, petersenMinusGraph.Adj u v →
      ∃ a b c : Fin 9, a ≠ v ∧ c ≠ u ∧
        petersenMinusGraph.Adj u a ∧ petersenMinusGraph.Adj a b ∧
        petersenMinusGraph.Adj b c ∧ petersenMinusGraph.Adj c v := by decide
  induction e using Sym2.ind with
  | _ u v =>
    have huv : petersenMinusGraph.Adj u v := he
    obtain ⟨a, b, c, hav, hcu, hua, hab, hbc, hcv⟩ := hex5 u v huv
    exact le_antisymm (edgeGirth_le_five_of_pent huv hav hcu hua hab hbc hcv)
      (five_le_edgeGirth_of_no_tri_quad huv (fun w => hno3 u v w huv)
        (fun a b => hno4 u v a b huv))

/-- `petersenMinusGraph` realizes the sequence `S_0 = (5^(11))` (`rem:v1`,
`fig_counterexample`). -/
theorem edgeGirthSeq_petersenMinusGraph :
    edgeGirthSeq petersenMinusGraph = Multiset.replicate 11 5 :=
  edgeGirthSeq_eq_replicate_of_forall
    (card_edgeFinset_of_sum_degrees (G := petersenMinusGraph) (m := 11) (by decide))
    fun _ _ huv => edgeGirth_petersenMinusGraph huv

/-- `petersenMinusGraph` has diameter `4` (`rem:v1`). -/
theorem petersenMinusGraph_diam : petersenMinusGraph.diam = 4 := by
  refine le_antisymm ?_ ?_
  · have hbound : ∀ x y : Fin 9, petersenMinusDist x y ≤ 4 := by decide
    obtain ⟨x, y, hxy⟩ := petersenMinusGraph.exists_dist_eq_diam
    rw [← hxy, petersenMinusGraph_dist_eq]
    exact hbound x y
  · have hd01 : petersenMinusGraph.dist 0 1 = 4 := by
      rw [petersenMinusGraph_dist_eq]; decide
    calc 4 = petersenMinusGraph.dist 0 1 := hd01.symm
      _ ≤ petersenMinusGraph.diam :=
        dist_le_diam (connected_iff_ediam_ne_top.mp petersenMinusGraph_connected)

/-- Lower bound `4 ≤ d*_{(5^(11))}` witnessed by `petersenMinusGraph` (`rem:v1`). -/
theorem four_le_maxDiam_petersenMinusSeq : 4 ≤ maxDiam (Multiset.replicate 11 5) :=
  calc 4 = petersenMinusGraph.diam := petersenMinusGraph_diam.symm
    _ ≤ maxDiam (Multiset.replicate 11 5) :=
      diam_le_maxDiam petersenMinusGraph_connected edgeGirthSeq_petersenMinusGraph

private lemma dist_five_cycle_support_le_two {V : Type*} {G : SimpleGraph V} {x₀ : V}
    {C : G.Walk x₀ x₀} (hC : C.IsCycle) {e : Sym2 V} (he : e ∈ C.edges)
    (hreal : (C.length : ℕ∞) = edgeGirth G e) (hlen : C.length = 5)
    {a b : V} (ha : a ∈ C.support) (hb : b ∈ C.support) :
    G.dist a b ≤ 2 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 ha
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hb
  rw [dist_getVert_eq_of_realizing_cycle hC he hreal hi hj, hlen]
  omega

private lemma exists_cut_edge_of_walk {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (W : G.Walk a b) (h : a ∈ S ↔ b ∉ S) :
    ∃ e ∈ W.edges, ∃ x ∈ S, ∃ y ∉ S, e = s(x, y) := by
  induction W with
  | nil =>
    rename_i u
    by_cases hu : u ∈ S
    · exact absurd hu (h.mp hu)
    · exact absurd (h.mpr hu) hu
  | @cons a c b _ W' ih =>
    by_cases ha : a ∈ S
    · have hb : b ∉ S := h.mp ha
      by_cases hc : c ∈ S
      · obtain ⟨e, he, x, hx, y, hy, hxy⟩ := ih ⟨fun _ => hb, fun _ => hc⟩
        exact ⟨e, List.mem_cons_of_mem _ he, x, hx, y, hy, hxy⟩
      · exact ⟨s(a, c), List.mem_cons_self, a, ha, c, hc, rfl⟩
    · have hb : b ∈ S := Classical.not_not.1 (mt h.mpr ha)
      by_cases hc : c ∈ S
      · exact ⟨s(a, c), List.mem_cons_self, c, hc, a, ha, Sym2.eq_swap⟩
      · obtain ⟨e, he, x, hx, y, hy, hxy⟩ :=
          ih ⟨fun h' => absurd h' hc, fun hnot => absurd hb hnot⟩
        exact ⟨e, List.mem_cons_of_mem _ he, x, hx, y, hy, hxy⟩

/-- Exact maximum diameter `d*_{(5^(11))} = 4` (`rem:v1`). -/
theorem maxDiam_replicate_eleven_five : maxDiam (Multiset.replicate 11 5) = 4 := by
  classical
  refine le_antisymm ?_ four_le_maxDiam_petersenMinusSeq
  have hFR : FiniteRealizable (Multiset.replicate 11 5) :=
    ⟨edgeGirthSeq_petersenMinusGraph ▸ realizable_of_connected petersenMinusGraph_connected,
      fun x hx => by
        rw [Multiset.mem_replicate] at hx
        exact ⟨hx.2 ▸ by decide, hx.2 ▸ ENat.natCast_lt_top 5⟩⟩
  obtain ⟨n, G, hconn, hseq, hdiam⟩ := maxDiam_attained hFR.realizable
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [← hdiam]
  by_contra hlt
  have hd5 : 5 ≤ G.diam := by omega
  have hcard : G.edgeFinset.card = 11 := by
    rw [← card_edgeGirthSeq G, hseq, Multiset.card_replicate]
  have heg : ∀ e ∈ G.edgeSet, edgeGirth G e = 5 := by
    intro e he
    have hmem : edgeGirth G e ∈ edgeGirthSeq G := by
      rw [edgeGirthSeq_eq_map G, Multiset.mem_map]
      exact ⟨e, mem_edgeFinset.2 he, rfl⟩
    rw [hseq, Multiset.mem_replicate] at hmem
    exact hmem.2
  have : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨x₀, y₀, hxy₀⟩ := G.exists_dist_eq_diam
  obtain ⟨P₀, _, hP₀len⟩ := hconn.exists_path_of_dist x₀ y₀
  have hlen5 : 5 ≤ P₀.length := by omega
  have hp_dist : ∀ {i j : ℕ}, i ≤ j → j ≤ 5 → G.dist (P₀.getVert i) (P₀.getVert j) = j - i := by
    intro i j hij hj5
    have hvi_j : (P₀.drop i).getVert (j - i) = P₀.getVert j := by
      rw [Walk.drop_getVert]; congr 1; omega
    let seg : G.Walk (P₀.getVert i) (P₀.getVert j) := ((P₀.drop i).take (j - i)).copy rfl hvi_j
    have hseg_len : seg.length = j - i := by
      simp [seg, Walk.take_length, Walk.drop_length]; omega
    refine le_antisymm (hseg_len ▸ dist_le seg) ?_
    obtain ⟨Q, _, hQlen⟩ := (hconn.preconnected (P₀.getVert i) (P₀.getVert j)).exists_path_of_dist
    let full : G.Walk x₀ y₀ := ((P₀.take i).append Q).append (P₀.drop j)
    have hfull_ge : P₀.length ≤ full.length := by
      rw [hP₀len]; exact dist_le full
    have hfull_len : full.length = i + Q.length + (P₀.length - j) := by
      simp [full, Walk.length_append, Walk.take_length, Walk.drop_length]; omega
    omega
  have hadj_step : ∀ i : ℕ, i < 5 → G.Adj (P₀.getVert i) (P₀.getVert (i + 1)) :=
    fun i hi => P₀.adj_getVert_succ (by omega)
  let e₁ : Sym2 (Fin n) := s(P₀.getVert 0, P₀.getVert 1)
  let e₃ : Sym2 (Fin n) := s(P₀.getVert 2, P₀.getVert 3)
  let e₅ : Sym2 (Fin n) := s(P₀.getVert 4, P₀.getVert 5)
  have he₁_g : edgeGirth G e₁ = 5 := heg e₁ (hadj_step 0 (by decide))
  have he₃_g : edgeGirth G e₃ = 5 := heg e₃ (hadj_step 2 (by decide))
  have he₅_g : edgeGirth G e₅ = 5 := heg e₅ (hadj_step 4 (by decide))
  have he₁_ne : edgeGirth G e₁ ≠ ⊤ := by rw [he₁_g]; decide
  have he₃_ne : edgeGirth G e₃ ≠ ⊤ := by rw [he₃_g]; decide
  have he₅_ne : edgeGirth G e₅ ≠ ⊤ := by rw [he₅_g]; decide
  obtain ⟨u₁, C₁, hC₁, he₁C₁, hlen₁⟩ := exists_isCycle_edgeGirth_eq he₁_ne
  obtain ⟨u₃, C₃, hC₃, he₃C₃, hlen₃⟩ := exists_isCycle_edgeGirth_eq he₃_ne
  obtain ⟨u₅, C₅, hC₅, he₅C₅, hlen₅⟩ := exists_isCycle_edgeGirth_eq he₅_ne
  have hC₁_len : C₁.length = 5 := Nat.cast_injective (he₁_g ▸ hlen₁)
  have hC₃_len : C₃.length = 5 := Nat.cast_injective (he₃_g ▸ hlen₃)
  have hC₅_len : C₅.length = 5 := Nat.cast_injective (he₅_g ▸ hlen₅)
  have hv0_C₁ : P₀.getVert 0 ∈ C₁.support := C₁.fst_mem_support_of_mem_edges he₁C₁
  have hv5_C₅ : P₀.getVert 5 ∈ C₅.support := by
    have he₅' : s(P₀.getVert 5, P₀.getVert 4) ∈ C₅.edges := by
      simpa [e₅, Sym2.eq_swap] using he₅C₅
    exact C₅.fst_mem_support_of_mem_edges he₅'
  have he₃_swap : s(P₀.getVert 3, P₀.getVert 2) ∈ C₃.edges := by
    simpa [e₃, Sym2.eq_swap] using he₃C₃
  have hC₁_dist : ∀ z ∈ C₁.support, G.dist (P₀.getVert 0) z ≤ 2 := fun z hz =>
    dist_five_cycle_support_le_two hC₁ he₁C₁ hlen₁ hC₁_len hv0_C₁ hz
  have hC₅_dist : ∀ z ∈ C₅.support, G.dist z (P₀.getVert 5) ≤ 2 := fun z hz =>
    dist_five_cycle_support_le_two hC₅ he₅C₅ hlen₅ hC₅_len hz hv5_C₅
  have hsupp_disj : ∀ z, z ∈ C₁.support → z ∉ C₅.support := by
    intro z hz1 hz5
    have h05 : G.dist (P₀.getVert 0) (P₀.getVert 5) = 5 := hp_dist (by decide) (by decide)
    obtain ⟨p1, _, hp1⟩ := (hconn.preconnected (P₀.getVert 0) z).exists_path_of_dist
    obtain ⟨p2, _, hp2⟩ := (hconn.preconnected z (P₀.getVert 5)).exists_path_of_dist
    have htri : G.dist (P₀.getVert 0) (P₀.getVert 5) ≤
        G.dist (P₀.getVert 0) z + G.dist z (P₀.getVert 5) := by
      have hlen_app : (p1.append p2).length =
          G.dist (P₀.getVert 0) z + G.dist z (P₀.getVert 5) := by
        rw [Walk.length_append, hp1, hp2]
      exact hlen_app ▸ dist_le (p1.append p2)
    have h1 := hC₁_dist z hz1
    have h2 := hC₅_dist z hz5
    omega
  let E₁ := C₁.edges.toFinset
  let E₃ := C₃.edges.toFinset
  let E₅ := C₅.edges.toFinset
  have hE₁_card : E₁.card = 5 := by
    rw [List.toFinset_card_of_nodup hC₁.edges_nodup, Walk.length_edges, hC₁_len]
  have hE₃_card : E₃.card = 5 := by
    rw [List.toFinset_card_of_nodup hC₃.edges_nodup, Walk.length_edges, hC₃_len]
  have hE₅_card : E₅.card = 5 := by
    rw [List.toFinset_card_of_nodup hC₅.edges_nodup, Walk.length_edges, hC₅_len]
  have hsubG : ∀ {u : Fin n} (C : G.Walk u u), C.edges.toFinset ⊆ G.edgeFinset := by
    intro u C e he
    exact mem_edgeFinset.2 (C.edges_subset_edgeSet (List.mem_toFinset.1 he))
  have hdisj15 : Disjoint E₁ E₅ := by
    rw [Finset.disjoint_left]
    intro e he1 he5
    induction e using Sym2.ind with
    | _ a b =>
      exact hsupp_disj a (C₁.fst_mem_support_of_mem_edges (List.mem_toFinset.1 he1))
        (C₅.fst_mem_support_of_mem_edges (List.mem_toFinset.1 he5))
  have hv3_not_C₁ : P₀.getVert 3 ∉ C₁.support := fun h => by
    have hd := hC₁_dist _ h
    rw [hp_dist (by decide) (by decide)] at hd; omega
  have hv2_not_C₅ : P₀.getVert 2 ∉ C₅.support := fun h => by
    have hd := hC₅_dist _ h
    rw [hp_dist (by decide) (by decide)] at hd; omega
  by_cases hex_inter : ∃ z₁ ∈ C₃.support, z₁ ∈ C₁.support
  · obtain ⟨z₁, hz₁_3, hz₁_1⟩ := hex_inter
    let C' := C₃.rotate z₁ hz₁_3
    have hC' : C'.IsCycle := hC₃.rotate hz₁_3
    have hv3_C' : P₀.getVert 3 ∈ C'.support :=
      C'.fst_mem_support_of_mem_edges ((C₃.rotate_edges z₁ hz₁_3).mem_iff.mpr he₃_swap)
    let A := C'.takeUntil (P₀.getVert 3) hv3_C'
    let B := C'.dropUntil (P₀.getVert 3) hv3_C'
    let S : Set (Fin n) := {w | w ∈ C₁.support}
    obtain ⟨f₁, hf₁A, x₁, hx₁, y₁, hy₁, rfl⟩ :=
      exists_cut_edge_of_walk S A ⟨fun _ => hv3_not_C₁, fun _ => hz₁_1⟩
    obtain ⟨f₂, hf₂B, x₂, hx₂, y₂, hy₂, rfl⟩ :=
      exists_cut_edge_of_walk S B ⟨fun h => absurd h hv3_not_C₁, fun hz => absurd hz₁_1 hz⟩
    have hAB_edges : C'.edges = A.edges ++ B.edges := by
      conv_lhs => rw [← C'.take_spec hv3_C', Walk.edges_append]
    have hnd_AB : (A.edges ++ B.edges).Nodup := hAB_edges ▸ hC'.edges_nodup
    have hf_ne : s(x₁, y₁) ≠ s(x₂, y₂) := fun heq =>
      (List.disjoint_of_nodup_append hnd_AB) hf₁A (heq ▸ hf₂B)
    have hcut_not_15 : ∀ {x y : Fin n}, x ∈ S → y ∉ S → s(x, y) ∉ E₁ ∪ E₅ := by
      intro x y hx hy hmem
      rcases Finset.mem_union.1 hmem with h1 | h5
      · have h1' : s(y, x) ∈ C₁.edges := by simpa [Sym2.eq_swap] using List.mem_toFinset.1 h1
        exact hy (C₁.fst_mem_support_of_mem_edges h1')
      · exact hsupp_disj x hx (C₅.fst_mem_support_of_mem_edges (List.mem_toFinset.1 h5))
    have hf₁G : s(x₁, y₁) ∈ G.edgeFinset :=
      mem_edgeFinset.2 (A.adj_of_mem_edges hf₁A)
    have hf₂G : s(x₂, y₂) ∈ G.edgeFinset :=
      mem_edgeFinset.2 (B.adj_of_mem_edges hf₂B)
    have hsub12 : insert s(x₁, y₁) (insert s(x₂, y₂) (E₁ ∪ E₅)) ⊆ G.edgeFinset :=
      Finset.insert_subset hf₁G (Finset.insert_subset hf₂G
        (Finset.union_subset (hsubG C₁) (hsubG C₅)))
    have hcard12 : (insert s(x₁, y₁) (insert s(x₂, y₂) (E₁ ∪ E₅))).card = 12 := by
      rw [Finset.card_insert_of_notMem (by
          simp [hf_ne, hcut_not_15 hx₁ hy₁]),
        Finset.card_insert_of_notMem (hcut_not_15 hx₂ hy₂),
        Finset.card_union_of_disjoint hdisj15, hE₁_card, hE₅_card]
    have hle := Finset.card_le_card hsub12
    rw [hcard12, hcard] at hle
    omega
  · push Not at hex_inter
    have hdisj13 : Disjoint E₁ E₃ := by
      rw [Finset.disjoint_left]
      intro e he1 he3
      induction e using Sym2.ind with
      | _ a b =>
        exact hex_inter a (C₃.fst_mem_support_of_mem_edges (List.mem_toFinset.1 he3))
          (C₁.fst_mem_support_of_mem_edges (List.mem_toFinset.1 he1))
    have he₃_not_5 : e₃ ∉ C₅.edges := fun h =>
      hv2_not_C₅ (C₅.fst_mem_support_of_mem_edges h)
    have hoverlap : (E₅ ∩ E₃).card ≤ 5 / 2 :=
      card_inter_edges_le_half_of_realizing hC₅ hC₃ hC₅_len hC₃_len he₃C₃ he₃_not_5 he₃_g
    have hinc := Finset.card_union_add_card_inter E₅ E₃
    rw [hE₅_card, hE₃_card] at hinc
    have hdisj1_53 : Disjoint E₁ (E₅ ∪ E₃) := Finset.disjoint_union_right.2 ⟨hdisj15, hdisj13⟩
    have hsub_all : E₁ ∪ (E₅ ∪ E₃) ⊆ G.edgeFinset :=
      Finset.union_subset (hsubG C₁) (Finset.union_subset (hsubG C₅) (hsubG C₃))
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj1_53, hE₁_card, hcard] at hle
    omega

/-- Distance `d(u, w) = d(2, 6) = 3` in `petersenMinusGraph` (`rem:v1`). -/
theorem petersenMinusGraph_dist_two_six : petersenMinusGraph.dist 2 6 = 3 := by
  rw [petersenMinusGraph_dist_eq]; decide

/-- Distance `d(u, v) = d(2, 4) = 3` in `petersenMinusGraph` (`rem:v1`). -/
theorem petersenMinusGraph_dist_two_four : petersenMinusGraph.dist 2 4 = 3 := by
  rw [petersenMinusGraph_dist_eq]; decide

/-- Distance `d(w, v) = d(6, 4) = 3` in `petersenMinusGraph` (`rem:v1`). -/
theorem petersenMinusGraph_dist_six_four : petersenMinusGraph.dist 6 4 = 3 := by
  rw [petersenMinusGraph_dist_eq]; decide

/-- Intermediate graph `R` of `rem:v1`, obtained by attaching a path of `8` edges between
`u = 2` and `w = 6` in `petersenMinusGraph`. -/
def remV1Step1Graph : SimpleGraph (AttachVert (Fin 9) 8) :=
  attachPath petersenMinusGraph 2 6 8

theorem remV1Step1Graph_def : remV1Step1Graph = attachPath petersenMinusGraph 2 6 8 := by rfl

/-- Connectivity of the intermediate realization `remV1Step1Graph` (`rem:v1`). -/
theorem remV1Step1Graph_connected : remV1Step1Graph.Connected :=
  attachPath_connected petersenMinusGraph_connected 2 6 8

/-- `remV1Step1Graph` realizes `S_0 ⊎ (11^(8)) = (5^(11), 11^(8))` (`rem:v1`, `prop:add_path`). -/
theorem edgeGirthSeq_remV1Step1Graph :
    edgeGirthSeq remV1Step1Graph = Multiset.replicate 11 5 + Multiset.replicate 8 11 := by
  have hne : edgeGirthSeq petersenMinusGraph ≠ 0 := by
    rw [edgeGirthSeq_petersenMinusGraph, ← Multiset.card_pos, Multiset.card_replicate]
    decide
  have hmax : maxSeq (edgeGirthSeq petersenMinusGraph) ≤
      (8 + petersenMinusGraph.dist 2 6 : ℕ∞) := by
    rw [edgeGirthSeq_petersenMinusGraph, maxSeq_replicate (by decide),
      petersenMinusGraph_dist_two_six]
    decide
  rw [remV1Step1Graph_def,
    edgeGirthSeq_attachPath petersenMinusGraph_connected hne (by decide) hmax,
    edgeGirthSeq_petersenMinusGraph, petersenMinusGraph_dist_two_six]
  rfl

/-- Middle vertex `p = r_4` (`Sum.inr 3`) of the 8-edge path attached in `remV1Step1Graph`
(`rem:v1`, `fig_counterexample`). -/
def remV1MidVert : AttachVert (Fin 9) 8 := Sum.inr ⟨3, by decide⟩

theorem remV1MidVert_def : remV1MidVert = Sum.inr ⟨3, by decide⟩ := by rfl

/-- In `remV1Step1Graph`, the distance between the middle path vertex `p` and `v = Sum.inl 4` is
`4 + 3 = 7` (`rem:v1`). -/
theorem remV1Step1Graph_dist_p_v : remV1Step1Graph.dist remV1MidVert (Sum.inl 4) = 7 := by
  rw [remV1Step1Graph_def, remV1MidVert_def,
    attachPath_dist_inr_inl petersenMinusGraph_connected 2 6 ⟨3, by decide⟩ 4,
    petersenMinusGraph_dist_two_four, petersenMinusGraph_dist_six_four]
  decide

/-- Lower bound `7 ≤ d*_{(5^(11), 11^(8))}` witnessed by `remV1Step1Graph` (`rem:v1`). -/
theorem seven_le_maxDiam_remV1Step1 :
    7 ≤ maxDiam (Multiset.replicate 11 5 + Multiset.replicate 8 11) := by
  have hd : 7 ≤ remV1Step1Graph.diam :=
    remV1Step1Graph_dist_p_v ▸
      dist_le_diam (connected_iff_ediam_ne_top.mp remV1Step1Graph_connected)
  exact hd.trans (diam_le_maxDiam remV1Step1Graph_connected edgeGirthSeq_remV1Step1Graph)

/-- Realizing graph of `(5^(11), 11^(12))` from `rem:v1` and `fig_counterexample`, obtained from
`remV1Step1Graph` by attaching a path of `4` edges between `p` and `v = Sum.inl 4`. -/
def remV1CounterexampleGraph : SimpleGraph (AttachVert (AttachVert (Fin 9) 8) 4) :=
  attachPath remV1Step1Graph remV1MidVert (Sum.inl 4) 4

theorem remV1CounterexampleGraph_def :
    remV1CounterexampleGraph = attachPath remV1Step1Graph remV1MidVert (Sum.inl 4) 4 := by rfl

/-- Connectivity of `remV1CounterexampleGraph` (`rem:v1`, `fig_counterexample`). -/
theorem remV1CounterexampleGraph_connected : remV1CounterexampleGraph.Connected :=
  attachPath_connected remV1Step1Graph_connected remV1MidVert (Sum.inl 4) 4

/-- `remV1CounterexampleGraph` has edge-girth sequence `(5^(11), 11^(12))` (`rem:v1`,
`fig_counterexample`). -/
theorem edgeGirthSeq_remV1CounterexampleGraph :
    edgeGirthSeq remV1CounterexampleGraph =
      Multiset.replicate 11 5 + Multiset.replicate 12 11 := by
  have hne : edgeGirthSeq remV1Step1Graph ≠ 0 := by
    rw [edgeGirthSeq_remV1Step1Graph, ← Multiset.card_pos, Multiset.card_add,
      Multiset.card_replicate, Multiset.card_replicate]
    decide
  have hmax_eq : maxSeq (edgeGirthSeq remV1Step1Graph) = 11 := by
    rw [edgeGirthSeq_remV1Step1Graph, maxSeq_add, maxSeq_replicate (by decide),
      maxSeq_replicate (by decide)]
    decide
  have hmax : maxSeq (edgeGirthSeq remV1Step1Graph) ≤
      (4 + remV1Step1Graph.dist remV1MidVert (Sum.inl 4) : ℕ∞) := by
    rw [hmax_eq, remV1Step1Graph_dist_p_v]
    decide
  rw [remV1CounterexampleGraph_def,
    edgeGirthSeq_attachPath remV1Step1Graph_connected hne (by decide) hmax,
    edgeGirthSeq_remV1Step1Graph, remV1Step1Graph_dist_p_v]
  have h11 : ((4 + 7 : ℕ) : ℕ∞) = 11 := rfl
  rw [h11, add_assoc, ← Multiset.replicate_add]

/-- Finite realizability of `(5^(11), 11^(12))`, refuting the simplified threshold `13` (`rem:v1`,
`fig_counterexample`). -/
theorem finiteRealizable_five_11_eleven_12 :
    FiniteRealizable (Multiset.replicate 11 5 + Multiset.replicate 12 11) := by
  refine ⟨edgeGirthSeq_remV1CounterexampleGraph ▸
    realizable_of_connected remV1CounterexampleGraph_connected, ?_⟩
  rw [isFiniteAdmissibleSeq_add]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [Multiset.mem_replicate] at hx
    exact ⟨hx.2 ▸ by decide, hx.2 ▸ ENat.natCast_lt_top 5⟩
  · rw [Multiset.mem_replicate] at hx
    exact ⟨hx.2 ▸ by decide, hx.2 ▸ ENat.natCast_lt_top 11⟩

/-- Exact lower threshold `m̲_{(5^(11))}^(11) = 7` (`rem:v1`). -/
theorem lowerMult_replicate_eleven_five :
    lowerMult (Multiset.replicate 11 5) 11 = 7 := by
  rw [lowerMult_def, maxDiam_replicate_eleven_five]
  decide

/-- Exact upper threshold `m̅_{(5^(11))}^(11) = 12` (`rem:v1`). -/
theorem upperMult_replicate_eleven_five :
    upperMult (Multiset.replicate 11 5) 11 = 12 := by
  have hle_pred : lowerMult (Multiset.replicate 11 5) 11 ≤ 11 - 1 := by
    rw [lowerMult_replicate_eleven_five]
    decide
  refine le_antisymm ?_ (add_one_le_upperMult (Multiset.replicate 11 5) 11)
  rw [upperMult_le_iff hle_pred]
  refine ⟨by decide, 8, ?_, ?_⟩
  · rw [Set.mem_Icc, lowerMult_replicate_eleven_five]
    decide
  · have h7 : 7 ≤ maxDiam (Multiset.replicate 11 5 + Multiset.replicate 8 ((11 : ℕ) : ℕ∞)) :=
      seven_le_maxDiam_remV1Step1
    omega

end RemV1

end Papers.arxiv_2607_25629
