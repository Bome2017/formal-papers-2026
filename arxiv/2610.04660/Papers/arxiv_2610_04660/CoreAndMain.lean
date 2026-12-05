module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.AsymmetricGrouping
public import Papers.arxiv_2610_04660.CentralBag
public import Papers.arxiv_2610_04660.CycleBags
public import Papers.arxiv_2610_04660.EarExtension

import Papers.arxiv_2610_04660.CactusRoot
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Oriented Core, Main Upper Bound, and Algorithmic Quantitative Invariants

Formalization of Theorems `thm:core` (`eq:group-root`) and `thm:main` (`eq:main`) together with
the quantitative invariants of Remark `rem:algorithm` from Ai, Feng, Lei, and Ren, *The asymptotic
maximum oriented diameter of graphs* (`arXiv:2610.04660`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04660.exists_oriented_core`: Theorem `thm:core` and `eq:group-root`,
  constructing a `(G.diam / 2)`-step dominating subgraph `K` and a strong orientation `D_K` of
  `K.coe` with root `z` satisfying `D_K.dist x z ≤ 2 * G.radius.toNat`,
  `D_K.dist z x ≤ 4 * G.radius.toNat`, and `D_K.diam ≤ 6 * G.radius.toNat`.
- `Papers.arxiv_2610_04660.main_strong_orientation_bound`: Theorem `thm:main` and `eq:main`,
  extending the oriented core via shortest ears to a strong orientation of `G` satisfying the
  sum, radius--diameter, integer quadratic, and real quadratic upper bounds.
- `Papers.arxiv_2610_04660.nonempty_maxOrientedDiamSet`,
  `Papers.arxiv_2610_04660.bddAbove_maxOrientedDiamSet`,
  `Papers.arxiv_2610_04660.maxOrientedDiam_le_quadratic_nat`,
  `Papers.arxiv_2610_04660.maxOrientedDiam_le_quadratic`: nonemptiness, boundedness above, and
  the extremal upper bound `f(d) ≤ d ^ 2 / 2 + 7 * d` for `d ≥ 1`.
- `Papers.arxiv_2610_04660.indexingTree_algorithmic_counts`: quantitative node, dart, edge, and
  maximum-degree invariants of the indexing tree `calT T` from Remark `rem:algorithm`.

## Source correspondence

- `thm:main` (`eq:main`, `new4__2_.tex:130-143, 490-501`):
  `main_strong_orientation_bound`, `nonempty_maxOrientedDiamSet`, `bddAbove_maxOrientedDiamSet`,
  `maxOrientedDiam_le_quadratic_nat`, `maxOrientedDiam_le_quadratic`.
- `thm:core` (`eq:group-root`, `new4__2_.tex:151-157, 444-486`):
  `exists_oriented_core`.
- `rem:algorithm` (`new4__2_.tex:503-515`):
  `indexingTree_algorithmic_counts`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Finset

section OrientedCore

private lemma fundamentalCycle_length_le_two_mul_radius_add_one
    {V : Type*} {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hT_dist : ∀ a b : V, T.dist a b ≤ 2 * G.radius.toNat)
    {a b : V} (hc : (G.coTree T).Adj a b) :
    (G.fundamentalCycle hTG hT hc).length ≤ 2 * G.radius.toNat + 1 := by
  rw [fundamentalCycle_def, Walk.length_cons, Walk.length_mapLe, hT.uniquePath_length_eq_dist]
  exact Nat.add_le_add_right (hT_dist a b) 1

private lemma cycleBagTree_compl_reachable_tree_compl
    {V : Type*} [Finite V] [Nontrivial V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) [T.LocallyFinite] (t : T.Dart)
    {z : cycleBag hTG hT t} (hz : z.1 = t.fst)
    {x y : ({z}ᶜ : Set (cycleBag hTG hT t))}
    (hxy : ((cycleBagTree hTG hT t).induce ({z}ᶜ : Set (cycleBag hTG hT t))).Reachable x y) :
    (T.induce ({t.fst}ᶜ : Set V)).Reachable
      ⟨x.1.1, fun h ↦ x.2 (Subtype.ext (h.trans hz.symm))⟩
      ⟨y.1.1, fun h ↦ y.2 (Subtype.ext (h.trans hz.symm))⟩ := by
  obtain ⟨p⟩ := hxy
  let ι : (cycleBagTree hTG hT t).induce ({z}ᶜ : Set (cycleBag hTG hT t)) →g
      T.induce ({t.fst}ᶜ : Set V) :=
    { toFun := fun w ↦ ⟨w.1.1, fun h ↦ w.2 (Subtype.ext (h.trans hz.symm))⟩
      map_rel' := fun hadj ↦ (cycleBagTree_adj_iff_tree_adj hTG hT t _ _).mp hadj }
  exact ⟨p.map ι⟩

/-- **Oriented core theorem** (`thm:core`, `eq:group-root`): every finite nontrivial connected
bridgeless graph `G` contains a `(G.diam / 2)`-step dominating subgraph `K` admitting a strong
orientation `D_K` with a root `z ∈ K.verts` such that `D_K.dist x z ≤ 2 * G.radius.toNat`,
`D_K.dist z x ≤ 4 * G.radius.toNat`, and `D_K.diam ≤ 6 * G.radius.toNat`. -/
theorem exists_oriented_core {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbr : G.IsEdgeConnected 2) :
    ∃ (K : G.Subgraph) (D_K : Digraph K.verts),
      K.verts.Nonempty ∧
      G.IsStepDominatingSet (G.diam / 2) K.verts ∧
      D_K.IsOrientationOf K.coe ∧
      D_K.IsStronglyConnected ∧
      (∃ z : K.verts,
        (∀ x : K.verts, D_K.dist x z ≤ 2 * G.radius.toNat) ∧
        (∀ x : K.verts, D_K.dist z x ≤ 4 * G.radius.toNat)) ∧
      D_K.diam ≤ 6 * G.radius.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hTG, hT, hT_dist⟩ := exists_bfs_spanningTree_center hconn
  let L : ℕ := 2 * G.radius.toNat + 1
  have hcyc_len : ∀ {a b : V} (hc : (G.coTree T).Adj a b),
      (G.fundamentalCycle hTG hT hc).length ≤ L :=
    fun hc ↦ fundamentalCycle_length_le_two_mul_radius_add_one hTG hT hT_dist hc
  obtain ⟨t, ht_dom⟩ := exists_central_bag hconn (cycleBag_isTreeDecomposition hTG hT hbr)
  let H_t := cycleBagSubgraph hTG hT t
  let T_t := cycleBagTree hTG hT t
  let z : cycleBag hTG hT t := ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩
  let _ : Nontrivial H_t.verts := cycleBagSubgraph_nontrivial hTG hT hbr t
  obtain ⟨f, hf⟩ := exists_three_coloring_compl_tree
    (calT_isTree hT) (calT_natCard_neighborSet_le_three t)
  let lam : ({z}ᶜ : Set (cycleBag hTG hT t)) → Fin 3 := fun x ↦
    f (((calT T).induce ({t}ᶜ : Set T.Dart)).connectedComponentMk
      ⟨repDart hT x.1.1, repDart_ne_of_fst_ne hT fun h ↦ x.2 (Subtype.ext h)⟩)
  have hlam_comp : ∀ x y : ({z}ᶜ : Set (cycleBag hTG hT t)),
      (T_t.induce ({z}ᶜ : Set (cycleBag hTG hT t))).Reachable x y → lam x = lam y := by
    intro x y hxy
    have hTreach := cycleBagTree_compl_reachable_tree_compl hTG hT t rfl hxy
    have hCreach := reachable_induce_compl_repDart_of_reachable hT
      (fun h ↦ x.2 (Subtype.ext h)) (fun h ↦ y.2 (Subtype.ext h)) hTreach
    exact congrArg f (ConnectedComponent.sound hCreach)
  have hlam_chord : ∀ {a b : cycleBag hTG hT t} (ha : a ≠ z) (hb : b ≠ z),
      (H_t.coe.coTree T_t).Adj a b → lam ⟨a, ha⟩ ≠ lam ⟨b, hb⟩ := by
    intro a b ha hb hc hEq
    have ht_mem := (mem_uniquePath_of_coTree_cycleBagTree_adj hTG hT t hc).2
    have hnot := not_reachable_induce_compl_of_mem_uniquePath hT
      (fun h ↦ ha (Subtype.ext h)) (fun h ↦ hb (Subtype.ext h)) ht_mem
    exact hnot (ConnectedComponent.exact (hf hEq))
  obtain ⟨K₀, D_K₀, hK₀_le, hDK₀_or, hDK₀_sc, hdist_xz, hdist_zx, hdiam⟩ :=
    asymmetric_grouping
      (cycleBagSubgraph_connected hTG hT t)
      (cycleBagSubgraph_isEdgeConnected_two hTG hT t)
      (cycleBagTree_le hTG hT t)
      (cycleBagTree_isTree hTG hT t)
      z L
      (fun hc ↦ (cycleBagSubgraph_fundamentalCycle_mem_root_and_length_le hTG hT t hc).1)
      (fun hc ↦ cycleBagSubgraph_fundamentalCycle_length_le hTG hT t hcyc_len hc)
      lam hlam_comp hlam_chord
  let K : G.Subgraph :=
    { verts := cycleBag hTG hT t
      Adj := fun u v ↦
        ∃ (hu : u ∈ cycleBag hTG hT t) (hv : v ∈ cycleBag hTG hT t), K₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨hu, hv, huv⟩ ↦ H_t.adj_sub (hK₀_le huv)
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩⟩ }
  have hKcoe : K.coe = K₀ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    change (∃ hu' hv', K₀.Adj ⟨u, hu'⟩ ⟨v, hv'⟩) ↔ K₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩
  refine ⟨K, D_K₀, ⟨t.fst, fst_mem_cycleBagSubgraph hTG hT t⟩, ht_dom, hKcoe ▸ hDK₀_or,
    hDK₀_sc, ⟨z, ?_, ?_⟩, ?_⟩
  · intro x
    exact (hdist_xz x).trans (Nat.le_of_eq (by omega))
  · intro x
    exact (hdist_zx x).trans (Nat.le_of_eq (by omega))
  · exact hdiam.trans (Nat.le_of_eq (by omega))

end OrientedCore

section MainTheorem

/-- **Main oriented-diameter upper bound** (`thm:main`, `eq:main`): every finite connected
bridgeless graph `G` with `G.diam ≥ 1` admits a strong orientation `D` satisfying
`D.diam ≤ 6 * G.radius.toNat + 2 * ∑ i ∈ Icc 1 (G.diam / 2), min (2 * i) (etaParam G - 1)`,
`D.diam ≤ 2 * (G.diam / 2) * (G.diam / 2 + 1) + 6 * G.radius.toNat`,
`2 * D.diam ≤ G.diam ^ 2 + 14 * G.diam`, and
`(D.diam : ℝ) ≤ (G.diam : ℝ) ^ 2 / 2 + 7 * (G.diam : ℝ)`. -/
theorem main_strong_orientation_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbr : G.IsEdgeConnected 2) (hd : 1 ≤ G.diam) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.diam ≤ 6 * G.radius.toNat +
        2 * ∑ i ∈ Finset.Icc 1 (G.diam / 2), min (2 * i) (etaParam G - 1) ∧
      D.diam ≤ 2 * (G.diam / 2) * (G.diam / 2 + 1) + 6 * G.radius.toNat ∧
      2 * D.diam ≤ G.diam ^ 2 + 14 * G.diam ∧
      (D.diam : ℝ) ≤ (G.diam : ℝ) ^ 2 / 2 + 7 * (G.diam : ℝ) := by
  have hnt : Nontrivial V := by
    by_contra hnot
    have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have hed : G.ediam = 0 := G.ediam_eq_zero_of_subsingleton
    have hdiam0 : G.diam = 0 := by rw [diam, hed]; rfl
    omega
  obtain ⟨K, D_K, _, hK_dom, hDK_or, hDK_sc, _, hDK_diam⟩ :=
    exists_oriented_core hconn hbr
  obtain ⟨D, hD_or, hD_sc, _, hD_sum, hD_quad⟩ :=
    ear_extension hbr (G.diam / 2) hK_dom hDK_or hDK_sc
  have hsum : D.diam ≤ 6 * G.radius.toNat +
      2 * ∑ i ∈ Finset.Icc 1 (G.diam / 2), min (2 * i) (etaParam G - 1) := by
    omega
  have hquad : D.diam ≤ 2 * (G.diam / 2) * (G.diam / 2 + 1) + 6 * G.radius.toNat := by
    omega
  have hnat : 2 * D.diam ≤ G.diam ^ 2 + 14 * G.diam := by
    calc 2 * D.diam
        ≤ 2 * (2 * (G.diam / 2) * (G.diam / 2 + 1) + 6 * G.radius.toNat) :=
          Nat.mul_le_mul_left 2 hquad
      _ ≤ G.diam ^ 2 + 14 * G.diam := upper_bound_quadratic_arith (radius_toNat_le_diam hconn)
  have hreal : (D.diam : ℝ) ≤ (G.diam : ℝ) ^ 2 / 2 + 7 * (G.diam : ℝ) := by
    have hcast : (D.diam : ℝ) ≤
        ((2 * (G.diam / 2) * (G.diam / 2 + 1) + 6 * G.radius.toNat : ℕ) : ℝ) := by
      exact_mod_cast hquad
    exact hcast.trans (upper_bound_quadratic_real (radius_toNat_le_diam hconn))
  exact ⟨D, hD_or, hD_sc, hsum, hquad, hnat, hreal⟩

end MainTheorem

section ExtremalBounds

private lemma cycleGraph_isOrientationOf_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    let D : Digraph (Fin m) := ⟨fun i j ↦ j = i + 1⟩
    D.IsOrientationOf (cycleGraph m) := by
  let D : Digraph (Fin m) := ⟨fun i j ↦ j = i + 1⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    intro hj hi
    have h2 : (1 : Fin m) + 1 = 0 := by
      have h : i + ((1 : Fin m) + 1) = i + 0 := by
        rw [← add_assoc, ← hj, ← hi, add_zero]
      exact add_left_cancel h
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Fin.val_zero,
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · ext i j
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    constructor
    · rintro (hj | hi)
      · rw [hj]
        exact TauCeti.cycleGraph_adj_add_one hm i
      · rw [hi]
        exact (TauCeti.cycleGraph_adj_add_one hm j).symm
    · intro hij
      exact TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij

/-- For every `d ≥ 1`, `maxOrientedDiamSet d` is nonempty, witnessed by
`cycleGraph (2 * d + 1)`. -/
theorem nonempty_maxOrientedDiamSet {d : ℕ} (hd : 1 ≤ d) :
    (maxOrientedDiamSet d).Nonempty := by
  let m : ℕ := 2 * d + 1
  have hm : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let G : SimpleGraph (Fin m) := cycleGraph m
  let D : Digraph (Fin m) := ⟨fun i j ↦ j = i + 1⟩
  have hor : D.IsOrientationOf G := cycleGraph_isOrientationOf_succ hm
  have hsc : D.IsStronglyConnected :=
    (cycleGraph_dist_eq_of_forall_adj_add_one hor (fun _ ↦ rfl)).1
  have hbr : G.IsEdgeConnected 2 := hor.isEdgeConnected_two hsc
  have hconn : G.Connected := connected_cycleGraph (by omega)
  have hdiam : G.diam = d := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    rw [hconn.diam_eq_sSup_range_toNat_eccent]
    have hfun : (fun u : Fin m ↦ (G.eccent u).toNat) = fun _ ↦ d := by
      ext u
      rw [eccent_cycleGraph u, ENat.toNat_natCast]
      omega
    rw [hfun, Set.range_const, csSup_singleton]
  exact ⟨G.orientedDiam, mem_maxOrientedDiamSet_iff.mpr ⟨m, G, hconn, hbr, hdiam, rfl⟩⟩

private lemma maxOrientedDiamSet_le_half_quadratic {d : ℕ} (hd : 1 ≤ d) :
    ∀ k ∈ maxOrientedDiamSet d, k ≤ (d ^ 2 + 14 * d) / 2 := by
  intro k hk
  obtain ⟨n, G, hconn, hbr, hdiam, rfl⟩ := mem_maxOrientedDiamSet_iff.mp hk
  obtain ⟨D, hor, hsc, _, _, hnat, _⟩ := main_strong_orientation_bound hconn hbr (by omega)
  have hle : G.orientedDiam ≤ D.diam := hbr.orientedDiam_le_diam_of_isOrientationOf hor hsc
  rw [hdiam] at hnat
  omega

/-- For every `d ≥ 1`, `maxOrientedDiamSet d` is bounded above. -/
theorem bddAbove_maxOrientedDiamSet {d : ℕ} (hd : 1 ≤ d) :
    BddAbove (maxOrientedDiamSet d) :=
  ⟨(d ^ 2 + 14 * d) / 2, fun k hk ↦ maxOrientedDiamSet_le_half_quadratic hd k hk⟩

/-- Extremal integer upper bound (`thm:main`): `2 * maxOrientedDiam d ≤ d ^ 2 + 14 * d` for
`d ≥ 1`. -/
theorem maxOrientedDiam_le_quadratic_nat {d : ℕ} (hd : 1 ≤ d) :
    2 * maxOrientedDiam d ≤ d ^ 2 + 14 * d := by
  have hle : maxOrientedDiam d ≤ (d ^ 2 + 14 * d) / 2 :=
    maxOrientedDiam_le_of_forall (nonempty_maxOrientedDiamSet hd)
      fun _ G hconn hbr hdiam ↦
        maxOrientedDiamSet_le_half_quadratic hd G.orientedDiam
          (mem_maxOrientedDiamSet_iff.mpr ⟨_, G, hconn, hbr, hdiam, rfl⟩)
  omega

/-- Extremal real upper bound (`thm:main`): `f(d) ≤ d ^ 2 / 2 + 7 * d` for `d ≥ 1`. -/
theorem maxOrientedDiam_le_quadratic {d : ℕ} (hd : 1 ≤ d) :
    (maxOrientedDiam d : ℝ) ≤ (d : ℝ) ^ 2 / 2 + 7 * (d : ℝ) := by
  have hcast : ((2 * maxOrientedDiam d : ℕ) : ℝ) ≤ ((d ^ 2 + 14 * d : ℕ) : ℝ) := by
    exact_mod_cast maxOrientedDiam_le_quadratic_nat hd
  push_cast at hcast
  linarith

end ExtremalBounds

section AlgorithmicCounts

/-- Quantitative invariants of Remark `rem:algorithm`: for any tree `T` on a finite nontrivial
vertex type `V`, the degree sum and dart count both equal `2 * |V| - 2`, the indexing tree
`calT T` has `2 * |V| - 3` edges, and every node of `calT T` has degree at most `3`. -/
theorem indexingTree_algorithmic_counts {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj]
    [Fintype (calT T).edgeSet] :
    (∑ x : V, T.degree x = 2 * Fintype.card V - 2) ∧
    Fintype.card T.Dart = 2 * Fintype.card V - 2 ∧
    (calT T).edgeFinset.card = 2 * Fintype.card V - 3 ∧
    (∀ d : T.Dart, (calT T).degree d ≤ 3) := by
  refine ⟨sum_degrees_tree_eq hT, card_dart_eq hT, calT_edgeFinset_card hT, fun d ↦ ?_⟩
  exact calT_degree_le_three d

end AlgorithmicCounts

end Papers.arxiv_2610_04660

end
