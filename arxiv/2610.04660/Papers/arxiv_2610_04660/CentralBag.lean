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

public import Papers.arxiv_2610_04660.Defs
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Central Bags, BFS Spanning Trees, and Tree-Complement Labelings

Formalization of the central-bag lemma (`lem:central`) and the BFS spanning-tree and
three-coloring structural helpers used in the construction of the oriented core (`thm:core`) for
Ai, Feng, Lei, and Ren, *The asymptotic maximum oriented diameter of graphs* (`arXiv:2610.04660`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04660.exists_central_bag`: every tree decomposition of a finite connected
  graph `X` admits a bag that `(X.diam / 2)`-step dominates `X`.
- `Papers.arxiv_2610_04660.exists_bfs_spanningTree`: every finite connected graph `G` admits a
  BFS spanning tree rooted at any vertex `c`, preserving distances from `c`.
- `Papers.arxiv_2610_04660.exists_bfs_spanningTree_center`: choosing a center vertex `c`
  yields a spanning tree of diameter at most `2 * G.radius.toNat`.
- `Papers.arxiv_2610_04660.exists_three_coloring_compl_tree`: deleting a vertex of degree at
  most `3` from a tree leaves at most `3` connected components, admitting an injective `Fin 3`
  labeling.
- `Papers.arxiv_2610_04660.exists_vertex_labeling_compl_tree`: vertex `Fin 3` labeling on
  `({t}ᶜ : Set I)` taking distinct values on distinct connected components of `T - t`.

## Source correspondence

- `lem:central` (`new4__2_.tex:287-310`): `exists_central_bag`.
- `thm:core` (`new4__2_.tex:446-464`): `exists_bfs_spanningTree`,
  `exists_bfs_spanningTree_center`, `exists_three_coloring_compl_tree`, and
  `exists_vertex_labeling_compl_tree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph

section CentralBag

private lemma connected_induce_metricBall {V : Type*} (X : SimpleGraph V) (x : V) (R : ℕ) :
    (X.induce (X.metricBall x R)).Connected := by
  classical
  have hx : x ∈ X.metricBall x R := X.self_mem_metricBall x R
  have hreach : ∀ y : X.metricBall x R, (X.induce (X.metricBall x R)).Reachable ⟨x, hx⟩ y := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hy
    have hsub : ∀ z ∈ p.support, z ∈ X.metricBall x R := by
      intro z hz
      have hlen_eq : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
        have hspec := congrArg Walk.length (p.take_spec hz)
        rwa [Walk.length_append] at hspec
      exact mem_metricBall_iff_exists_walk.mpr ⟨p.takeUntil z hz, by omega⟩
    exact ⟨p.induce (X.metricBall x R) hsub⟩
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨x, hx⟩⟩⟩

/-- Every tree decomposition of a finite connected graph `X` has a bag `B t` that
`(X.diam / 2)`-step dominates `X`. -/
theorem exists_central_bag {V I : Type*} [Finite V] {X : SimpleGraph V}
    (hX : X.Connected) {T : SimpleGraph I} {B : I → Set V}
    (hTB : X.IsTreeDecomposition T B) :
    ∃ t : I, X.IsStepDominatingSet (X.diam / 2) (B t) := by
  let R : ℕ := X.diam / 2
  let A : V → Set V := fun x ↦ X.metricBall x R
  let F : V → Set I := fun x ↦ bagFiber B (A x)
  have hF_pre : ∀ x : V, (T.induce (F x)).Preconnected := fun x ↦
    (hTB.connected_bagFiber (connected_induce_metricBall X x R)).preconnected
  have hF_inter : ∀ x y : V, (F x ∩ F y).Nonempty := by
    intro x y
    refine hTB.bagFiber_inter_nonempty ?_
    obtain ⟨p, hp⟩ := hX.exists_walk_length_eq_dist x y
    have : Nonempty V := hX.nonempty
    have hed : X.ediam ≠ ⊤ := X.connected_iff_ediam_ne_top.mp hX
    have hp_diam : p.length ≤ X.diam := hp.symm ▸ X.dist_le_diam hed
    have hdiam_le : X.diam ≤ 2 * R + 1 := by omega
    rcases le_or_gt p.length R with hpR | hRp
    · refine Or.inl ⟨y, ?_, X.self_mem_metricBall y R⟩
      exact mem_metricBall_iff_exists_walk.mpr ⟨p, hpR⟩
    · refine Or.inr ⟨p.getVert R, ?_, p.getVert (R + 1), ?_, p.adj_getVert_succ hRp⟩
      · refine mem_metricBall_iff_exists_walk.mpr ⟨p.take R, ?_⟩
        rw [Walk.take_length]
        exact min_le_left _ _
      · refine mem_metricBall_iff_exists_walk.mpr ⟨(p.drop (R + 1)).reverse, ?_⟩
        rw [Walk.length_reverse, Walk.drop_length]
        omega
  obtain ⟨t, ht⟩ := hTB.isTree.iInter_nonempty_of_preconnected hF_pre hF_inter
  refine ⟨t, isStepDominatingSet_iff.mpr fun x ↦ ?_⟩
  obtain ⟨y, hyB, hyA⟩ := mem_bagFiber_iff.mp (Set.mem_iInter.mp ht x)
  exact (edistToSet_le_of_mem hyB).trans (mem_metricBall_iff.mp hyA)

end CentralBag

section BFSSpanningTree

/-- Every finite connected graph `G` admits a BFS spanning tree `T ≤ G` rooted at `c` that
preserves all distances from `c`. -/
theorem exists_bfs_spanningTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (c : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.dist c v = G.dist c v := by
  classical
  have hpar_ex : ∀ v : V, v ≠ c → ∃ u : V, G.Adj u v ∧ G.dist c u + 1 = G.dist c v := by
    intro v hv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c v
    have hpos : 0 < G.dist c v := hconn.pos_dist_of_ne hv.symm
    have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (hp.symm ▸ hpos)
    refine ⟨p.penultimate, p.adj_penultimate hnp, ?_⟩
    have hdl : p.dropLast.length + 1 = p.length := by
      have := Walk.length_dropLast p
      omega
    have hle1 : G.dist c p.penultimate + 1 ≤ G.dist c v := by
      have h1 : G.dist c p.penultimate ≤ p.dropLast.length := G.dist_le p.dropLast
      omega
    have hle2 : G.dist c v ≤ G.dist c p.penultimate + 1 := by
      calc G.dist c v ≤ G.dist c p.penultimate + G.dist p.penultimate v := hconn.dist_triangle
        _ = G.dist c p.penultimate + 1 := by rw [dist_eq_one_iff_adj.mpr (p.adj_penultimate hnp)]
    exact le_antisymm hle1 hle2
  let par : V → V := fun v ↦ if hv : v = c then c else Classical.choose (hpar_ex v hv)
  have hadj_par : ∀ v : V, v ≠ c → G.Adj (par v) v := fun v hv ↦ by
    dsimp only [par]
    split_ifs with h
    · exact absurd h hv
    · exact (Classical.choose_spec (hpar_ex v hv)).1
  have hdist_par : ∀ v : V, v ≠ c → G.dist c (par v) + 1 = G.dist c v := fun v hv ↦ by
    dsimp only [par]
    split_ifs with h
    · exact absurd h hv
    · exact (Classical.choose_spec (hpar_ex v hv)).2
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (v ≠ c ∧ u = par v) ∨ (u ≠ c ∧ v = par u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
        · exact (hadj_par u hu).ne heq.symm
        · exact (hadj_par u hu).ne heq.symm⟩ }
  have hTG : T ≤ G := fun u v huv ↦ by
    rcases huv with ⟨hv, rfl⟩ | ⟨hu, rfl⟩
    · exact hadj_par v hv
    · exact (hadj_par u hu).symm
  have hwalk : ∀ k : ℕ, ∀ v : V, G.dist c v = k → ∃ p : T.Walk c v, p.length = G.dist c v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvc : v = c := (hconn.dist_eq_zero_iff.mp hv).symm
      subst hvc
      exact ⟨.nil, by simp⟩
    | succ k ih =>
      intro v hv
      have hvc : v ≠ c := fun h ↦ by subst h; simp at hv
      have hpk : G.dist c (par v) = k := by
        have := hdist_par v hvc
        omega
      obtain ⟨p, hp⟩ := ih (par v) hpk
      have hadjT : T.Adj (par v) v := Or.inl ⟨hvc, rfl⟩
      exact ⟨p.concat hadjT, by rw [Walk.length_concat, hp, hdist_par v hvc]⟩
  have hTconn : T.Connected := by
    refine (connected_iff T).mpr ⟨fun u v ↦ ?_, ⟨c⟩⟩
    obtain ⟨pu, _⟩ := hwalk (G.dist c u) u rfl
    obtain ⟨pv, _⟩ := hwalk (G.dist c v) v rfl
    exact pu.reachable.symm.trans pv.reachable
  have hdist_eq : ∀ v : V, T.dist c v = G.dist c v := fun v ↦ by
    obtain ⟨p, hp⟩ := hwalk (G.dist c v) v rfl
    exact le_antisymm ((T.dist_le p).trans_eq hp) ((hTconn c v).dist_anti hTG)
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  have hcard_edges : T.edgeFinset.card + 1 = Fintype.card V := by
    have : Nonempty V := ⟨c⟩
    have hcompl : (Finset.univ.erase c).card + 1 = Fintype.card V := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      exact Nat.sub_add_cancel Fintype.card_pos
    rw [← hcompl]
    congr 1
    refine Eq.symm <| Finset.card_bij (fun v _ ↦ s(par v, v)) ?_ ?_ ?_
    · intro v hv
      have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
      exact T.mem_edgeFinset.mpr (Or.inl ⟨hvc, rfl⟩)
    · intro u hu v hv huv
      have huc : u ≠ c := (Finset.mem_erase.mp hu).1
      have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
      rcases Sym2.eq_iff.mp huv with ⟨_, hEq⟩ | ⟨hpu, hpv⟩
      · exact hEq
      · have h1 := hdist_par u huc
        have h2 := hdist_par v hvc
        rw [hpu] at h1
        rw [← hpv] at h2
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadjT : T.Adj u v := T.mem_edgeFinset.mp he
        rcases hadjT with ⟨hvc, rfl⟩ | ⟨huc, rfl⟩
        · exact ⟨v, Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩, rfl⟩
        · exact ⟨u, Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩, Sym2.eq_swap⟩
  have hcard : Nat.card T.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    exact hcard_edges
  exact ⟨T, hTG, isTree_iff_connected_and_card.mpr ⟨hTconn, hcard⟩, hdist_eq⟩

/-- Choosing a center vertex `c` of a finite connected graph `G` yields a BFS spanning tree
`T ≤ G` whose pairwise distances are bounded by `2 * G.radius.toNat`. -/
theorem exists_bfs_spanningTree_center {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ T : SimpleGraph V,
      T ≤ G ∧ T.IsTree ∧ (∀ a b : V, T.dist a b ≤ 2 * G.radius.toNat) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  obtain ⟨T, hTG, hT, hdist⟩ := exists_bfs_spanningTree hconn c
  refine ⟨T, hTG, hT, fun a b ↦ ?_⟩
  have ha : G.dist c a ≤ G.radius.toNat := by
    have := hconn.dist_le_toNat_eccent c a
    rwa [hc] at this
  have hb : G.dist c b ≤ G.radius.toNat := by
    have := hconn.dist_le_toNat_eccent c b
    rwa [hc] at this
  calc T.dist a b
      ≤ T.dist a c + T.dist c b := hT.connected.dist_triangle
    _ = T.dist c a + T.dist c b := by rw [dist_comm]
    _ = G.dist c a + G.dist c b := by rw [hdist a, hdist b]
    _ ≤ G.radius.toNat + G.radius.toNat := Nat.add_le_add ha hb
    _ = 2 * G.radius.toNat := (two_mul _).symm

end BFSSpanningTree

section TreeComplementLabeling

/-- Deleting a vertex `t` of degree at most `3` from a tree `T` leaves at most `3` connected
components, which therefore admit an injective labeling into `Fin 3`. -/
theorem exists_three_coloring_compl_tree {I : Type*} {T : SimpleGraph I} {t : I}
    (hT : T.IsTree) [Finite (T.neighborSet t)] (hdeg : Nat.card (T.neighborSet t) ≤ 3) :
    ∃ f : (T.induce ({t}ᶜ : Set I)).ConnectedComponent → Fin 3, Function.Injective f := by
  let _ : Fintype (T.neighborSet t) := Fintype.ofFinite _
  have hcard : Fintype.card (T.neighborSet t) ≤ 3 := by
    rwa [← Nat.card_eq_fintype_card]
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT t
  let g := e.symm.trans (Fintype.equivFin (T.neighborSet t))
  refine ⟨fun C ↦ Fin.castLE hcard (g C), ?_⟩
  exact (Fin.castLE_injective hcard).comp g.injective

/-- Vertex 3-labeling on `{t}ᶜ` assigning distinct `Fin 3` labels to vertices in distinct
connected components of `T.induce ({t}ᶜ : Set I)`. -/
theorem exists_vertex_labeling_compl_tree {I : Type*} {T : SimpleGraph I} {t : I}
    (hT : T.IsTree) [Finite (T.neighborSet t)] (hdeg : Nat.card (T.neighborSet t) ≤ 3) :
    ∃ g : ({t}ᶜ : Set I) → Fin 3,
      ∀ x y : ({t}ᶜ : Set I),
        ¬ (T.induce ({t}ᶜ : Set I)).Reachable x y → g x ≠ g y := by
  obtain ⟨f, hf⟩ := exists_three_coloring_compl_tree hT hdeg
  refine ⟨fun x ↦ f ((T.induce ({t}ᶜ : Set I)).connectedComponentMk x), fun x y hnr hEq ↦ ?_⟩
  exact hnr (ConnectedComponent.exact (hf hEq))

end TreeComplementLabeling

end Papers.arxiv_2610_04660

end
