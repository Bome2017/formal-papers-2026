module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.MerrisFengYu
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Papers.arxiv_2601_17726.Defs

/-!
# Section 1 Subgraph Helpers and Zhai–Xue–Lou (2020) Size Bound

Formalizes the shared subgraph/degree/star-isomorphism helpers and Theorem 1.3
of Section 1 of Wei, Lou, and He (`arXiv:2601.17726v1`) inside
`Papers.arxiv_2601_17726`:

1. **Subgraph, component, and star-isomorphism helpers**: positive-edge nonemptiness, hereditary
   subgraph freeness (`free_induce`), edge-count monotonicity (`card_edgeFinset_induce_le`),
   component degrees (`degree_induce_connectedComponent`), star-edge embedding
   (`starEdges_subset_and_card`), vertex-neighborhood partitioning
   (`partition_insert_neighborFinset`), and characterization of graphs attaining maximum degree
   `m` (`iso_starGraph_of_degree_eq_card_edgeFinset`).
2. **Zhai–Xue–Lou (2020) signless Laplacian size bound** (`thm_zhai`): every isolated-free finite
   simple graph of size $m \ge 4$ satisfies $q(G) \le m + 1$, with equality if and only if
   $G \cong K_{1, m}$.

## Main declarations

- `Papers.arxiv_2601_17726.nonempty_of_card_edgeFinset_pos`,
  `Papers.arxiv_2601_17726.free_induce`,
  `Papers.arxiv_2601_17726.card_edgeFinset_induce_le`,
  `Papers.arxiv_2601_17726.degree_induce_connectedComponent`,
  `Papers.arxiv_2601_17726.starEdges_subset_and_card`,
  `Papers.arxiv_2601_17726.partition_insert_neighborFinset`,
  `Papers.arxiv_2601_17726.iso_starGraph_of_degree_eq_card_edgeFinset`.
- `Papers.arxiv_2601_17726.thm_zhai`.

## Source correspondence

Corresponds to Section 1 (`\label{se-1}`, Theorem `\label{thm:zhai}`, lines 114–116) of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Component, Degree, Edge-Counting, and Star-Isomorphism Helpers -/

section Helpers

/-- Any finite simple graph with at least one edge has a nonempty vertex type. -/
theorem nonempty_of_card_edgeFinset_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpos : 0 < G.edgeFinset.card) : Nonempty V := by
  obtain ⟨e, _⟩ := Finset.card_pos.mp hpos; induction e using Sym2.ind with | _ a _ => exact ⟨a⟩

/-- Hereditary `F`-freeness on induced subgraphs `G.induce S`. -/
theorem free_induce {V W : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (hfree : F.Free G) (S : Set V) : F.Free (G.induce S) :=
  fun h ↦ hfree (h.trans (Embedding.induce S).isContained)

/-- The induced subgraph `G.induce S` has at most as many edges as `G`. -/
theorem card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_le_of_embedding (Embedding.induce S).mapEdgeSet

/-- The degree of a vertex `u` in an induced connected component `G.induce C.supp` equals its
degree in `G`. -/
theorem degree_induce_connectedComponent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [Fintype C.supp]
    [DecidableRel (G.induce C.supp).Adj] (u : C.supp) :
    (G.induce C.supp).degree u = G.degree u.1 := by
  rw [← (G.induce C.supp).card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩,
      invFun := fun w ↦ ⟨⟨w.1, C.mem_supp_of_adj_mem_supp u.2 w.2⟩, w.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma mem_edgeMap_induce_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    [DecidableRel (G.induce S).Adj] :
    let E_S := (G.induce S).edgeFinset.map (Function.Embedding.subtype (· ∈ S)).sym2Map
    E_S ⊆ G.edgeFinset ∧ ∀ x y : V, s(x, y) ∈ E_S → x ∈ S ∧ y ∈ S := by
  refine ⟨fun e he ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with | _ a b =>
    exact G.mem_edgeFinset.mpr ((G.induce S).mem_edgeFinset.mp he')
  · obtain ⟨e', _, heq⟩ := Finset.mem_map.mp hxy
    induction e' using Sym2.ind with | _ a b =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.coe_subtype,
      Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨a.2, b.2⟩; exact ⟨b.2, a.2⟩]

private lemma supp_eq_univ_of_isIsolatedFree_of_card_edgeFinset_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hiso : IsIsolatedFree G)
    (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj]
    (hcard : (G.induce C.supp).edgeFinset.card = G.edgeFinset.card) : C.supp = Set.univ := by
  let E := (G.induce C.supp).edgeFinset.map (Function.Embedding.subtype (· ∈ C.supp)).sym2Map
  have ⟨hE_sub, hE_end⟩ := mem_edgeMap_induce_subset G C.supp
  have hE_eq : E = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hE_sub (by rw [Finset.card_map, hcard])
  rw [Set.eq_univ_iff_forall]; intro w
  obtain ⟨v, hwv⟩ := (G.degree_pos_iff_exists_adj w).mp (hiso.degree_pos w)
  have hmem : s(w, v) ∈ E := by
    dsimp only [E] at hE_eq ⊢; rw [hE_eq]; exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hwv)
  exact (hE_end w v hmem).1

private lemma iso_induce_univ {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : S = Set.univ) : Nonempty (G ≃g G.induce S) :=
  ⟨{ toFun := fun v ↦ ⟨v, hS ▸ Set.mem_univ v⟩, invFun := Subtype.val,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }⟩

/-- The finset of edges incident to `u₀` in `G` is a subset of `G.edgeFinset` of cardinality
`G.degree u₀`. -/
theorem starEdges_subset_and_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V) :
    let E_star := (G.neighborFinset u₀).image (fun u ↦ s(u₀, u))
    E_star ⊆ G.edgeFinset ∧ E_star.card = G.degree u₀ := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset u₀ u).mp hu)
  · rw [Finset.card_image_of_injOn (fun _ _ u₂ hu₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h fun h0 ↦ G.notMem_neighborFinset_self u₀ (h0 ▸ hu₂))]
    exact G.card_neighborFinset_eq_degree u₀

/-- Disjoint partition of `Finset.univ` around `uStar` into `{uStar}`, `A = G.neighborFinset uStar`,
and `B = Finset.univ \ insert uStar A`. -/
theorem partition_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V) :
    let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
    uStar ∉ A ∧ Disjoint A B ∧ insert uStar (A ∪ B) = Finset.univ := by
  refine ⟨G.notMem_neighborFinset_self uStar,
    Finset.disjoint_left.mpr fun v hv hB ↦ (Finset.mem_sdiff.mp hB).2 (Finset.mem_insert_of_mem hv),
    Finset.ext fun v ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
    true_and, iff_true]; tauto

private lemma two_mul_card_edgeFinset_neighborFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * (G.induce (G.neighborFinset v : Set V)).edgeFinset.card ≤
      G.degree v * (G.degree v - 1) := by
  let H := G.induce (G.neighborFinset v : Set V)
  have hcardN : Fintype.card (G.neighborFinset v : Set V) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]; exact Fintype.card_coe (G.neighborFinset v)
  rw [← H.sum_degrees_eq_twice_card_edges]
  calc ∑ u : (G.neighborFinset v : Set V), H.degree u
      ≤ ∑ _u : (G.neighborFinset v : Set V), (G.degree v - 1) := Finset.sum_le_sum fun u _ ↦ by
        have hlt := H.degree_lt_card_verts u; rw [hcardN] at hlt; omega
    _ = G.degree v * (G.degree v - 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcardN, smul_eq_mul]

private lemma card_edgeFinset_neighborFinset_add_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce (G.neighborFinset v : Set V)).edgeFinset.card + G.degree v ≤ G.edgeFinset.card := by
  classical
  let N := G.neighborFinset v; let E_v : Finset (Sym2 V) := N.image (fun u ↦ s(v, u))
  let E_N := (G.induce (N : Set V)).edgeFinset.map
    (Function.Embedding.subtype (· ∈ (N : Set V))).sym2Map
  have ⟨hEN_sub, hEN_end⟩ := mem_edgeMap_induce_subset G (N : Set V)
  have ⟨hEv_sub, hEv_card⟩ := starEdges_subset_and_card G v
  have hdisj : Disjoint E_N E_v := Finset.disjoint_left.mpr fun _ heN hev ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hev
    exact G.notMem_neighborFinset_self v (hEN_end v u heN).1
  calc (G.induce (N : Set V)).edgeFinset.card + G.degree v
      = E_N.card + E_v.card := by rw [Finset.card_map, hEv_card]
    _ = (E_N ∪ E_v).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.union_subset hEN_sub hEv_sub)

private lemma sum_card_inter_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    ∑ u ∈ N, (G.neighborFinset u ∩ N).card = 2 * (G.induce (N : Set V)).edgeFinset.card := by
  let H := G.induce (N : Set V); rw [← H.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : (N : Set V), H.degree u = (G.neighborFinset u.1 ∩ N).card := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree u]
    exact Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
        (H.mem_neighborFinset u ⟨w, (Finset.mem_inter.mp hw).2⟩).mpr
          ((G.mem_neighborFinset u.1 w).mp (Finset.mem_inter.mp hw).1), rfl⟩)
  exact (Finset.sum_bij (fun (u : (N : Set V)) _ ↦ u.1) (fun u _ ↦ u.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩)
    (fun u _ ↦ hdeg u)).symm

private lemma sum_card_sdiff_neighborFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    ∑ u ∈ N, (G.neighborFinset u \ N).card ≤
      G.edgeFinset.card - (G.induce (N : Set V)).edgeFinset.card := by
  let H := G.induce (N : Set V)
  let emb : (N : Set V) ↪ V := Function.Embedding.subtype (· ∈ (N : Set V))
  let E_N := H.edgeFinset.map emb.sym2Map
  have hEN_sub : E_N ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with | _ a b => exact G.mem_edgeFinset.mpr (H.mem_edgeFinset.mp he')
  have hEN_end : ∀ x y : V, s(x, y) ∈ E_N → x ∈ N ∧ y ∈ N := fun x y hxy ↦ by
    obtain ⟨e', _, heq⟩ := Finset.mem_map.mp hxy
    induction e' using Sym2.ind with | _ a b =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, emb, Function.Embedding.coe_subtype,
      Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨a.2, b.2⟩; exact ⟨b.2, a.2⟩]
  let P := N.sigma fun u ↦ G.neighborFinset u \ N
  have hinj : Set.InjOn (fun p : Σ _u : V, V ↦ s(p.1, p.2)) (P : Set (Σ _u : V, V)) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact absurd (h1 ▸ hp₁.1) hp₂.2.2
  have himg_sub : P.image (fun p : Σ _u : V, V ↦ s(p.1, p.2)) ⊆ G.edgeFinset \ E_N :=
    fun e he ↦ by
      obtain ⟨⟨u, w⟩, hmem, rfl⟩ := Finset.mem_image.mp he
      simp only [P, Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hmem
      exact Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hmem.2.1),
        fun hEN ↦ hmem.2.2 (hEN_end u w hEN).2⟩
  calc ∑ u ∈ N, (G.neighborFinset u \ N).card = P.card := (Finset.card_sigma _ _).symm
    _ = (P.image (fun p : Σ _u : V, V ↦ s(p.1, p.2))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (G.edgeFinset \ E_N).card := Finset.card_le_card himg_sub
    _ = G.edgeFinset.card - H.edgeFinset.card := by
        rw [Finset.card_sdiff_of_subset hEN_sub, Finset.card_map]

private lemma sum_degree_neighborFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, G.degree u ≤
      G.edgeFinset.card + (G.induce (G.neighborFinset v : Set V)).edgeFinset.card := by
  classical
  have hsplit : ∑ u ∈ G.neighborFinset v, G.degree u =
      (∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card) +
        (∑ u ∈ G.neighborFinset v, (G.neighborFinset u \ G.neighborFinset v).card) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦
      by rw [← G.card_neighborFinset_eq_degree u, Finset.card_inter_add_card_sdiff]
  have h1 := sum_card_inter_neighborFinset_eq G (G.neighborFinset v)
  have h2 := sum_card_sdiff_neighborFinset_le G (G.neighborFinset v)
  have h3 := card_edgeFinset_induce_le G (G.neighborFinset v : Set V)
  omega

/-- An isolated-free finite simple graph `H` of size `m` having a vertex `u₀` of degree `m` is
isomorphic to `starGraph (0 : Fin (m + 1))`. -/
theorem iso_starGraph_of_degree_eq_card_edgeFinset {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hiso : IsIsolatedFree H) {m : ℕ}
    (hcard : H.edgeFinset.card = m) {u₀ : W} (hdeg : H.degree u₀ = m) :
    Nonempty (H ≃g starGraph (0 : Fin (m + 1))) := by
  classical
  let A := H.neighborFinset u₀; let E_star := A.image (fun u ↦ s(u₀, u))
  have ⟨hE_sub, hE_card⟩ := starEdges_subset_and_card H u₀
  have hE_eq : E_star = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le hE_sub (by rw [hE_card, hdeg, hcard])
  have huniv : Finset.univ = insert u₀ A := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    obtain ⟨w, hvw⟩ := (H.degree_pos_iff_exists_adj v).mp (hiso.degree_pos v)
    obtain ⟨u, hu, heq⟩ :=
      Finset.mem_image.mp (hE_eq ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hvw))
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (h2 ▸ hu)
  have hcardW : Fintype.card W = m + 1 := by
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (H.notMem_neighborFinset_self u₀),
      H.card_neighborFinset_eq_degree u₀, hdeg]
  have hH_eq : H = starGraph u₀ := by
    ext x y; rw [starGraph_adj]; refine ⟨fun hxy ↦ ?_, ?_⟩
    · obtain ⟨_, _, heq⟩ :=
        Finset.mem_image.mp (hE_eq ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hxy))
      rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hy, _⟩ <;> [exact ⟨hxy.ne, Or.inl hx.symm⟩;
        exact ⟨hxy.ne, Or.inr hy.symm⟩]
    · rintro ⟨hne, rfl | rfl⟩
      · exact (H.mem_neighborFinset x y).mp
          ((Finset.mem_insert.mp (huniv ▸ Finset.mem_univ y)).resolve_left hne.symm)
      · exact ((H.mem_neighborFinset y x).mp
          ((Finset.mem_insert.mp (huniv ▸ Finset.mem_univ x)).resolve_left hne)).symm
  let eA : Fin m ≃ {x : W // x ≠ u₀} := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardW]; omega)).symm
  let invF : Fin (m + 1) → W := Fin.cases u₀ (fun i ↦ (eA i).1)
  have hinj : Function.Injective invF := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · exact absurd hij.symm (eA j').2
    · exact absurd hij (eA i').2
    · exact congrArg Fin.succ (eA.injective (Subtype.ext hij))
  let eqv : Fin (m + 1) ≃ W := Equiv.ofBijective invF
    ((Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinj, by rw [Fintype.card_fin, hcardW]⟩)
  have h0_iff : ∀ i : Fin (m + 1), eqv i = u₀ ↔ i = 0 := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;>
      simp [eqv, invF, Fin.succ_ne_zero, (eA _).2]
  refine ⟨({ toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ?_ } :
    starGraph (0 : Fin (m + 1)) ≃g H).symm⟩
  change H.Adj (eqv i) (eqv j) ↔ (starGraph (0 : Fin (m + 1))).Adj i j
  rw [hH_eq, starGraph_adj, starGraph_adj]; simp only [ne_eq, eqv.injective.eq_iff, h0_iff]

end Helpers

/-! ### 2. Zhai–Xue–Lou (2020) Signless Laplacian Size Bound -/

section Zhai

private lemma merrisVertexBound_le_of_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v)
    {M : ℕ} (hM4 : 4 ≤ M) (hleM : G.edgeFinset.card ≤ M) :
    G.merrisVertexBound v ≤ (M : ℝ) + 1 ∧
      (G.degree v = 2 → G.merrisVertexBound v < (M : ℝ) + 1) ∧
      (G.degree v ≠ 2 → G.merrisVertexBound v ≤ (G.edgeFinset.card : ℝ) + 1) := by
  classical
  set d : ℕ := G.degree v; set m : ℕ := G.edgeFinset.card
  set eN : ℕ := (G.induce (G.neighborFinset v : Set V)).edgeFinset.card
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hv
  have htwo_eN : 2 * eN ≤ d * (d - 1) := two_mul_card_edgeFinset_neighborFinset_le G v
  have heN_add_d : eN + d ≤ m := card_edgeFinset_neighborFinset_add_degree_le G v
  have hsum_R : ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) ≤ (m : ℝ) + (eN : ℝ) := by
    exact_mod_cast sum_degree_neighborFinset_le G v
  have hmer_le : G.merrisVertexBound v ≤ (d : ℝ) + ((m : ℝ) + (eN : ℝ)) / (d : ℝ) := by
    rw [merrisVertexBound_apply]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hsum_R hd_pos.le)
  have hleM_R : (m : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hleM 1
  rcases Nat.lt_trichotomy d 2 with hd1 | hd2 | hd3
  · have hd_eq : d = 1 := by omega
    have heN0 : eN = 0 := by rw [hd_eq] at htwo_eN; omega
    have h1 : G.merrisVertexBound v ≤ (m : ℝ) + 1 := by
      have htmp := hmer_le; rw [hd_eq, heN0] at htmp; simpa using htmp.trans_eq (by ring)
    exact ⟨h1.trans hleM_R, fun h ↦ absurd h (by omega), fun _ ↦ h1⟩
  · have heN1R : (eN : ℝ) ≤ 1 := by exact_mod_cast (by rw [hd2] at htwo_eN; omega : eN ≤ 1)
    have htmp := hmer_le; rw [hd2] at htmp
    have hm_R : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hleM
    have hM_R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
    have hlt : G.merrisVertexBound v < (M : ℝ) + 1 := by
      have h2 : G.merrisVertexBound v ≤ (2 : ℝ) + ((m : ℝ) + (eN : ℝ)) / (2 : ℝ) := by
        simpa using htmp
      linarith only [h2, heN1R, hm_R, hM_R]
    exact ⟨hlt.le, fun _ ↦ hlt, fun h ↦ absurd hd2 h⟩
  · have hsum_2m : ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) ≤ 2 * (m : ℝ) - (d : ℝ) := by
      have hsum_deg := sum_degree_neighborFinset_le G v
      have hcast : ((∑ u ∈ G.neighborFinset v, G.degree u : ℕ) : ℝ) + (d : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast (by omega : ∑ u ∈ G.neighborFinset v, G.degree u + d ≤ 2 * m)
      push_cast at hcast; linarith only [hcast]
    have h3_m : G.merrisVertexBound v ≤ (d : ℝ) + (2 * (m : ℝ) - (d : ℝ)) / (d : ℝ) := by
      rw [merrisVertexBound_apply]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hsum_2m hd_pos.le)
    have hdm : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    have hd_R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hfrac : (d : ℝ) + (2 * (m : ℝ) - (d : ℝ)) / (d : ℝ) ≤ (m : ℝ) + 1 := by
      rw [← sub_nonneg]
      have hid : (m : ℝ) + 1 - ((d : ℝ) + (2 * (m : ℝ) - (d : ℝ)) / (d : ℝ)) =
          ((d : ℝ) - 2) * ((m : ℝ) - (d : ℝ)) / (d : ℝ) := by field_simp [hd_pos.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith only [hd_R]) (by linarith only [hdm])) hd_pos.le
    exact ⟨(h3_m.trans hfrac).trans hleM_R, fun h ↦ absurd h (by omega), fun _ ↦ h3_m.trans hfrac⟩

/-- **Zhai–Xue–Lou (2020) signless Laplacian size bound**: every isolated-free
finite simple graph `G` with `m ≥ 4` edges satisfies `G.signlessLapSpectralRadius ≤ m + 1`, with
equality if and only if `G` is isomorphic to the star `starGraph (0 : Fin (m + 1))`. -/
theorem thm_zhai {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hm : 4 ≤ m) (hcard : G.edgeFinset.card = m) (hiso : IsIsolatedFree G) :
    G.signlessLapSpectralRadius ≤ (m : ℝ) + 1 ∧
      (G.signlessLapSpectralRadius = (m : ℝ) + 1 ↔
        Nonempty (G ≃g starGraph (0 : Fin (m + 1)))) := by
  classical
  have : Nonempty V := nonempty_of_card_edgeFinset_pos (by rw [hcard]; omega)
  obtain ⟨C, hC_conn, hC_q⟩ := G.exists_connectedComponent_signlessLapSpectralRadius_eq
  let H := G.induce C.supp; have hH_iso : IsIsolatedFree H := hiso.induce_connectedComponent C
  have hH_card2 : 2 ≤ Fintype.card C.supp := hH_iso.connected_two_le_card hC_conn
  have : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmC_le : H.edgeFinset.card ≤ m := hcard ▸ card_edgeFinset_induce_le G C.supp
  have hH_ne : H.edgeFinset.Nonempty := by
    obtain ⟨v₀⟩ := hC_conn.nonempty
    obtain ⟨w, hvw⟩ := (H.degree_pos_iff_exists_adj v₀).mp (hH_iso.degree_pos v₀)
    exact ⟨s(v₀, w), H.mem_edgeFinset.mpr hvw⟩
  obtain ⟨v, hv_deg, hv_mer⟩ :=
    H.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg hH_ne
  rw [← merrisVertexBound_apply] at hv_mer
  have hmerris := merrisVertexBound_le_of_le hv_deg hm hmC_le
  refine ⟨hC_q ▸ hv_mer.trans hmerris.1, ⟨fun hq_eq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hqH_eq : H.signlessLapSpectralRadius = (m : ℝ) + 1 := hC_q.trans hq_eq
    have hdeg_ne2 : H.degree v ≠ 2 := fun h2 ↦ by linarith only [hv_mer, hmerris.2.1 h2, hqH_eq]
    have hm_le_mC : (m : ℝ) + 1 ≤ (H.edgeFinset.card : ℝ) + 1 :=
      hqH_eq ▸ hv_mer.trans (hmerris.2.2 hdeg_ne2)
    have hmC_eq : H.edgeFinset.card = m := le_antisymm hmC_le
      (by exact_mod_cast (by linarith only [hm_le_mC] : (m : ℝ) ≤ (H.edgeFinset.card : ℝ)))
    obtain ⟨eGH⟩ := iso_induce_univ (G := G)
      (supp_eq_univ_of_isIsolatedFree_of_card_edgeFinset_eq hiso C (hmC_eq.trans hcard.symm))
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty H.merrisVertexBound ≤ (m : ℝ) + 1 :=
      Finset.sup'_le _ _ fun w _ ↦ (merrisVertexBound_le_of_le (hH_iso.degree_pos w) hm hmC_le).1
    have hmer_eq :
        H.signlessLapSpectralRadius = Finset.univ.sup' Finset.univ_nonempty H.merrisVertexBound :=
      le_antisymm hC_conn.signlessLapSpectralRadius_le_sup'_merris (hqH_eq ▸ hsup_le)
    rcases hC_conn.signlessLapSpectralRadius_eq_sup'_merris_iff.mp hmer_eq with
      ⟨d₀, hd₀⟩ | ⟨A, B, d₁, d₂, hsr⟩
    · have h2dN : 2 * d₀ = m + 1 := by
        exact_mod_cast (by rw [← hd₀.signlessLapSpectralRadius_eq, hqH_eq] :
          2 * (d₀ : ℝ) = (m : ℝ) + 1)
      have hcard_lt : d₀ + 1 ≤ Fintype.card C.supp := by
        obtain ⟨u₀⟩ := hC_conn.nonempty; have := H.degree_lt_card_verts u₀
        rw [hd₀.degree_eq u₀] at this; omega
      have hhand : 2 * m = Fintype.card C.supp * d₀ := by
        have h := H.sum_degrees_eq_twice_card_edges
        rw [hmC_eq, Finset.sum_congr rfl fun u _ ↦ hd₀.degree_eq u, Finset.sum_const,
          Finset.card_univ, smul_eq_mul] at h; exact h.symm
      have h2m_nat : (d₀ + 1) * d₀ + 2 ≤ 4 * d₀ := by
        have h1 := hhand ▸ Nat.mul_le_mul_right d₀ hcard_lt; omega
      have h2m_R : ((d₀ + 1 : ℕ) : ℝ) * (d₀ : ℝ) + 2 ≤ 4 * (d₀ : ℝ) := by exact_mod_cast h2m_nat
      push_cast at h2m_R
      nlinarith only [h2m_R, show (3 : ℝ) ≤ (d₀ : ℝ) by exact_mod_cast (by omega : 3 ≤ d₀)]
    · have hd_sumN : d₁ + d₂ = m + 1 := by
        exact_mod_cast (by rw [← hsr.signlessLapSpectralRadius_eq, hqH_eq] :
          (d₁ : ℝ) + (d₂ : ℝ) = (m : ℝ) + 1)
      let Af := Finset.univ.filter (· ∈ A); let Bf := Finset.univ.filter (· ∈ B)
      have hbal : Af.card * d₁ = Bf.card * d₂ := hsr.card_mul_degree_eq
      rcases hsr with ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, _, hdegA, hdegB⟩
      have hdisjF : Disjoint Af Bf := Finset.disjoint_left.mpr fun w hwA hwB ↦
        Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hwA).2 (Finset.mem_filter.mp hwB).2
      have hunionF : Af ∪ Bf = Finset.univ := Finset.ext fun w ↦ by
        simp only [Af, Bf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact by rw [← Set.mem_union, hunion]; trivial
      have h2m : 2 * m = Af.card * d₁ + Bf.card * d₂ := by
        have h := H.sum_degrees_eq_twice_card_edges
        rw [hmC_eq, ← hunionF, Finset.sum_union hdisjF,
          Finset.sum_congr rfl fun w hw ↦ hdegA w (Finset.mem_filter.mp hw).2,
          Finset.sum_congr rfl fun w hw ↦ hdegB w (Finset.mem_filter.mp hw).2] at h
        simpa [smul_eq_mul] using h.symm
      have hAm : Af.card * d₁ = m := by omega
      have hBm : Bf.card * d₂ = m := by omega
      have hAf_pos : 0 < Af.card := Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨by simp, ha₀⟩⟩
      have hBf_pos : 0 < Bf.card := Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨by simp, hb₀⟩⟩
      have hex_one : Af.card = 1 ∨ Bf.card = 1 := by
        by_contra! hnot
        have h2d1 : 2 * d₁ ≤ m := (Nat.mul_le_mul_right d₁ (by omega : 2 ≤ Af.card)).trans_eq hAm
        have h2d2 : 2 * d₂ ≤ m := (Nat.mul_le_mul_right d₂ (by omega : 2 ≤ Bf.card)).trans_eq hBm
        omega
      have hex_deg : ∃ u₀ : C.supp, H.degree u₀ = m := by
        rcases hex_one with hA1 | hB1
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA1
          exact ⟨u, (hdegA u (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).2).trans
            (by rw [hA1, one_mul] at hAm; exact hAm)⟩
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hB1
          exact ⟨u, (hdegB u (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).2).trans
            (by rw [hB1, one_mul] at hBm; exact hBm)⟩
      obtain ⟨u₀, hu₀⟩ := hex_deg
      exact ⟨eGH.trans (iso_starGraph_of_degree_eq_card_edgeFinset hH_iso hmC_eq hu₀).some⟩
  · have hsr : (starGraph (0 : Fin (m + 1))).IsSemiRegularBipartiteWith {0} {0}ᶜ m 1 := by
      refine ⟨⟨0, rfl⟩, ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, disjoint_compl_right,
        Set.union_compl_self _, fun u v huv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [starGraph_adj] at huv
        rcases huv.2 with rfl | rfl <;> [exact Or.inl ⟨rfl, huv.1.symm⟩; exact Or.inr ⟨huv.1, rfl⟩]
      · rw [Set.mem_singleton_iff.mp hv, degree_starGraph_center, Fintype.card_fin]; omega
      · exact degree_starGraph_of_ne_center hv
    rw [e.signlessLapSpectralRadius_eq, hsr.signlessLapSpectralRadius_eq]; push_cast; ring

end Zhai

end Papers.arxiv_2601_17726
