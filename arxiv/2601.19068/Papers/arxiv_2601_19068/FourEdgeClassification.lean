module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.ExtremalGraph
public import Papers.arxiv_2601_19068.LinkDegreeBound

/-!
# Maximum Degree `5`, Order-`11` Reduction, and `4`-Edge Linear `3`-Graphs on `8` Vertices

This module formalizes the first part of Section 4 of `arXiv:2601.19068v1`: every connected
`P_5`-free linear `3`-uniform extremal candidate `G` avoiding two vertex-disjoint copies of `P_2`
has maximum degree `5`, order `11`, size `15`, and vertex degrees in `{3, 4, 5}`; moreover, every
`4`-edge linear `3`-uniform hypergraph on `8` vertices falls into one of six isomorphism classes
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.embeds_p2_induce_of_inter`: two distinct intersecting hyperedges in a
  linear `3`-uniform hypergraph induce an embedded copy of `P_2` on their union.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.maxDegree_eq_five`: under `IsExtremalCandidate G`
  and `¬ (disjointCopies 2 (loosePath 3 2)).Embeds G`, the maximum vertex degree of `G` is `5`.
- `Papers.arxiv_2601_19068.degree_five_neighborhood_accounting`: neighborhood cardinality and
  degree-sum bounds around any degree-`5` vertex.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.card_eq_eleven_and_card_edges_eq_fifteen`:
  `Fintype.card V = 11 ∧ #G.edges = 15`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate.degree_add_degree_eq_eight_of_degree_eq_five`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.three_le_degree_and_degree_le_five`,
  `Papers.arxiv_2601_19068.IsExtremalCandidate.three_le_minDegree`: degree equality consequences
  at `(11, 15)`.
- `Papers.arxiv_2601_19068.caseEdges`, `Papers.arxiv_2601_19068.caseGraph`,
  `Papers.arxiv_2601_19068.exists_caseGraph_iso_of_fin8`,
  `Papers.arxiv_2601_19068.classify_four_edge_isLinear_eight_vertices`: six-case classification
  of `4`-edge linear `3`-uniform hypergraphs on `8` vertices into `L_{16}` plus `2` isolated
  vertices, `L_{15}` plus `1` isolated vertex, `L_{14}` plus `1` isolated vertex, `L_{11}`,
  `L_{12}`, or `looseCycle 3 4`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 1740–1746: `IsExtremalCandidate.maxDegree_eq_five`,
    `degree_five_neighborhood_accounting`,
    `IsExtremalCandidate.card_eq_eleven_and_card_edges_eq_fifteen`,
    `IsExtremalCandidate.degree_add_degree_eq_eight_of_degree_eq_five`,
    `IsExtremalCandidate.three_le_degree_and_degree_le_five`,
    `IsExtremalCandidate.three_le_minDegree`.
  - Lines 1748–1922 (Figure 8): `caseEdges`, `caseGraph`,
    `exists_caseGraph_iso_of_fin8`, `classify_four_edge_isLinear_eight_vertices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Maximum Degree `5`, Order `11`, Size `15`, and Degree Equality Consequences -/

section DegreeAndOrder

variable {V : Type*} [DecidableEq V]

/-- Two distinct intersecting hyperedges `e₁, e₂` in a linear `3`-uniform hypergraph `G` span an
embedded copy of `P_2` inside `G.induce (e₁ ∪ e₂)`. -/
theorem embeds_p2_induce_of_inter {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hne : e₁ ≠ e₂)
    (hinter : (e₁ ∩ e₂).Nonempty) :
    (loosePath 3 2).Embeds (G.induce (e₁ ∪ e₂)) := by
  rcases hinter with ⟨z, hz⟩
  rcases mem_inter.mp hz with ⟨hz₁, hz₂⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hz₁, G.edge_card e₁ he₁]) with
    ⟨x₁, y₁, hxy₁, her₁⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hz₂, G.edge_card e₂ he₂]) with
    ⟨x₂, y₂, hxy₂, her₂⟩
  have he₁_eq : e₁ = {x₁, y₁, z} := by
    rw [← insert_erase hz₁, her₁]; ext w; simp [or_left_comm, or_comm]
  have he₂_eq : e₂ = {z, x₂, y₂} := by rw [← insert_erase hz₂, her₂]
  have hx₁z : x₁ ≠ z := by rintro rfl; exact notMem_erase x₁ e₁ (her₁ ▸ by simp)
  have hy₁z : y₁ ≠ z := by rintro rfl; exact notMem_erase y₁ e₁ (her₁ ▸ by simp)
  have hx₂z : x₂ ≠ z := by rintro rfl; exact notMem_erase x₂ e₂ (her₂ ▸ by simp)
  have hy₂z : y₂ ≠ z := by rintro rfl; exact notMem_erase y₂ e₂ (her₂ ▸ by simp)
  have hx₂_not : x₂ ∉ e₁ := fun h ↦
    hne (hlin.eq_of_pair_subset he₁ he₂ hx₂z h hz₁ (he₂_eq ▸ by simp) hz₂)
  have hy₂_not : y₂ ∉ e₁ := fun h ↦
    hne (hlin.eq_of_pair_subset he₁ he₂ hy₂z h hz₁ (he₂_eq ▸ by simp) hz₂)
  have hnodup : [x₁, y₁, z, x₂, y₂].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, by simp [hxy₂], List.nodup_singleton y₂⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl)
      · exact hxy₁ rfl
      · exact hx₁z rfl
      · exact hx₂_not (he₁_eq ▸ by simp)
      · exact hy₂_not (he₁_eq ▸ by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl)
      · exact hy₁z rfl
      · exact hx₂_not (he₁_eq ▸ by simp)
      · exact hy₂_not (he₁_eq ▸ by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl)
      · exact hx₂z.symm rfl
      · exact hy₂z.symm rfl
  rw [← exists_isLinearPathSeq_iff_embeds_loosePath]
  let L : List V := [x₁, y₁, z, x₂, y₂]
  refine ⟨fun i ↦ L[i.1], (isLinearPathSeq_def (G.induce (e₁ ∪ e₂)) 2 _).mpr
    ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup) hij)),
      fun j ↦ ?_⟩⟩
  fin_cases j
  · refine mem_induce_edges_iff.mpr ⟨by simpa [L, he₁_eq] using he₁,
      fun v hv ↦ mem_union_left _ (by simpa [L, he₁_eq] using hv)⟩
  · refine mem_induce_edges_iff.mpr ⟨by simpa [L, he₂_eq] using he₂,
      fun v hv ↦ mem_union_right _ (by simpa [L, he₂_eq] using hv)⟩

private lemma pairwiseDisjoint_linkEdges_empty {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (v : V) :
    ((linkEdgesOf G ∅ v : Set (Finset V))).PairwiseDisjoint id := by
  intro p₁ hp₁ p₂ hp₂ hne
  rcases mem_linkEdgesOf_iff.mp hp₁ with ⟨_, hv₁, _, he₁⟩
  rcases mem_linkEdgesOf_iff.mp hp₂ with ⟨_, hv₂, _, he₂⟩
  refine disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  have heq := hlin.eq_of_pair_subset he₁ he₂ (by rintro rfl; exact hv₁ hw₁)
    (mem_insert_of_mem hw₁) (mem_insert_self v p₁)
    (mem_insert_of_mem hw₂) (mem_insert_self v p₂)
  rw [← erase_insert hv₁, ← erase_insert hv₂, heq]

private lemma card_linkEdges_empty (G : UniformHypergraph 3 V) (v : V) :
    #(linkEdgesOf G ∅ v) = G.degree v := by
  rw [linkEdgesOf_def, degree_def]
  have hfilt : (G.incEdges v).filter (fun h ↦ Disjoint (h.erase v) ∅) = G.incEdges v := by
    ext h; simp
  rw [hfilt]
  refine card_image_of_injOn fun h₁ hh₁ h₂ hh₂ hEq ↦ ?_
  rw [← insert_erase (mem_incEdges_iff.mp hh₁).2, ← insert_erase (mem_incEdges_iff.mp hh₂).2, hEq]

private lemma card_filter_inter_le_card {F : Finset (Finset V)}
    (hpd : (F : Set (Finset V)).PairwiseDisjoint id) (S : Finset V) :
    #(F.filter fun p ↦ (p ∩ S).Nonempty) ≤ #S := by
  let F' := F.filter fun p ↦ (p ∩ S).Nonempty
  have hpd' : (F' : Set (Finset V)).PairwiseDisjoint (· ∩ S) := fun a ha b hb hab ↦
    (hpd (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab).mono inter_subset_left inter_subset_left
  calc #F' = ∑ _a ∈ F', 1 := by simp
    _ ≤ ∑ a ∈ F', #(a ∩ S) := sum_le_sum fun a ha ↦ card_pos.mpr (mem_filter.mp ha).2
    _ = #(F'.biUnion (· ∩ S)) := (card_biUnion hpd').symm
    _ ≤ #S := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)

private lemma triple_ne_of_card_three {a b c : V} (h : #({a, b, c} : Finset V) = 3) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hpair : ∀ x y : V, #({x, y} : Finset V) ≤ 2 := fun x y ↦
    (card_insert_le x {y}).trans (by simp)
  refine ⟨fun hab ↦ ?_, fun hbc ↦ ?_, fun hac ↦ ?_⟩
  · subst hab; have hs : ({a, a, c} : Finset V) = {a, c} := by ext w; simp
    rw [hs] at h; have := hpair a c; omega
  · subst hbc; have hs : ({a, b, b} : Finset V) = {a, b} := by ext w; simp
    rw [hs] at h; have := hpair a b; omega
  · subst hac; have hs : ({a, b, a} : Finset V) = {a, b} := by ext w; simp; tauto
    rw [hs] at h; have := hpair a b; omega

variable [Fintype V]

/-- Every extremal candidate avoiding two vertex-disjoint copies of `P_2` has maximum vertex
degree `5`. -/
theorem IsExtremalCandidate.maxDegree_eq_five {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) :
    @UniformHypergraph.maxDegree 3 V _ _ hG.nonempty G = 5 := by
  let _ : Nonempty V := hG.nonempty
  set n := Fintype.card V
  have h11 : 11 ≤ n := hG.eleven_le_card
  have hdense : 15 * n ≤ 11 * #G.edges := hG.dense
  have hge5 : 5 ≤ G.maxDegree := by
    by_contra hlt
    have hsum : 3 * #G.edges ≤ n * G.maxDegree := G.mul_card_edges_le_card_mul_maxDegree
    have hmul : n * G.maxDegree ≤ n * 4 := Nat.mul_le_mul_left n (by omega)
    omega
  refine le_antisymm ?_ hge5
  by_contra hgt
  rcases mem_image.mp (maxDegree_def G ▸ max'_mem _ _) with ⟨v, _, hv_eq⟩
  have hv6 : 6 ≤ G.degree v := by omega
  have hall_adj : ∀ u : V, u ≠ v → G.toHypergraph.Adj v u := by
    intro u huv; by_contra hnadj
    have hu2 : 2 ≤ #(G.incEdges u) := degree_def G u ▸ hG.two_le_degree u
    obtain ⟨f₁, f₂, hf₁, hf₂, hf₁₂⟩ := one_lt_card_iff.mp (by omega : 1 < #(G.incEdges u))
    rcases mem_incEdges_iff.mp hf₁ with ⟨hf₁E, huf₁⟩
    rcases mem_incEdges_iff.mp hf₂ with ⟨hf₂E, huf₂⟩
    have hv_not_f : v ∉ f₁ ∪ f₂ := by
      rw [mem_union]; rintro (hvf₁ | hvf₂)
      · exact hnadj ⟨(f₁ : Set V), coe_mem_toHypergraph_edgeSet.mpr hf₁E, hvf₁, huf₁⟩
      · exact hnadj ⟨(f₂ : Set V), coe_mem_toHypergraph_edgeSet.mpr hf₂E, hvf₂, huf₂⟩
    let S : Finset V := (f₁ ∪ f₂).erase u
    have hS4 : #S ≤ 4 := by
      have hadd := card_union_add_card_inter f₁ f₂
      have hc₁ := G.edge_card f₁ hf₁E; have hc₂ := G.edge_card f₂ hf₂E
      have hi : 1 ≤ #(f₁ ∩ f₂) := card_pos.mpr ⟨u, mem_inter.mpr ⟨huf₁, huf₂⟩⟩
      rw [card_erase_of_mem (mem_union_left _ huf₁)]; omega
    let L := linkEdgesOf G ∅ v
    have hL_card : #L = G.degree v := card_linkEdges_empty G v
    have hu_not_L : ∀ p ∈ L, u ∉ p := fun p hp hup ↦
      hnadj ⟨((insert v p : Finset V) : Set V),
        coe_mem_toHypergraph_edgeSet.mpr (mem_linkEdgesOf_iff.mp hp).2.2.2,
        Finset.mem_coe.mpr (mem_insert_self v p), Finset.mem_coe.mpr (mem_insert_of_mem hup)⟩
    have hhit_eq : L.filter (fun p ↦ ¬ Disjoint p (f₁ ∪ f₂)) =
        L.filter (fun p ↦ (p ∩ S).Nonempty) := by
      ext p; simp only [mem_filter, not_disjoint_iff_nonempty_inter]
      refine and_congr_right fun hp ↦ ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · rcases mem_inter.mp hw with ⟨hwp, hwU⟩
        exact ⟨w, mem_inter.mpr ⟨hwp, mem_erase.mpr ⟨fun hwu ↦ hu_not_L p hp (hwu ▸ hwp), hwU⟩⟩⟩
      · rcases mem_inter.mp hw with ⟨hwp, hwS⟩
        exact ⟨w, mem_inter.mpr ⟨hwp, erase_subset u _ hwS⟩⟩
    have hhit_le : #(L.filter fun p ↦ ¬ Disjoint p (f₁ ∪ f₂)) ≤ 4 := by
      rw [hhit_eq]
      exact (card_filter_inter_le_card
        (pairwiseDisjoint_linkEdges_empty hG.isLinear v) S).trans hS4
    have hpart := card_filter_add_card_filter_not (s := L) (fun p ↦ Disjoint p (f₁ ∪ f₂))
    obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ :=
      one_lt_card_iff.mp (by omega : 1 < #(L.filter fun p ↦ Disjoint p (f₁ ∪ f₂)))
    rcases mem_filter.mp hp₁ with ⟨hp₁L, hd₁⟩; rcases mem_filter.mp hp₂ with ⟨hp₂L, hd₂⟩
    rcases mem_linkEdgesOf_iff.mp hp₁L with ⟨_, hv_p₁, _, he₁⟩
    rcases mem_linkEdgesOf_iff.mp hp₂L with ⟨_, hv_p₂, _, he₂⟩
    have he₁₂ : insert v p₁ ≠ insert v p₂ := fun h ↦
      hp₁₂ (by rw [← erase_insert hv_p₁, ← erase_insert hv_p₂, h])
    exact h2p2 (embeds_two_p2_of_disjoint_p2_sets
      (disjoint_union_left.mpr ⟨disjoint_insert_left.mpr ⟨hv_not_f, hd₁⟩,
        disjoint_insert_left.mpr ⟨hv_not_f, hd₂⟩⟩)
      (embeds_p2_induce_of_inter hG.isLinear he₁ he₂ he₁₂
        ⟨v, mem_inter.mpr ⟨mem_insert_self v p₁, mem_insert_self v p₂⟩⟩)
      (embeds_p2_induce_of_inter hG.isLinear hf₁E hf₂E hf₁₂ ⟨u, mem_inter.mpr ⟨huf₁, huf₂⟩⟩))
  have hsum_er : ∑ u ∈ univ.erase v, G.degree u ≤ 3 * (n - 1) := by
    calc ∑ u ∈ univ.erase v, G.degree u
        ≤ ∑ _u ∈ univ.erase v, 3 := sum_le_sum fun u hu ↦
          degree_le_three_of_adj_of_six_le_degree hG.isLinear h2p2 hv6 (mem_erase.mp hu).1
            (hall_adj u (mem_erase.mp hu).1)
      _ = #(univ.erase v) * 3 := by rw [sum_const, smul_eq_mul]
      _ = 3 * (n - 1) := by rw [card_erase_of_mem (mem_univ v), card_univ, mul_comm]
  have hhand : 3 * #G.edges = G.degree v + ∑ u ∈ univ.erase v, G.degree u := by
    rw [← G.sum_degree_eq_mul_card_edges, ← add_sum_erase univ G.degree (mem_univ v)]
  have hv_lin : G.degree v * 2 ≤ n - 1 := hG.isLinear.degree_mul_sub_one_le v
  omega

/-- Closed-neighborhood cardinality, link-pair degree-sum bound, and total degree inequality around
a degree-`5` vertex in an extremal candidate avoiding two vertex-disjoint copies of `P_2`. -/
theorem degree_five_neighborhood_accounting {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G)
    {v : V} (hv : G.degree v = 5) :
    #(insert v ((linkEdgesOf G ∅ v).biUnion id)) = 11 ∧
      (∀ p ∈ linkEdgesOf G ∅ v, ∑ x ∈ p, G.degree x ≤ 8) ∧
      3 * #G.edges ≤
        5 + (∑ p ∈ linkEdgesOf G ∅ v, ∑ x ∈ p, G.degree x) + 2 * (Fintype.card V - 11) := by
  let _ : Nonempty V := hG.nonempty
  have hmax : G.maxDegree = 5 := hG.maxDegree_eq_five h2p2
  let L := linkEdgesOf G ∅ v
  have hL_card : #L = 5 := (card_linkEdges_empty G v).trans hv
  have hL_pd := pairwiseDisjoint_linkEdges_empty hG.isLinear v
  let N := L.biUnion id
  have hvN : v ∉ N := fun h ↦ by
    rcases mem_biUnion.mp h with ⟨p, hp, hvp⟩; exact (mem_linkEdgesOf_iff.mp hp).2.1 hvp
  have hN_card : #N = 10 := by
    rw [card_biUnion hL_pd]
    calc ∑ p ∈ L, #p = ∑ _p ∈ L, 2 := sum_congr rfl fun p hp ↦ (mem_linkEdgesOf_iff.mp hp).1
      _ = 10 := by simp [hL_card]
  have hins_card : #(insert v N) = 11 := by rw [card_insert_of_notMem hvN, hN_card]
  have hp_sum : ∀ p ∈ L, ∑ x ∈ p, G.degree x ≤ 8 := by
    intro p hp
    rcases mem_linkEdgesOf_iff.mp hp with ⟨hp2, hvp, _, hins⟩
    rcases card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
    rw [sum_pair hab]
    have ha5 : G.degree a ≤ 5 := hmax ▸ G.degree_le_maxDegree a
    have hb5 : G.degree b ≤ 5 := hmax ▸ G.degree_le_maxDegree b
    have hva : v ≠ a := fun h ↦ hvp (h ▸ by simp)
    have hvb : v ≠ b := fun h ↦ hvp (h ▸ by simp)
    by_contra hgt
    apply not_hasEdgeDegreeGe_five_five_four hG.isLinear h2p2 (insert v {a, b})
    rw [hasEdgeDegreeGe_def]; refine ⟨hins, v, by simp, ?_⟩
    by_cases ha_eq : G.degree a = 5
    · exact ⟨a, by simp, b, by simp, hva, hab, hvb, by omega, by omega, by omega⟩
    · exact ⟨b, by simp, a, by simp, hvb, hab.symm, hva, by omega, by omega, by omega⟩
  have hsum_rest : ∑ u ∈ univ \ insert v N, G.degree u ≤ 2 * (Fintype.card V - 11) := by
    calc ∑ u ∈ univ \ insert v N, G.degree u
        ≤ ∑ _u ∈ univ \ insert v N, 2 := sum_le_sum fun u hu ↦ by
          have hu_not := (mem_sdiff.mp hu).2
          have huv : u ≠ v := fun h ↦ hu_not (h ▸ mem_insert_self v N)
          refine degree_le_two_of_not_adj_of_five_le_degree hG.isLinear h2p2 (by omega) huv ?_
          rintro ⟨eS, heS, hvS, huS⟩
          rw [toHypergraph_edgeSet] at heS; rcases heS with ⟨e, he, rfl⟩
          have her_mem : e.erase v ∈ L := mem_linkEdgesOf_iff.mpr
            ⟨by rw [card_erase_of_mem hvS, G.edge_card e he], notMem_erase v e,
              disjoint_empty_right _, by rwa [insert_erase hvS]⟩
          exact hu_not (mem_insert_of_mem (mem_biUnion.mpr ⟨e.erase v, her_mem,
            mem_erase.mpr ⟨huv, huS⟩⟩))
      _ = #(univ \ insert v N) * 2 := by rw [sum_const, smul_eq_mul]
      _ = 2 * (Fintype.card V - 11) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hins_card, mul_comm]
  have hhand : 3 * #G.edges =
      5 + (∑ p ∈ L, ∑ x ∈ p, G.degree x) + ∑ u ∈ univ \ insert v N, G.degree u := by
    rw [← G.sum_degree_eq_mul_card_edges, ← hv]
    have hbU : ∑ x ∈ N, G.degree x = ∑ p ∈ L, ∑ x ∈ p, G.degree x := sum_biUnion hL_pd
    rw [← hbU]
    conv_lhs => rw [← union_sdiff_of_subset (subset_univ (insert v N))]
    rw [sum_union disjoint_sdiff_self_right, sum_insert hvN, add_assoc]
  exact ⟨hins_card, hp_sum, by dsimp only [L] at hhand ⊢; omega⟩

/-- Every extremal candidate avoiding two vertex-disjoint copies of `P_2` has `11` vertices and
`15` hyperedges. -/
theorem IsExtremalCandidate.card_eq_eleven_and_card_edges_eq_fifteen
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) :
    Fintype.card V = 11 ∧ #G.edges = 15 := by
  let _ : Nonempty V := hG.nonempty
  have hmax : G.maxDegree = 5 := hG.maxDegree_eq_five h2p2
  rcases mem_image.mp (maxDegree_def G ▸ max'_mem _ _) with ⟨v, _, hv_eq⟩
  obtain ⟨_, hp_sum, h3e⟩ := degree_five_neighborhood_accounting hG h2p2 (hv_eq.trans hmax)
  have hsum40 : ∑ p ∈ linkEdgesOf G ∅ v, ∑ x ∈ p, G.degree x ≤ 40 := by
    calc ∑ p ∈ linkEdgesOf G ∅ v, ∑ x ∈ p, G.degree x
        ≤ ∑ _p ∈ linkEdgesOf G ∅ v, 8 := sum_le_sum hp_sum
      _ = #(linkEdgesOf G ∅ v) * 8 := by rw [sum_const, smul_eq_mul]
      _ = 40 := by rw [card_linkEdges_empty, hv_eq, hmax]
  have h11 := hG.eleven_le_card; have hdense := hG.dense
  omega

/-- Every hyperedge `{v, a, b}` incident to a degree-`5` vertex `v` in an extremal candidate
avoiding two vertex-disjoint copies of `P_2` satisfies `d_G(a) + d_G(b) = 8`. -/
theorem IsExtremalCandidate.degree_add_degree_eq_eight_of_degree_eq_five
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G)
    {v a b : V} (he : ({v, a, b} : Finset V) ∈ G.edges) (hv : G.degree v = 5) :
    G.degree a + G.degree b = 8 := by
  obtain ⟨hn, he15⟩ := hG.card_eq_eleven_and_card_edges_eq_fifteen h2p2
  obtain ⟨_, hp_sum, h3e⟩ := degree_five_neighborhood_accounting hG h2p2 hv
  obtain ⟨hva, hab, hvb⟩ := triple_ne_of_card_three (G.edge_card _ he)
  have hp_mem : ({a, b} : Finset V) ∈ linkEdgesOf G ∅ v :=
    mem_linkEdgesOf_iff.mpr ⟨card_pair hab, by simp [hva, hvb], disjoint_empty_right _, he⟩
  have hL5 : #(linkEdgesOf G ∅ v) = 5 := (card_linkEdges_empty G v).trans hv
  have hsum_ge : 40 ≤ ∑ p ∈ linkEdgesOf G ∅ v, ∑ x ∈ p, G.degree x := by omega
  by_contra hne8
  have hlt8 : ∑ x ∈ ({a, b} : Finset V), G.degree x < 8 := by
    have hle8 := hp_sum {a, b} hp_mem; rw [sum_pair hab] at hle8 ⊢; omega
  have hsum_lt := sum_lt_sum hp_sum ⟨{a, b}, hp_mem, hlt8⟩
  rw [sum_const, smul_eq_mul, hL5] at hsum_lt
  omega

/-- Every vertex in an extremal candidate avoiding two vertex-disjoint copies of `P_2` has degree
between `3` and `5`. -/
theorem IsExtremalCandidate.three_le_degree_and_degree_le_five
    {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) (x : V) :
    3 ≤ G.degree x ∧ G.degree x ≤ 5 := by
  let _ : Nonempty V := hG.nonempty
  have hmax : G.maxDegree = 5 := hG.maxDegree_eq_five h2p2
  have hle5 : ∀ y : V, G.degree y ≤ 5 := fun y ↦ hmax ▸ G.degree_le_maxDegree y
  refine ⟨?_, hle5 x⟩
  rcases mem_image.mp (maxDegree_def G ▸ max'_mem _ _) with ⟨v, _, hv_eq⟩
  have hv5 : G.degree v = 5 := hv_eq.trans hmax
  obtain ⟨hn, _⟩ := hG.card_eq_eleven_and_card_edges_eq_fifteen h2p2
  obtain ⟨hins_card, _, _⟩ := degree_five_neighborhood_accounting hG h2p2 hv5
  have huniv : insert v ((linkEdgesOf G ∅ v).biUnion id) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hn, hins_card])
  rcases mem_insert.mp (huniv.symm ▸ mem_univ x) with rfl | hxN
  · omega
  · rcases mem_biUnion.mp hxN with ⟨p, hp, hxp⟩
    dsimp only [id_eq] at hxp
    rcases mem_linkEdgesOf_iff.mp hp with ⟨hp2, _, _, hins⟩
    obtain ⟨y, hy_er⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxp, hp2])
    have hp_eq : p = {x, y} := by rw [← insert_erase hxp, hy_er]
    have h8 := hG.degree_add_degree_eq_eight_of_degree_eq_five h2p2 (hp_eq ▸ hins) hv5
    have hy5 := hle5 y; omega

/-- Every extremal candidate avoiding two vertex-disjoint copies of `P_2` has minimum vertex degree
at least `3`. -/
theorem IsExtremalCandidate.three_le_minDegree {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) :
    3 ≤ @UniformHypergraph.minDegree 3 V _ _ hG.nonempty G := by
  let _ : Nonempty V := hG.nonempty
  exact le_minDegree_of_forall_le_degree fun x ↦ (hG.three_le_degree_and_degree_le_five h2p2 x).1

end DegreeAndOrder

/-! ### 2. Six-Case Classification of `4`-Edge Linear `3`-Graphs on `8` Vertices -/

section ClassifyFourEdges

private def pad8 {m : ℕ} (hm : m ≤ 8) (F : UniformHypergraph 3 (Fin m)) :
    UniformHypergraph 3 (Fin 8) where
  edges := F.edges.map (Finset.mapEmbedding (Fin.castLEEmb hm)).toEmbedding
  edge_card e he := by
    rcases mem_map.mp he with ⟨f, hf, rfl⟩
    simpa using F.edge_card f hf

private lemma overlappingCycleEdge_three_four_0 :
    overlappingCycleEdge 3 1 4 0 = ({0, 1, 2} : Finset (Fin 8)) := by
  ext v; rw [mem_overlappingCycleEdge_iff]; fin_cases v <;> decide

private lemma overlappingCycleEdge_three_four_1 :
    overlappingCycleEdge 3 1 4 1 = ({2, 3, 4} : Finset (Fin 8)) := by
  ext v; rw [mem_overlappingCycleEdge_iff]; fin_cases v <;> decide

private lemma overlappingCycleEdge_three_four_2 :
    overlappingCycleEdge 3 1 4 2 = ({4, 5, 6} : Finset (Fin 8)) := by
  ext v; rw [mem_overlappingCycleEdge_iff]; fin_cases v <;> decide

private lemma overlappingCycleEdge_three_four_3 :
    overlappingCycleEdge 3 1 4 3 = ({6, 7, 0} : Finset (Fin 8)) := by
  ext v; rw [mem_overlappingCycleEdge_iff]; fin_cases v <;> decide

private lemma edges_looseCycle_three_four :
    (looseCycle 3 4).edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}} := by
  ext e
  rw [mem_looseCycle_edges_iff]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, j, hj, rfl⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp [overlappingCycleEdge_three_four_0]
    · simp [overlappingCycleEdge_three_four_1]
    · simp [overlappingCycleEdge_three_four_2]
    · simp [overlappingCycleEdge_three_four_3]
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨by decide, 0, by decide, overlappingCycleEdge_three_four_0.symm⟩
    · exact ⟨by decide, 1, by decide, overlappingCycleEdge_three_four_1.symm⟩
    · exact ⟨by decide, 2, by decide, overlappingCycleEdge_three_four_2.symm⟩
    · exact ⟨by decide, 3, by decide, overlappingCycleEdge_three_four_3.symm⟩

/-- Canonical `8`-vertex hyperedge sets representing the six isomorphism classes of `4`-edge
linear `3`-uniform hypergraphs on `Fin 8`. -/
@[expose] def caseEdges : Fin 6 → Finset (Finset (Fin 8))
  | 0 => {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}}
  | 1 => {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}}
  | 2 => {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}}
  | 3 => {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}}
  | 4 => {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}}
  | 5 => {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 0}}

/-- Canonical `8`-vertex `3`-uniform hypergraph representatives of the six isomorphism classes of
`4`-edge linear `3`-uniform hypergraphs on `Fin 8`. -/
def caseGraph : Fin 6 → UniformHypergraph 3 (Fin 8)
  | 0 => pad8 (by decide) graphL16
  | 1 => pad8 (by decide) graphL15
  | 2 => pad8 (by decide) graphL14
  | 3 => graphL11
  | 4 => graphL12
  | 5 => looseCycle 3 4

/-- The hyperedge set of `caseGraph c` equals `caseEdges c`. -/
@[simp] theorem edges_caseGraph (c : Fin 6) : (caseGraph c).edges = caseEdges c := by
  fin_cases c
  · dsimp [caseGraph, pad8, caseEdges]; rw [edges_graphL16]; decide
  · dsimp [caseGraph, pad8, caseEdges]; rw [edges_graphL15]; decide
  · dsimp [caseGraph, pad8, caseEdges]; rw [edges_graphL14]; decide
  · exact edges_graphL11
  · exact edges_graphL12
  · exact edges_looseCycle_three_four

private def applyPermList (p : List (Fin 8)) (x : Fin 8) : Fin 8 := p.getD x.1 0

private def imageEdgeSet (p : List (Fin 8)) (E : Finset (Finset (Fin 8))) :
    Finset (Finset (Fin 8)) :=
  E.image fun e ↦ e.image (applyPermList p)

private def e3Rep : Fin 4 → Finset (Fin 8)
  | 0 => {0, 5, 6} | 1 => {1, 3, 5} | 2 => {1, 5, 6} | 3 => {5, 6, 7}

private def normE3Perm (s : Finset (Fin 8)) : List (Fin 8) :=
  let p567 : List (Fin 8) := if (7 : Fin 8) ∉ s then [5, 6, 7]
    else if (6 : Fin 8) ∉ s then [5, 7, 6] else [7, 5, 6]
  if (0 : Fin 8) ∈ s then [0, 1, 2, 3, 4] ++ p567
  else if s = {5, 6, 7} then [0, 1, 2, 3, 4, 5, 6, 7]
  else if ((1 : Fin 8) ∈ s ∨ (2 : Fin 8) ∈ s) ∧ ((3 : Fin 8) ∈ s ∨ (4 : Fin 8) ∈ s) then
    [0] ++ (if (1 : Fin 8) ∈ s then [1, 2] else [2, 1]) ++
      (if (3 : Fin 8) ∈ s then [3, 4] else [4, 3]) ++
      (if (5 : Fin 8) ∈ s then [5, 6, 7] else if (6 : Fin 8) ∈ s then [6, 5, 7] else [6, 7, 5])
  else if (1 : Fin 8) ∈ s ∨ (2 : Fin 8) ∈ s then
    [0] ++ (if (1 : Fin 8) ∈ s then [1, 2] else [2, 1]) ++ [3, 4] ++ p567
  else
    [0, 3, 4] ++ (if (3 : Fin 8) ∈ s then [1, 2] else [2, 1]) ++ p567

private def normE4Perm (idx : Fin 4) (f : Finset (Fin 8)) : List (Fin 8) :=
  match idx with
  | 0 =>
      let p56 := if (6 : Fin 8) ∈ f ∧ (5 : Fin 8) ∉ f then [6, 5] else [5, 6]
      if (1 : Fin 8) ∉ f ∧ (2 : Fin 8) ∉ f then
        [0, 3, 4] ++ (if (3 : Fin 8) ∈ f then [1, 2] else [2, 1]) ++ p56 ++ [7]
      else
        [0] ++ (if (1 : Fin 8) ∈ f ∨ (2 : Fin 8) ∉ f then [1, 2] else [2, 1]) ++
          (if (3 : Fin 8) ∈ f ∨ (4 : Fin 8) ∉ f then [3, 4] else [4, 3]) ++ p56 ++ [7]
  | 1 =>
      let sw := f = {2, 3, 6} ∨ f = {2, 3, 7} ∨ f = {4, 5, 6} ∨
        f = {4, 5, 7} ∨ f = {3, 6, 7} ∨ f = {4, 6, 7}
      let p67 := if (7 : Fin 8) ∈ f ∧ (6 : Fin 8) ∉ f then [7, 6] else [6, 7]
      (if sw then [0, 3, 4, 1, 2, 5] else [0, 1, 2, 3, 4, 5]) ++ p67
  | 2 =>
      [0, 1, 2] ++ (if (4 : Fin 8) ∈ f then [4, 3] else [3, 4]) ++
        (if (6 : Fin 8) ∈ f ∧ (5 : Fin 8) ∉ f then [6, 5] else [5, 6]) ++ [7]
  | 3 =>
      [0] ++ (if (1 : Fin 8) ∈ f then [1, 2] else [2, 1]) ++
        (if (3 : Fin 8) ∈ f then [3, 4] else [4, 3]) ++
        (if (5 : Fin 8) ∈ f then [5, 6, 7] else if (6 : Fin 8) ∈ f then [6, 5, 7] else [6, 7, 5])

private def orbit19Table : List (Fin 4 × Finset (Fin 8) × Fin 6 × List (Fin 8)) :=
  [ (0, {1, 3, 5}, 1, [2, 0, 1, 4, 3, 5, 6, 7]), (0, {1, 3, 7}, 3, [0, 2, 1, 4, 5, 6, 7, 3])
  , (0, {1, 5, 7}, 3, [0, 2, 1, 6, 7, 4, 5, 3]), (1, {0, 5, 6}, 1, [2, 0, 1, 4, 3, 5, 6, 7])
  , (1, {0, 6, 7}, 3, [0, 2, 1, 4, 5, 3, 6, 7]), (1, {1, 4, 6}, 1, [0, 2, 1, 4, 5, 3, 6, 7])
  , (1, {1, 6, 7}, 3, [2, 0, 1, 4, 3, 5, 6, 7]), (1, {2, 4, 5}, 0, [0, 1, 2, 4, 3, 5, 6, 7])
  , (1, {2, 4, 6}, 2, [3, 0, 6, 2, 4, 1, 5, 7]), (1, {2, 5, 6}, 2, [0, 3, 6, 2, 1, 4, 5, 7])
  , (1, {2, 6, 7}, 4, [0, 2, 1, 4, 5, 3, 6, 7]), (1, {5, 6, 7}, 4, [4, 0, 5, 2, 3, 1, 6, 7])
  , (2, {0, 5, 7}, 3, [0, 2, 1, 6, 7, 4, 3, 5]), (2, {1, 3, 7}, 3, [2, 0, 1, 4, 3, 6, 7, 5])
  , (2, {2, 3, 5}, 2, [0, 6, 3, 2, 1, 4, 5, 7]), (2, {2, 3, 7}, 4, [0, 1, 2, 4, 5, 6, 7, 3])
  , (2, {2, 5, 7}, 4, [1, 0, 2, 6, 7, 4, 5, 3]), (2, {3, 5, 7}, 5, [0, 2, 1, 6, 7, 4, 3, 5])
  , (3, {1, 3, 5}, 4, [4, 0, 5, 2, 3, 1, 6, 7]) ]

private def candEdgesList : List (Finset (Fin 8)) :=
  [{0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 3, 5}, {1, 3, 6}, {1, 3, 7}, {1, 4, 5},
   {1, 4, 6}, {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 5}, {2, 3, 6},
   {2, 3, 7}, {2, 4, 5}, {2, 4, 6}, {2, 4, 7}, {2, 5, 6}, {2, 5, 7}, {2, 6, 7},
   {3, 5, 6}, {3, 5, 7}, {3, 6, 7}, {4, 5, 6}, {4, 5, 7}, {4, 6, 7}, {5, 6, 7}]

private lemma mem_candEdgesList_of_linear {e : Finset (Fin 8)} (hc : #e = 3)
    (hne1 : e ≠ {0, 1, 2}) (hne2 : e ≠ {0, 3, 4})
    (h1 : #(e ∩ {0, 1, 2}) ≤ 1) (h2 : #(e ∩ {0, 3, 4}) ≤ 1) :
    e ∈ candEdgesList := by
  have hsub : ((univ : Finset (Fin 8)).powersetCard 3).filter (fun f ↦
      f ≠ {0, 1, 2} ∧ f ≠ {0, 3, 4} ∧ #(f ∩ {0, 1, 2}) ≤ 1 ∧ #(f ∩ {0, 3, 4}) ≤ 1) ⊆
      candEdgesList.toFinset := by decide
  exact List.mem_toFinset.mp (hsub (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, hne1, hne2, h1, h2⟩))

private lemma normE3_valid :
    candEdgesList.all (fun e ↦
      let s := normE3Perm e
      decide (Function.Injective (applyPermList s) ∧
        imageEdgeSet s {{0, 1, 2}, {0, 3, 4}} = {{0, 1, 2}, {0, 3, 4}}) &&
      (List.finRange 4).any fun idx ↦ decide (e.image (applyPermList s) = e3Rep idx)) = true := by
  decide

private lemma normE4_valid :
    (List.finRange 4).all (fun idx ↦
      candEdgesList.all fun f ↦
        decide (f = e3Rep idx ∨ 2 ≤ #(f ∩ e3Rep idx)) ||
          (let s := normE4Perm idx f
           decide (Function.Injective (applyPermList s) ∧
             imageEdgeSet s {{0, 1, 2}, {0, 3, 4}} = {{0, 1, 2}, {0, 3, 4}} ∧
             (e3Rep idx).image (applyPermList s) = e3Rep idx) &&
           orbit19Table.any fun (idx', f', _, _) ↦
             decide (idx' = idx ∧ f.image (applyPermList s) = f'))) = true := by
  decide

private lemma orbit19_valid :
    orbit19Table.all (fun (idx, f, c, p) ↦
      decide (Function.Injective (applyPermList p) ∧
        imageEdgeSet p {{0, 1, 2}, {0, 3, 4}, e3Rep idx, f} = caseEdges c)) = true := by
  decide

private lemma equiv_of_injective_fin {n : ℕ} {f : Fin n → Fin n} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x, σ x = f x :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ ↦ rfl⟩

private lemma imageEdgeSet_eq_mapEquiv (τ : Equiv.Perm (Fin 8)) (q : List (Fin 8))
    (hτ : ∀ x, τ x = applyPermList q x) (E : Finset (Finset (Fin 8))) :
    E.map (Finset.mapEmbedding τ.toEmbedding).toEmbedding = imageEdgeSet q E := by
  have heq_f : ∀ e : Finset (Fin 8), e.map τ.toEmbedding = e.image (applyPermList q) := fun e ↦ by
    ext y; simp only [mem_map, mem_image, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, (hτ a).symm.trans hay⟩,
      fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, (hτ a).trans hay⟩⟩
  ext f; simp only [imageEdgeSet, mem_map, mem_image]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (heq_f a).symm.trans hEq⟩,
    fun ⟨a, ha, hEq⟩ ↦ ⟨a, ha, (heq_f a).trans hEq⟩⟩

private lemma imageEdgeSet_four_step {q : List (Fin 8)} {a b : Finset (Fin 8)}
    (hfix : imageEdgeSet q {{0, 1, 2}, {0, 3, 4}} = {{0, 1, 2}, {0, 3, 4}}) :
    imageEdgeSet q {{0, 1, 2}, {0, 3, 4}, a, b} =
      {{0, 1, 2}, {0, 3, 4}, a.image (applyPermList q), b.image (applyPermList q)} := by
  have hsplit : imageEdgeSet q {{0, 1, 2}, {0, 3, 4}, a, b} =
      imageEdgeSet q {{0, 1, 2}, {0, 3, 4}} ∪
        {a.image (applyPermList q), b.image (applyPermList q)} := by
    ext x; simp only [imageEdgeSet, mem_image, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl ⟨{0, 1, 2}, by simp, rfl⟩
      · exact Or.inl ⟨{0, 3, 4}, by simp, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨e, rfl | rfl, rfl⟩ | rfl | rfl)
      · exact ⟨{0, 1, 2}, by simp, rfl⟩
      · exact ⟨{0, 3, 4}, by simp, rfl⟩
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨b, by simp, rfl⟩
  rw [hsplit, hfix]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Two `r`-uniform hypergraphs on the same vertex type with equal hyperedge sets are equal. -/
theorem uniformHypergraph_eq_of_edges_eq {r : ℕ} {U : Type*}
    {F H : UniformHypergraph r U} (h : F.edges = H.edges) : F = H := by
  cases F; cases H; dsimp at h; subst h; rfl

/-- Every `4`-edge linear `3`-uniform hypergraph on `Fin 8` is isomorphic to `caseGraph c` for some
`c : Fin 6`. -/
theorem exists_caseGraph_iso_of_fin8 (H : UniformHypergraph 3 (Fin 8))
    (hlin : H.IsLinear) (hedges : #H.edges = 4) :
    ∃ c : Fin 6, H.IsIso (caseGraph c) := by
  have hnot_pd : ¬ (H.edges : Set (Finset (Fin 8))).PairwiseDisjoint id := by
    intro hpd
    have hcard : #(H.edges.biUnion id) = 12 := by
      rw [card_biUnion hpd]
      calc ∑ e ∈ H.edges, #e = ∑ _e ∈ H.edges, 3 := sum_congr rfl fun e he ↦ H.edge_card e he
        _ = 12 := by simp [hedges]
    have hle8 : #(H.edges.biUnion id) ≤ 8 := (card_le_univ _).trans_eq (Fintype.card_fin 8)
    omega
  rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_pd; push Not at hnot_pd
  rcases hnot_pd with ⟨e₁, he₁, e₂, he₂, he₁₂, hnd⟩
  rcases not_disjoint_iff_nonempty_inter.mp hnd with ⟨x₀, hx₀⟩
  rcases mem_inter.mp hx₀ with ⟨hx₀₁, hx₀₂⟩; dsimp only [id_eq] at hx₀₁ hx₀₂
  rcases card_eq_two.mp (by rw [card_erase_of_mem hx₀₁, H.edge_card e₁ he₁]) with
    ⟨x₁, x₂, hx₁₂, her₁⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hx₀₂, H.edge_card e₂ he₂]) with
    ⟨x₃, x₄, hx₃₄, her₂⟩
  have he₁_eq : e₁ = {x₀, x₁, x₂} := by rw [← insert_erase hx₀₁, her₁]
  have he₂_eq : e₂ = {x₀, x₃, x₄} := by rw [← insert_erase hx₀₂, her₂]
  have hx₁₀ : x₁ ≠ x₀ := by rintro rfl; exact notMem_erase x₁ e₁ (her₁ ▸ by simp)
  have hx₂₀ : x₂ ≠ x₀ := by rintro rfl; exact notMem_erase x₂ e₁ (her₁ ▸ by simp)
  have hx₃₀ : x₃ ≠ x₀ := by rintro rfl; exact notMem_erase x₃ e₂ (her₂ ▸ by simp)
  have hx₄₀ : x₄ ≠ x₀ := by rintro rfl; exact notMem_erase x₄ e₂ (her₂ ▸ by simp)
  have hx₃_not : x₃ ∉ e₁ := fun h ↦
    he₁₂ (hlin.eq_of_pair_subset he₁ he₂ hx₃₀ h hx₀₁ (he₂_eq ▸ by simp) hx₀₂)
  have hx₄_not : x₄ ∉ e₁ := fun h ↦
    he₁₂ (hlin.eq_of_pair_subset he₁ he₂ hx₄₀ h hx₀₁ (he₂_eq ▸ by simp) hx₀₂)
  have h5_card : #(e₁ ∪ e₂) = 5 := by
    have hadd := card_union_add_card_inter e₁ e₂
    have hi_le := isLinear_iff_card_inter_le_one.mp hlin he₁ he₂ he₁₂
    have hi_ge : 1 ≤ #(e₁ ∩ e₂) := card_pos.mpr ⟨x₀, mem_inter.mpr ⟨hx₀₁, hx₀₂⟩⟩
    have hc₁ := H.edge_card e₁ he₁; have hc₂ := H.edge_card e₂ he₂; omega
  have hrem3 : #(univ \ (e₁ ∪ e₂)) = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h5_card]
  obtain ⟨x₅, R₁, hx₅_not, hR_eq, hR₁_card⟩ := card_eq_succ.mp hrem3
  obtain ⟨x₆, R₂, hx₆_not, hR₁_eq, hR₂_card⟩ := card_eq_succ.mp hR₁_card
  obtain ⟨x₇, hR₂_eq⟩ := card_eq_one.mp hR₂_card
  have hrem_eq : univ \ (e₁ ∪ e₂) = {x₅, x₆, x₇} := by rw [← hR_eq, ← hR₁_eq, hR₂_eq]
  have hx₅₆ : x₅ ≠ x₆ := fun h ↦ hx₅_not (hR₁_eq ▸ h ▸ by simp)
  have hx₅₇ : x₅ ≠ x₇ := fun h ↦ hx₅_not (hR₁_eq ▸ hR₂_eq ▸ h ▸ by simp)
  have hx₆₇ : x₆ ≠ x₇ := fun h ↦ hx₆_not (hR₂_eq ▸ h ▸ by simp)
  let L₈ : List (Fin 8) := [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇]
  have hL₈_nodup : L₈.Nodup := by
    dsimp [L₈]
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons,
      List.nodup_cons, List.nodup_cons, List.nodup_cons]
    have hnot12 : ∀ {z : Fin 8}, z ∈ univ \ (e₁ ∪ e₂) →
        z ≠ x₀ ∧ z ≠ x₁ ∧ z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄ := fun hz ↦ by
      have hzu := (mem_sdiff.mp hz).2
      exact ⟨fun h ↦ hzu (mem_union_left _ (h ▸ hx₀₁)),
        fun h ↦ hzu (mem_union_left _ (h ▸ he₁_eq ▸ by simp)),
        fun h ↦ hzu (mem_union_left _ (h ▸ he₁_eq ▸ by simp)),
        fun h ↦ hzu (mem_union_right _ (h ▸ he₂_eq ▸ by simp)),
        fun h ↦ hzu (mem_union_right _ (h ▸ he₂_eq ▸ by simp))⟩
    obtain ⟨h50, h51, h52, h53, h54⟩ := hnot12 (hrem_eq ▸ by simp : x₅ ∈ _)
    obtain ⟨h60, h61, h62, h63, h64⟩ := hnot12 (hrem_eq ▸ by simp : x₆ ∈ _)
    obtain ⟨h70, h71, h72, h73, h74⟩ := hnot12 (hrem_eq ▸ by simp : x₇ ∈ _)
    have h31 : x₃ ≠ x₁ := fun h ↦ hx₃_not (he₁_eq ▸ h ▸ by simp)
    have h32 : x₃ ≠ x₂ := fun h ↦ hx₃_not (he₁_eq ▸ h ▸ by simp)
    have h41 : x₄ ≠ x₁ := fun h ↦ hx₄_not (he₁_eq ▸ h ▸ by simp)
    have h42 : x₄ ≠ x₂ := fun h ↦ hx₄_not (he₁_eq ▸ h ▸ by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [hx₆₇], List.nodup_singleton x₇⟩ <;>
      simp [hx₁₀.symm, hx₂₀.symm, hx₃₀.symm, hx₄₀.symm, hx₁₂, hx₃₄,
        h31.symm, h32.symm, h41.symm, h42.symm, h50.symm, h51.symm, h52.symm, h53.symm, h54.symm,
        h60.symm, h61.symm, h62.symm, h63.symm, h64.symm,
        h70.symm, h71.symm, h72.symm, h73.symm, h74.symm, hx₅₆, hx₅₇]
  obtain ⟨σ₀, hσ₀⟩ := equiv_of_injective_fin (f := fun i : Fin 8 ↦ L₈[i.1]) fun i j hij ↦
    Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hL₈_nodup) hij))
  let H₁ := H.mapEquiv σ₀.symm
  have hH₁_lin : H₁.IsLinear := (isLinear_mapEquiv σ₀.symm H).mpr hlin
  have hH₁_card : #H₁.edges = 4 := (card_edges_mapEquiv σ₀.symm H).trans hedges
  have he₁_H₁ : ({0, 1, 2} : Finset (Fin 8)) ∈ H₁.edges := by
    rw [mem_mapEquiv_edges_iff, Equiv.symm_symm]
    have hmap : ({0, 1, 2} : Finset (Fin 8)).map σ₀.toEmbedding = e₁ := by
      rw [he₁_eq]; ext w; simp [hσ₀, L₈]
    rwa [hmap]
  have he₂_H₁ : ({0, 3, 4} : Finset (Fin 8)) ∈ H₁.edges := by
    rw [mem_mapEquiv_edges_iff, Equiv.symm_symm]
    have hmap : ({0, 3, 4} : Finset (Fin 8)).map σ₀.toEmbedding = e₂ := by
      rw [he₂_eq]; ext w; simp [hσ₀, L₈]
    rwa [hmap]
  have hne012 : ({0, 1, 2} : Finset (Fin 8)) ≠ {0, 3, 4} := by decide
  rcases card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne012.symm, he₂_H₁⟩),
    card_erase_of_mem he₁_H₁, hH₁_card]) with ⟨e₃, e₄, he₃₄, her2_eq⟩
  have he₃_mem : e₃ ∈ (H₁.edges.erase {0, 1, 2}).erase {0, 3, 4} := by rw [her2_eq]; simp
  rcases mem_erase.mp he₃_mem with ⟨he₃_2, he₃_1⟩
  rcases mem_erase.mp he₃_1 with ⟨he₃_0, he₃_H₁⟩
  have he₄_mem : e₄ ∈ (H₁.edges.erase {0, 1, 2}).erase {0, 3, 4} := by rw [her2_eq]; simp
  rcases mem_erase.mp he₄_mem with ⟨he₄_2, he₄_1⟩
  rcases mem_erase.mp he₄_1 with ⟨he₄_0, he₄_H₁⟩
  have he₃_cand : e₃ ∈ candEdgesList := mem_candEdgesList_of_linear (H₁.edge_card e₃ he₃_H₁)
    he₃_0 he₃_2 (isLinear_iff_card_inter_le_one.mp hH₁_lin he₃_H₁ he₁_H₁ he₃_0)
    (isLinear_iff_card_inter_le_one.mp hH₁_lin he₃_H₁ he₂_H₁ he₃_2)
  have hH₁_edges : H₁.edges = {{0, 1, 2}, {0, 3, 4}, e₃, e₄} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hne012, he₃_0.symm, he₄_0.symm]),
        card_insert_of_notMem (by simp [he₃_2.symm, he₄_2.symm]), card_pair he₃₄, hH₁_card]
  have hstep1 := List.all_eq_true.mp normE3_valid e₃ he₃_cand
  rcases Bool.and_eq_true_iff.mp hstep1 with ⟨hs₁_info, hs₁_any⟩
  obtain ⟨hs₁_inj, hs₁_fix⟩ := of_decide_eq_true hs₁_info
  obtain ⟨idx, _, hidx_eq⟩ := List.any_eq_true.mp hs₁_any
  have hs₁_e3 : e₃.image (applyPermList (normE3Perm e₃)) = e3Rep idx := of_decide_eq_true hidx_eq
  obtain ⟨σ₁, hσ₁⟩ := equiv_of_injective_fin hs₁_inj
  let H₂ := H₁.mapEquiv σ₁
  have hH₂_lin : H₂.IsLinear := (isLinear_mapEquiv σ₁ H₁).mpr hH₁_lin
  set f₄ := e₄.image (applyPermList (normE3Perm e₃))
  have hH₂_edges : H₂.edges = {{0, 1, 2}, {0, 3, 4}, e3Rep idx, f₄} := by
    rw [edges_mapEquiv, imageEdgeSet_eq_mapEquiv σ₁ (normE3Perm e₃) hσ₁, hH₁_edges,
      imageEdgeSet_four_step hs₁_fix, hs₁_e3]
  have h012_H₂ : ({0, 1, 2} : Finset (Fin 8)) ∈ H₂.edges := by rw [hH₂_edges]; simp
  have h034_H₂ : ({0, 3, 4} : Finset (Fin 8)) ∈ H₂.edges := by rw [hH₂_edges]; simp
  have hr₃_H₂ : e3Rep idx ∈ H₂.edges := by rw [hH₂_edges]; simp
  have hf₄_H₂ : f₄ ∈ H₂.edges := by rw [hH₂_edges]; simp
  have hne_f₄ : f₄ ≠ {0, 1, 2} ∧ f₄ ≠ {0, 3, 4} ∧ f₄ ≠ e3Rep idx := by
    have hinj := Finset.image_injective hs₁_inj
    have hm012 : ({0, 1, 2} : Finset (Fin 8)) ∈
        imageEdgeSet (normE3Perm e₃) {{0, 1, 2}, {0, 3, 4}} := by rw [hs₁_fix]; simp
    have hm034 : ({0, 3, 4} : Finset (Fin 8)) ∈
        imageEdgeSet (normE3Perm e₃) {{0, 1, 2}, {0, 3, 4}} := by rw [hs₁_fix]; simp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ he₃₄.symm (hinj (h.trans hs₁_e3.symm))⟩
    · rcases mem_image.mp hm012 with ⟨x, hx, hx_eq⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact he₄_0 (hinj (h.trans hx_eq.symm))
      · exact he₄_2 ((hinj (h.trans hx_eq.symm)).trans (mem_singleton.mp hx'))
    · rcases mem_image.mp hm034 with ⟨x, hx, hx_eq⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact he₄_0 (hinj (h.trans hx_eq.symm))
      · exact he₄_2 ((hinj (h.trans hx_eq.symm)).trans (mem_singleton.mp hx'))
  have hf₄_cand : f₄ ∈ candEdgesList := mem_candEdgesList_of_linear (H₂.edge_card f₄ hf₄_H₂)
    hne_f₄.1 hne_f₄.2.1 (isLinear_iff_card_inter_le_one.mp hH₂_lin hf₄_H₂ h012_H₂ hne_f₄.1)
    (isLinear_iff_card_inter_le_one.mp hH₂_lin hf₄_H₂ h034_H₂ hne_f₄.2.1)
  have hf₄_r₃_le : #(f₄ ∩ e3Rep idx) ≤ 1 :=
    isLinear_iff_card_inter_le_one.mp hH₂_lin hf₄_H₂ hr₃_H₂ hne_f₄.2.2
  have hstep2 := List.all_eq_true.mp
    (List.all_eq_true.mp normE4_valid idx (List.mem_finRange idx)) f₄ hf₄_cand
  rcases Bool.or_eq_true_iff.mp hstep2 with hbad | hgood
  · exfalso; rcases of_decide_eq_true hbad with hEq | hge2
    · exact hne_f₄.2.2 hEq
    · omega
  · rcases Bool.and_eq_true_iff.mp hgood with ⟨hs₂_info, hs₂_any⟩
    obtain ⟨hs₂_inj, hs₂_fix, hs₂_r3⟩ := of_decide_eq_true hs₂_info
    obtain ⟨⟨idx', f₄', c, p⟩, horb_mem, horb_eq⟩ := List.any_eq_true.mp hs₂_any
    rcases of_decide_eq_true horb_eq with ⟨rfl, hs₂_f4⟩
    obtain ⟨hp_inj, hp_eq⟩ :=
      of_decide_eq_true (List.all_eq_true.mp orbit19_valid (idx', f₄', c, p) horb_mem)
    obtain ⟨σ₂, hσ₂⟩ := equiv_of_injective_fin hs₂_inj
    obtain ⟨σ₃, hσ₃⟩ := equiv_of_injective_fin hp_inj
    have heq_graph : (H₂.mapEquiv σ₂).mapEquiv σ₃ = caseGraph c :=
      uniformHypergraph_eq_of_edges_eq (by
        rw [edges_mapEquiv, edges_mapEquiv, imageEdgeSet_eq_mapEquiv σ₂ _ hσ₂, hH₂_edges,
          imageEdgeSet_four_step hs₂_fix, hs₂_r3, hs₂_f4,
          imageEdgeSet_eq_mapEquiv σ₃ p hσ₃, hp_eq, edges_caseGraph])
    refine ⟨c, isIso_iff.mpr ⟨?_⟩⟩
    rw [← heq_graph]
    exact (((H.isoMapEquiv σ₀.symm).trans (H₁.isoMapEquiv σ₁)).trans
      (H₂.isoMapEquiv σ₂)).trans ((H₂.mapEquiv σ₂).isoMapEquiv σ₃)

private lemma induce_restrict_of_iso_pad8 {W : Type*} [DecidableEq W]
    {H : UniformHypergraph 3 W} {m : ℕ} (hm : m ≤ 8) {F : UniformHypergraph 3 (Fin m)}
    (φ : H.Iso (pad8 hm F)) :
    ∃ S : Finset W, #S = m ∧ H.induce S = H ∧ (H.restrict S).IsIso F := by
  let emb : Fin m ↪ W := (Fin.castLEEmb hm).trans φ.toEquiv.symm.toEmbedding
  let S : Finset W := univ.map emb
  have hS_card : #S = m := by rw [card_map, card_univ, Fintype.card_fin]
  have hind : H.induce S = H := by
    ext e; rw [mem_induce_edges_iff]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun w hw ↦ ?_⟩⟩
    rcases mem_map.mp (φ.map_mem_edges_iff.mpr he) with ⟨f, _, hf_eq⟩
    have hφw : φ.toEquiv w ∈ f.map (Fin.castLEEmb hm) := by
      have hm1 : φ.toEquiv w ∈ e.map φ.toEquiv.toEmbedding := mem_map.mpr ⟨w, hw, rfl⟩
      rwa [← hf_eq] at hm1
    rcases mem_map.mp hφw with ⟨i, _, hi⟩
    refine mem_map.mpr ⟨i, mem_univ i, ?_⟩
    change φ.toEquiv.symm ((Fin.castLEEmb hm) i) = w
    rw [hi, φ.toEquiv.symm_apply_apply]
  have hlt_m : ∀ x : ↥S, (φ.toEquiv x.1).1 < m := fun x ↦ by
    rcases mem_map.mp x.2 with ⟨i, _, hi⟩
    have hEq : φ.toEquiv x.1 = Fin.castLE hm i := by rw [← hi]; dsimp [emb]; simp
    rw [hEq]; exact i.2
  let α : Fin m ≃ ↥S :=
    { toFun := fun i ↦ ⟨emb i, mem_map_of_mem emb (mem_univ i)⟩
      invFun := fun x ↦ ⟨(φ.toEquiv x.1).1, hlt_m x⟩
      left_inv := fun i ↦ by ext; dsimp [emb]; simp
      right_inv := fun x ↦ by
        rcases mem_map.mp x.2 with ⟨i, _, hi⟩
        have hEq : (φ.toEquiv x.1).1 = i.1 := by
          have h1 : φ.toEquiv x.1 = Fin.castLE hm i := by rw [← hi]; dsimp [emb]; simp
          exact congrArg Fin.val h1
        have hcast : (⟨(φ.toEquiv x.1).1, hlt_m x⟩ : Fin m) = i := Fin.ext hEq
        exact Subtype.ext (by dsimp only; rw [hcast]; exact hi) }
  refine ⟨S, hS_card, hind, isIso_iff.mpr ⟨Iso.symm ⟨α, fun f _ ↦ ?_⟩⟩⟩
  rw [mem_edges_restrict_iff, ← φ.map_mem_edges_iff]
  have hmap_eq : ((f.map α.toEmbedding).map (Function.Embedding.subtype (· ∈ S))).map
      φ.toEquiv.toEmbedding = f.map (Fin.castLEEmb hm) := by
    rw [map_map, map_map]; congr 1; ext i; dsimp [α, emb]; simp
  rw [hmap_eq]; dsimp [pad8]
  exact ⟨fun hf ↦ mem_map.mpr ⟨f, hf, rfl⟩, fun hmem ↦ by
    rcases mem_map.mp hmem with ⟨f', hf', hEq⟩
    rwa [← (Finset.mapEmbedding (Fin.castLEEmb hm)).injective hEq]⟩

/-- Every `4`-edge linear `3`-uniform hypergraph `H` on `8` vertices is isomorphic to one of the
six configurations: `graphL16` plus `2` isolated vertices, `graphL15` plus `1` isolated vertex,
`graphL14` plus `1` isolated vertex, `graphL11`, `graphL12`, or `looseCycle 3 4`. -/
theorem classify_four_edge_isLinear_eight_vertices {W : Type*} [Fintype W] [DecidableEq W]
    (H : UniformHypergraph 3 W) (hcard : Fintype.card W = 8)
    (hlin : H.IsLinear) (hedges : #H.edges = 4) :
    (∃ S : Finset W, #S = 6 ∧ H.induce S = H ∧ (H.restrict S).IsIso graphL16) ∨
    (∃ S : Finset W, #S = 7 ∧ H.induce S = H ∧ (H.restrict S).IsIso graphL15) ∨
    (∃ S : Finset W, #S = 7 ∧ H.induce S = H ∧ (H.restrict S).IsIso graphL14) ∨
    H.IsIso graphL11 ∨
    H.IsIso graphL12 ∨
    H.IsIso (looseCycle 3 4) := by
  let eW : W ≃ Fin 8 := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin 8).symm)
  obtain ⟨c, hc⟩ := exists_caseGraph_iso_of_fin8 (H.mapEquiv eW)
    ((isLinear_mapEquiv eW H).mpr hlin) ((card_edges_mapEquiv eW H).trans hedges)
  rcases isIso_iff.mp hc with ⟨φ₈⟩
  let φ : H.Iso (caseGraph c) := (H.isoMapEquiv eW).trans φ₈
  fin_cases c
  · exact Or.inl (induce_restrict_of_iso_pad8 (by decide) φ)
  · exact Or.inr (Or.inl (induce_restrict_of_iso_pad8 (by decide) φ))
  · exact Or.inr (Or.inr (Or.inl (induce_restrict_of_iso_pad8 (by decide) φ)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isIso_iff.mpr ⟨φ⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isIso_iff.mpr ⟨φ⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (isIso_iff.mpr ⟨φ⟩)))))

end ClassifyFourEdges

end Papers.arxiv_2601_19068
