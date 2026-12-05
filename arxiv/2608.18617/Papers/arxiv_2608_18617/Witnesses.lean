module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.DegreeReduction

/-!
# Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2608.18617`)

Provides unconditional non-degenerate intended-domain witnesses certifying that all four main
decision problems (`ForcingGPMBipartiteMaxDeg 3`, `AntiForcingGPMBipartiteMaxDeg 3`,
`ForcingPMBipartiteMaxDeg 3`, `AntiForcingPMBipartiteMaxDeg 3`) and all Section 4 splitting
hypotheses (`lem_5to3_bipartite`, `lem_prop_M_2`, `lem_one_to_one_ch4`, `cor_forcingset`) are
jointly inhabited on concrete bipartite graphs of exact maximum degree `3` and `5`.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Deg5To3

private def checkValidPM (G : Graph) (edges : List (ℕ × ℕ)) : Bool :=
  edges.all (fun e ↦ decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && G.adjBool e.1 e.2) &&
    G.distinctVertices.all fun u ↦
      decide ((G.distinctVertices.filter fun v ↦
        G.adjBool u v && (decide ((u, v) ∈ edges) || decide ((v, u) ∈ edges))).length = 1)

private theorem isValidPerfectMatchingInput_of_checkValidPM {G : Graph} {edges : List (ℕ × ℕ)}
    (h : checkValidPM G edges = true) :
    IsValidPerfectMatchingInput G edges := by
  rw [isValidPerfectMatchingInput_iff, Subgraph.isPerfectMatching_iff_forall_degree]
  rw [checkValidPM, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hedges, hverts⟩ := h
  refine ⟨fun e he ↦ ?_, fun u ↦ ?_⟩
  · have h1 := hedges e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · have hdeg :
        (G.distinctVertices.filter fun v ↦
          G.adjBool u.val v &&
            (decide ((u.val, v) ∈ edges) || decide ((v, u.val) ∈ edges))).length =
          (matchingSubgraph G edges).degree u := by
      rw [← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _),
        Subgraph.degree]
      let f : { w // w ∈ G.vertices } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      have himg : ((matchingSubgraph G edges).neighborSet u).toFinset.map f =
          (G.distinctVertices.filter fun v ↦
            G.adjBool u.val v &&
              (decide ((u.val, v) ∈ edges) || decide ((v, u.val) ∈ edges))).toFinset := by
        ext v
        simp only [Finset.mem_map, Set.mem_toFinset, Subgraph.mem_neighborSet, matchingSubgraph_adj,
          Graph.induced_adj, List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
          Bool.and_eq_true, Graph.adjBool_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq, f,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨w, hadj, hw⟩ ↦ hw ▸ ⟨w.2, hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩
      rw [← himg, Finset.card_map]
      exact Set.toFinset_card _
    rw [← hdeg]
    exact of_decide_eq_true (hverts u.val (Graph.mem_distinctVertices.mpr u.2))

/-- Connected 6-vertex bipartite 2-rung ladder graph of exact maximum degree `3` admitting three
distinct perfect matchings. -/
private abbrev witnessLadder6 : Graph where
  vertices := [0, 1, 2, 3, 4, 5]
  edges := [(0, 1), (2, 3), (4, 5), (0, 3), (2, 1), (2, 5), (4, 3)]

/-- Unconditional non-degenerate witness inhabiting all four decision problems
`ForcingGPMBipartiteMaxDeg 3`, `AntiForcingGPMBipartiteMaxDeg 3`, `ForcingPMBipartiteMaxDeg 3`, and
`AntiForcingPMBipartiteMaxDeg 3` on a connected 6-vertex bipartite graph of exact maximum degree `3`
with multiple perfect matchings. -/
theorem nonvacuity_bipartiteMaxDeg3_problems :
    ∃ (G : Graph) (edges : List (ℕ × ℕ)),
      G.distinctVertices.length = 6 ∧
      G.induced.IsBipartite ∧
      G.induced.maxDegree = 3 ∧
      (∃ M₁ M₂ : G.induced.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧ M₁ ≠ M₂) ∧
      (⟨G, edges, 1⟩ : ForcingGPMInstance) ∈ ForcingGPMBipartiteMaxDeg 3 ∧
      (⟨G, edges, 1⟩ : ForcingGPMInstance) ∈ AntiForcingGPMBipartiteMaxDeg 3 ∧
      (⟨G, 1⟩ : ForcingPMInstance) ∈ ForcingPMBipartiteMaxDeg 3 ∧
      (⟨G, 1⟩ : ForcingPMInstance) ∈ AntiForcingPMBipartiteMaxDeg 3 := by
  let G := witnessLadder6
  let edges1 : List (ℕ × ℕ) := [(0, 3), (2, 1), (4, 5)]
  let edges0 : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5)]
  have hlen : G.distinctVertices.length = 6 := by decide
  have hbip : G.induced.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, by omega⟩) ?_⟩
    rintro ⟨u, hu⟩ ⟨w, hw⟩ hadj
    have hb : G.adjBool u w = true :=
      (Graph.adjBool_eq_true_iff ..).mpr (Graph.induced_adj.mp hadj)
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hu hw
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert hb; decide) |
        (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hle3 : G.induced.maxDegree ≤ 3 := by
    apply G.induced.maxDegree_le_of_forall_degree_le
    rintro ⟨v, hv⟩
    rw [← length_nbrs_eq_degree ⟨v, hv⟩]
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hge3 : 3 ≤ G.induced.maxDegree := by
    let v2 : { v // v ∈ G.vertices } := ⟨2, by simp [G]⟩
    have hdeg2 : G.induced.degree v2 = 3 := by
      rw [← length_nbrs_eq_degree v2]
      decide
    exact hdeg2 ▸ G.induced.degree_le_maxDegree v2
  have hmax3 : G.induced.maxDegree = 3 := le_antisymm hle3 hge3
  have hval1 : IsValidPerfectMatchingInput G edges1 :=
    isValidPerfectMatchingInput_of_checkValidPM (by decide)
  have hval0 : IsValidPerfectMatchingInput G edges0 :=
    isValidPerfectMatchingInput_of_checkValidPM (by decide)
  let M₁ := matchingSubgraph G edges1
  let M₀ := matchingSubgraph G edges0
  let u0 : { v // v ∈ G.vertices } := ⟨0, by decide⟩
  let u1 : { v // v ∈ G.vertices } := ⟨1, by decide⟩
  let u2 : { v // v ∈ G.vertices } := ⟨2, by decide⟩
  let u3 : { v // v ∈ G.vertices } := ⟨3, by decide⟩
  let u4 : { v // v ∈ G.vertices } := ⟨4, by decide⟩
  let u5 : { v // v ∈ G.vertices } := ⟨5, by decide⟩
  have hne_M : M₁ ≠ M₀ := by
    intro heq
    have hadj01 : M₀.Adj u0 u1 := by
      rw [matchingSubgraph_adj]
      exact ⟨Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff ..).mp (by decide)), by decide⟩
    rw [← heq, matchingSubgraph_adj] at hadj01
    rcases hadj01.2 with h | h <;> simp [edges1, u0, u1] at h
  have hnbr_cases : ∀ {a b : { v // v ∈ G.vertices }}, G.induced.Adj a b →
      (a = u0 → b = u1 ∨ b = u3) ∧
      (a = u4 → b = u3 ∨ b = u5) ∧
      (a = u2 → b = u1 ∨ b = u3 ∨ b = u5) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have hab : G.adjBool a b = true :=
      (Graph.adjBool_eq_true_iff ..).mpr (Graph.induced_adj.mp hadj)
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert hab; decide) |
        (refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inr rfl) |
            (exfalso; have hv := congrArg Subtype.val h; dsimp [u0, u2, u4] at hv; omega))
  have hM₁_forced_of_03 : ∀ {N : G.induced.Subgraph}, N.IsPerfectMatching → N.Adj u0 u3 →
      N = M₁ := by
    intro N hN h03
    have hn43 : ¬ N.Adj u4 u3 := by
      intro h43
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hN u3
      have heq := congrArg Subtype.val
        ((huniq _ (N.adj_symm h03)).trans (huniq _ (N.adj_symm h43)).symm)
      dsimp [u0, u4] at heq; omega
    have h45 : N.Adj u4 u5 := by
      obtain ⟨b, hb, -⟩ := Subgraph.isPerfectMatching_iff.mp hN u4
      rcases (hnbr_cases (N.adj_sub hb)).2.1 rfl with rfl | rfl
      · exact (hn43 hb).elim
      · exact hb
    have hn23 : ¬ N.Adj u2 u3 := by
      intro h23
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hN u3
      have heq := congrArg Subtype.val
        ((huniq _ (N.adj_symm h03)).trans (huniq _ (N.adj_symm h23)).symm)
      dsimp [u0, u2] at heq; omega
    have hn25 : ¬ N.Adj u2 u5 := by
      intro h25
      obtain ⟨_, -, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hN u5
      have heq := congrArg Subtype.val
        ((huniq _ (N.adj_symm h45)).trans (huniq _ (N.adj_symm h25)).symm)
      dsimp [u4, u2] at heq; omega
    have h21 : N.Adj u2 u1 := by
      obtain ⟨b, hb, -⟩ := Subgraph.isPerfectMatching_iff.mp hN u2
      rcases (hnbr_cases (N.adj_sub hb)).2.2 rfl with rfl | rfl | rfl
      · exact hb
      · exact (hn23 hb).elim
      · exact (hn25 hb).elim
    refine (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset
      hval1.isPerfectMatching hN ?_).symm
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subgraph.mem_edgeSet, matchingSubgraph_adj] at he
      rcases he.2 with h | h <;> simp only [edges1, List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · have ha : a = u0 := Subtype.ext h1; have hb : b = u3 := Subtype.ext h2
          rw [Subgraph.mem_edgeSet, ha, hb]; exact h03
        · have ha : a = u2 := Subtype.ext h1; have hb : b = u1 := Subtype.ext h2
          rw [Subgraph.mem_edgeSet, ha, hb]; exact h21
        · have ha : a = u4 := Subtype.ext h1; have hb : b = u5 := Subtype.ext h2
          rw [Subgraph.mem_edgeSet, ha, hb]; exact h45
      · rcases h with hp | hp | hp <;> obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        · have ha : a = u3 := Subtype.ext h2; have hb : b = u0 := Subtype.ext h1
          rw [Subgraph.mem_edgeSet, ha, hb]; exact N.adj_symm h03
        · have ha : a = u1 := Subtype.ext h2; have hb : b = u2 := Subtype.ext h1
          rw [Subgraph.mem_edgeSet, ha, hb]; exact N.adj_symm h21
        · have ha : a = u5 := Subtype.ext h2; have hb : b = u4 := Subtype.ext h1
          rw [Subgraph.mem_edgeSet, ha, hb]; exact N.adj_symm h45
  have hF1 : IsForcingSet G.induced M₁ {s(u0, u3)} := by
    refine (PaperLib.SimpleGraph.isForcingSet_iff).mpr
      ⟨hval1.isPerfectMatching, Set.singleton_subset_iff.mpr ?_, fun N hN hsub ↦ ?_⟩
    · rw [Subgraph.mem_edgeSet, matchingSubgraph_adj]
      exact ⟨Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff ..).mp (by decide)), by decide⟩
    · exact hM₁_forced_of_03 hN (hsub (Set.mem_singleton _))
  have hA1 : IsAntiForcingSet G.induced M₁ {s(u0, u1)} := by
    have hed01 : s(u0, u1) ∈ G.induced.edgeSet :=
      Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff ..).mp (by decide))
    have hn01 : s(u0, u1) ∉ M₁.edgeSet := by
      rw [Subgraph.mem_edgeSet, matchingSubgraph_adj]
      rintro ⟨_, h | h⟩ <;> simp [edges1, u0, u1] at h
    refine (PaperLib.SimpleGraph.isAntiForcingSet_iff).mpr
      ⟨hval1.isPerfectMatching, Set.singleton_subset_iff.mpr ⟨hed01, hn01⟩, fun N hN hdisj ↦ ?_⟩
    have hnN01 : ¬ N.Adj u0 u1 := fun h ↦ Set.disjoint_singleton_right.mp hdisj h
    obtain ⟨b, hb, -⟩ := Subgraph.isPerfectMatching_iff.mp hN u0
    rcases (hnbr_cases (N.adj_sub hb)).1 rfl with rfl | rfl
    · exact (hnN01 hb).elim
    · exact hM₁_forced_of_03 hN hb
  have hcardF : ({s(u0, u3)} : Set (Sym2 { v // v ∈ G.vertices })).ncard ≤ 1 :=
    (Set.ncard_singleton _).le
  have hcardA : ({s(u0, u1)} : Set (Sym2 { v // v ∈ G.vertices })).ncard ≤ 1 :=
    (Set.ncard_singleton _).le
  refine ⟨G, edges1, hlen, hbip, hmax3,
    ⟨M₁, M₀, hval1.isPerfectMatching, hval0.isPerfectMatching, hne_M⟩,
    mem_ForcingGPMBipartiteMaxDeg_iff.mpr
      ⟨mem_ForcingGPM_iff.mpr ⟨hval1, ⟨{s(u0, u3)}, hF1, hcardF⟩⟩, hbip, hle3⟩,
    mem_AntiForcingGPMBipartiteMaxDeg_iff.mpr
      ⟨mem_AntiForcingGPM_iff.mpr ⟨hval1, ⟨{s(u0, u1)}, hA1, hcardA⟩⟩, hbip, hle3⟩,
    mem_ForcingPMBipartiteMaxDeg_iff.mpr
      ⟨mem_ForcingPM_iff.mpr ⟨M₁, {s(u0, u3)}, hF1, hcardF⟩, hbip, hle3⟩,
    mem_AntiForcingPMBipartiteMaxDeg_iff.mpr
      ⟨mem_AntiForcingPM_iff.mpr ⟨M₁, {s(u0, u1)}, hA1, hcardA⟩, hbip, hle3⟩⟩

/-- 10-vertex bipartite graph of exact maximum degree `5` whose split vertex `0` has exact
degree `5` and undergoes the full Figure 4 splitting under `deg5To3Graph`. -/
private abbrev witnessSplit5 : Graph where
  vertices := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (2, 6), (3, 7), (4, 8), (5, 9)]

/-- Unconditional non-degenerate witness jointly inhabiting all Section 4 hypotheses (bipartite,
exact maximum degree `5`, an active split vertex `0` with `isSplitVert G 0 = true` of degree `5`,
transformed graph `deg5To3Graph G` bipartite of maximum degree at most `3`, and nonempty gadget
intersection in `cor_forcingset`). -/
theorem nonvacuity_section4_split_degree5 :
    ∃ (G : Graph) (hv0 : 0 ∈ G.vertices) (hs0 : isSplitVert G 0 = true)
      (M' : (deg5To3Graph G).induced.Subgraph)
      (F' : Set (Sym2 { z // z ∈ (deg5To3Graph G).vertices })),
      G.induced.IsBipartite ∧
      G.induced.maxDegree = 5 ∧
      (deg5To3Graph G).induced.IsBipartite ∧
      (deg5To3Graph G).induced.maxDegree ≤ 3 ∧
      IsForcingSet (deg5To3Graph G).induced M' F' ∧
      (F' ∩ gadgetEdgeSet G hv0 hs0).Nonempty := by
  let G := witnessSplit5
  have hv0 : 0 ∈ G.vertices := by decide
  have hs0 : isSplitVert G 0 = true := by decide
  have hbip : G.induced.IsBipartite := by
    let partB : ℕ → Fin 2 := fun v ↦ if v ∈ ([1, 2, 3, 4, 5] : List ℕ) then 1 else 0
    refine ⟨Coloring.mk (fun v ↦ partB v.val) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have hab : G.adjBool a b = true :=
      (Graph.adjBool_eq_true_iff ..).mpr (Graph.induced_adj.mp hadj)
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; revert hab; decide) | (dsimp only [partB]; decide)
  have hle5 : G.induced.maxDegree ≤ 5 := by
    apply G.induced.maxDegree_le_of_forall_degree_le
    rintro ⟨v, hv⟩
    rw [← length_nbrs_eq_degree ⟨v, hv⟩]
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; decide)
  have hge5 : 5 ≤ G.induced.maxDegree := by
    have hdeg0 : G.induced.degree ⟨0, hv0⟩ = 5 := by
      rw [← length_nbrs_eq_degree ⟨0, hv0⟩]
      dsimp only; decide
    exact hdeg0 ▸ G.induced.degree_le_maxDegree ⟨0, hv0⟩
  have hmax5 : G.induced.maxDegree = 5 := le_antisymm hle5 hge5
  let edgesM : List (ℕ × ℕ) := [(0, 1), (2, 6), (3, 7), (4, 8), (5, 9)]
  have hvalM : IsValidPerfectMatchingInput G edgesM :=
    isValidPerfectMatchingInput_of_checkValidPM (by decide)
  let M' := liftDegPM G (matchingSubgraph G edgesM)
  have hM' : M'.IsPerfectMatching := isPerfectMatching_liftDegPM hvalM.isPerfectMatching
  obtain ⟨hbip', hdeg3'⟩ := lem_5to3_bipartite hbip hle5
  obtain ⟨⟨s, hs_lt⟩, ⟨hext, _⟩, -⟩ := lem_prop_M_2 hM' hv0 hs0
  have he_gad : s(copyVert hv0 hs0 s hs_lt, extPortVert hv0 s hs_lt) ∈ gadgetEdgeSet G hv0 hs0 := by
    refine mem_gadgetEdgeSet_iff.mpr ⟨M'.adj_sub hext, copyVert hv0 hs0 s hs_lt,
      Sym2.mem_mk_left _ _, ?_⟩
    have hd := (isSplitVert_eq_true_iff.mp hs0).2
    rw [copyVert_val]; dsimp [copyV]; omega
  have hF' : IsForcingSet (deg5To3Graph G).induced M' M'.edgeSet :=
    (PaperLib.SimpleGraph.isForcingSet_iff).mpr
      ⟨hM', Set.Subset.rfl, fun M'' hM'' hsub ↦
        (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset hM' hM'' hsub).symm⟩
  exact ⟨G, hv0, hs0, M', M'.edgeSet, hbip, hmax5, hbip', hdeg3', hF',
    ⟨s(copyVert hv0 hs0 s hs_lt, extPortVert hv0 s hs_lt), hext, he_gad⟩⟩

end Papers.arxiv_2608_18617
