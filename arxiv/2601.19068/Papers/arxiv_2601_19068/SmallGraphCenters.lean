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

public import Papers.arxiv_2601_19068.FourEdgeAvoidance
public import Papers.arxiv_2601_19068.SubgraphExtensions

/-!
# Concrete Center Counts, Induced Density Helpers, and `P_2` Extraction and Extension

This module provides concrete `1`-center, `2`-center, and center-pair characterizations for `P_2`,
`P_3`, `C_3`, `L_{15}`, `L_{11}`, `L_{12}`, `L_8`, and `L_{13}`, induced-subhypergraph density and
center-pair monotonicity helpers, and `P_2` extraction and `1`-step extension lemmas under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.isCenter_loosePath_two_iff`, `centerPairs_loosePath_two_eq`,
  `card_centerPairs_loosePath_two`, `centerPairs_loosePath_three_eq`,
  `card_centerPairs_loosePath_three`, `centerPairs_looseCycle_three_eq`,
  `card_centerPairs_looseCycle_three`: concrete center and center-pair counts for `P_2`,
  `P_3`, and `C_3`.
- `Papers.arxiv_2601_19068.not_isCenter_graphL15`, `centerPairs_graphL15_eq_empty`,
  `not_isCenter_graphL11`, `centerPairs_graphL11_eq`, `twoCenters_graphL11_eq`,
  `not_isCenter_graphL12`, `centerPairs_graphL12_eq`, `twoCenters_graphL12_eq`,
  `not_isCenter_graphL8`, `centerPairs_graphL8_eq`, `twoCenters_graphL8_eq`,
  `not_isCenter_graphL13`, `centerPairs_graphL13_eq`, `twoCenters_graphL13_eq`:
  concrete `1`-center, center-pair, and `2`-center characterizations for `L_{15}`, `L_{11}`,
  `L_{12}`, `L_8`, and `L_{13}`.
- `Papers.arxiv_2601_19068.card_centerPairs_restrict_le_of_isEmbed`,
  `edges_induce_loosePath_two_eq`, `card_edges_induce_loosePath_two_eq_two`,
  `edges_induce_looseCycle_three_subset`, `card_edges_induce_looseCycle_three_le_four`,
  `card_incEdgesAt_two_looseCycle_three_le_of_card_four`,
  `card_incEdgesAt_two_looseCycle_three_compl_le`, `card_edges_induce_le_seven_of_card_eq_seven`:
  induced-subhypergraph density and center-pair monotonicity helpers.
- `Papers.arxiv_2601_19068.exists_isEmbed_loosePath_two_of_not_isStarSubgraph`,
  `embeds_p3_or_c3_of_p2_add_edge`: `P_2` extraction from non-star connected linear `3`-graphs
  and `P_3`/`C_3` extension by an `f 2`-avoiding edge.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 713–1052: center/center-pair/`2`-center counts for `L_{11}`, `L_{12}`,
    `L_8`, `L_{13}` and `7`-vertex induced edge bound.
  - Lines 1118–1311: `P_2` and `C_3` center-pair counts, `C_3` induced and `E_2`
    bounds, and `L_{15}` center characterization.
  - Lines 1313–1496: `P_3` center-pair count, `P_2` extraction from non-star
    components, and `P_3`/`C_3` extension from `P_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Finite-Model Helpers for Center Pairs and `2`-Centers -/

section ConcreteCenterHelpers

private def allPairsFin (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (i < ·)).map fun j ↦ ({i, j} : Finset (Fin n))

private lemma mem_allPairsFin_iff {n : ℕ} {p : Finset (Fin n)} :
    p ∈ allPairsFin n ↔ #p = 2 := by
  simp only [allPairsFin, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨_, _, hij, h⟩ ↦ h ▸ card_pair (ne_of_lt hij), fun hcard ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm b a⟩

private lemma isCenterPair_iff_card_inter_eq_one {V : Type*} [DecidableEq V]
    {U : UniformHypergraph 3 V} {p : Finset V} :
    IsCenterPair U p ↔ #p = 2 ∧ ∀ e ∈ U.edges, #(e ∩ p) = 1 := by
  refine ⟨fun hp ↦ ⟨(isCenterPair_def U p).mp hp |>.1,
      fun e he ↦ card_inter_eq_one_of_isCenterPair hp he⟩,
    fun ⟨hcard, hinter⟩ ↦ (isCenterPair_def U p).mpr ⟨hcard, fun x hx y hy hxy hadj ↦ ?_,
      fun e he ↦ card_pos.mp (by rw [hinter e he]; decide)⟩⟩
  rcases hadj with ⟨s, hs, hxs, hys⟩
  rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
  have hsub : ({x, y} : Finset V) ⊆ e ∩ p := insert_subset_iff.mpr
    ⟨mem_inter.mpr ⟨hxs, hx⟩, singleton_subset_iff.mpr (mem_inter.mpr ⟨hys, hy⟩)⟩
  have hle := card_le_card hsub
  rw [card_pair hxy, hinter e he] at hle; omega

private lemma centerPairs_eq_of_list {n : ℕ} {U : UniformHypergraph 3 (Fin n)}
    (L : List (Finset (Fin n))) (hEdges : U.edges = L.toFinset)
    (S : Finset (Finset (Fin n)))
    (hcheck : ((allPairsFin n).filter fun p ↦ L.all fun e ↦ decide (#(e ∩ p) = 1)).toFinset = S) :
    centerPairs U = S := by
  rw [← hcheck]; ext p
  rw [mem_centerPairs_iff, isCenterPair_iff_card_inter_eq_one, List.mem_toFinset, List.mem_filter,
    mem_allPairsFin_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [List.all_eq_true, decide_eq_true_eq, hEdges, List.mem_toFinset]

private def hasP3StartBool {n : ℕ} (L : List (Finset (Fin n))) (v : Fin n) : Bool :=
  L.any fun e₀ ↦ decide (v ∈ e₀) &&
    L.any fun e₁ ↦ !(decide (v ∈ e₁)) && decide (#(e₀ ∩ e₁) = 1) &&
      L.any fun e₂ ↦ decide (#(e₁ ∩ e₂) = 1) && decide (Disjoint e₀ e₂)

private lemma sdiff_pair_exists {α : Type*} [DecidableEq α] {e : Finset α} (he : #e = 3)
    {a b : α} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) :
    ∃ c ∈ e, c ≠ a ∧ c ≠ b ∧ e = {a, b, c} := by
  have hsub : ({a, b} : Finset α) ⊆ e :=
    insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hsub, he, card_pair hab])
  have hc_m := mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hc_m.2 (h ▸ mem_insert_self _ _)
  have hcb : c ≠ b := fun h ↦ hc_m.2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
  refine ⟨c, hc_m.1, hca, hcb, (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc_m.1⟩⟩)
    (by rw [he, card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm])).symm⟩

private lemma hasP3StartBool_iff_not_isKCenter_two {n : ℕ} {U : UniformHypergraph 3 (Fin n)}
    {L : List (Finset (Fin n))} (hEdges : U.edges = L.toFinset) (v : Fin n) :
    hasP3StartBool L v = true ↔ ¬ IsKCenter U 2 v := by
  rw [isKCenter_iff_not_succ]; push Not
  constructor
  · intro h
    simp only [hasP3StartBool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ⟨e₀, he₀L, hve₀, e₁, he₁L, ⟨hv_not₁, h01⟩, e₂, he₂L, h12, hdisj02⟩
    have he₀ : e₀ ∈ U.edges := hEdges ▸ List.mem_toFinset.mpr he₀L
    have he₁ : e₁ ∈ U.edges := hEdges ▸ List.mem_toFinset.mpr he₁L
    have he₂ : e₂ ∈ U.edges := hEdges ▸ List.mem_toFinset.mpr he₂L
    obtain ⟨x₂, hx₂_eq⟩ := card_eq_one.mp h01
    have hx₂₀ := (mem_inter.mp (hx₂_eq ▸ mem_singleton_self x₂)).1
    have hx₂₁ := (mem_inter.mp (hx₂_eq ▸ mem_singleton_self x₂)).2
    have hvx₂ : v ≠ x₂ := fun h ↦ hv_not₁ (h ▸ hx₂₁)
    obtain ⟨x₄, hx₄_eq⟩ := card_eq_one.mp h12
    have hx₄₁ := (mem_inter.mp (hx₄_eq ▸ mem_singleton_self x₄)).1
    have hx₄₂ := (mem_inter.mp (hx₄_eq ▸ mem_singleton_self x₄)).2
    have hx₂₄ : x₂ ≠ x₄ := fun h ↦ disjoint_left.mp hdisj02 hx₂₀ (h ▸ hx₄₂)
    obtain ⟨x₁, hx₁₀, hx₁v, hx₁₂, he₀_eq⟩ := sdiff_pair_exists (U.edge_card e₀ he₀) hve₀ hx₂₀ hvx₂
    obtain ⟨x₃, hx₃₁, hx₃₂, hx₃₄, he₁_eq⟩ := sdiff_pair_exists (U.edge_card e₁ he₁) hx₂₁ hx₄₁ hx₂₄
    obtain ⟨x₅, x₆, hx₅₆, hx₅₆_eq⟩ := card_eq_two.mp (show #(e₂ \ {x₄}) = 2 by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx₄₂), U.edge_card e₂ he₂,
        card_singleton])
    have hx₅_m := mem_sdiff.mp (hx₅₆_eq ▸ mem_insert_self x₅ {x₆})
    have hx₆_m := mem_sdiff.mp (hx₅₆_eq ▸ mem_insert_of_mem (mem_singleton_self x₆))
    have hx₅₂ := hx₅_m.1; have hx₆₂ := hx₆_m.1
    have hx₅₄ : x₅ ≠ x₄ := mem_singleton.not.mp hx₅_m.2
    have hx₆₄ : x₆ ≠ x₄ := mem_singleton.not.mp hx₆_m.2
    have h01u : ∀ z ∈ e₀, z ∈ e₁ → z = x₂ := fun z a b ↦
      mem_singleton.mp (hx₂_eq ▸ mem_inter.mpr ⟨a, b⟩)
    have h12u : ∀ z ∈ e₁, z ∈ e₂ → z = x₄ := fun z a b ↦
      mem_singleton.mp (hx₄_eq ▸ mem_inter.mpr ⟨a, b⟩)
    have hnd : ([v, x₁, x₂, x₃, x₄, x₅, x₆] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hx₁v.symm, hvx₂, fun h ↦ hv_not₁ (h ▸ hx₃₁), fun h ↦ hv_not₁ (h ▸ hx₄₁),
          fun h ↦ disjoint_left.mp hdisj02 hve₀ (h ▸ hx₅₂),
          fun h ↦ disjoint_left.mp hdisj02 hve₀ (h ▸ hx₆₂)⟩,
        ⟨hx₁₂, fun h ↦ hx₁₂ (h01u _ hx₁₀ (h ▸ hx₃₁)), fun h ↦ hx₁₂ (h01u _ hx₁₀ (h ▸ hx₄₁)),
          fun h ↦ disjoint_left.mp hdisj02 hx₁₀ (h ▸ hx₅₂),
          fun h ↦ disjoint_left.mp hdisj02 hx₁₀ (h ▸ hx₆₂)⟩,
        ⟨hx₃₂.symm, hx₂₄, fun h ↦ hx₂₄ (h12u _ hx₂₁ (h ▸ hx₅₂)),
          fun h ↦ hx₂₄ (h12u _ hx₂₁ (h ▸ hx₆₂))⟩,
        ⟨hx₃₄, fun h ↦ hx₃₄ (h12u _ hx₃₁ (h ▸ hx₅₂)), fun h ↦ hx₃₄ (h12u _ hx₃₁ (h ▸ hx₆₂))⟩,
        ⟨hx₅₄.symm, hx₆₄.symm⟩, hx₅₆⟩
    have he₂_eq : ({x₄, x₅, x₆} : Finset (Fin n)) = e₂ := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hx₄₂, insert_subset_iff.mpr ⟨hx₅₂, singleton_subset_iff.mpr hx₆₂⟩⟩)
      (by rw [U.edge_card e₂ he₂, card_insert_of_notMem (by simp [hx₅₄.symm, hx₆₄.symm]),
        card_pair hx₅₆])
    refine ⟨fun i ↦ [v, x₁, x₂, x₃, x₄, x₅, x₆][i.1],
      (isLinearPathSeq_def U 3 _).mpr ⟨fun_inj_of_nodup rfl hnd, fun j ↦ ?_⟩, rfl⟩
    fin_cases j
    · simpa [he₀_eq, triple_perm_021] using he₀
    · simpa [he₁_eq, triple_perm_021] using he₁
    · simpa [he₂_eq] using he₂
  · rintro ⟨w, hw, hw0⟩
    rcases (isLinearPathSeq_def U 3 w).mp hw with ⟨hwinj, hwedge⟩
    have h01 : ({w 0, w 1, w 2} : Finset (Fin n)) ∩ {w 2, w 3, w 4} = {w 2} := by
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ by
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
          all_goals first | rfl | exact absurd (hwinj h) (by decide),
        fun h ↦ h ▸ ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
    have h12 : ({w 2, w 3, w 4} : Finset (Fin n)) ∩ {w 4, w 5, w 6} = {w 4} := by
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ by
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
          all_goals first | rfl | exact absurd (hwinj h) (by decide),
        fun h ↦ h ▸ ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
    have hdisj02 : Disjoint ({w 0, w 1, w 2} : Finset (Fin n)) {w 4, w 5, w 6} := by
      rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
        exact absurd (hwinj h) (by decide)
    have hv_not₁ : v ∉ ({w 2, w 3, w 4} : Finset (Fin n)) := fun hv ↦ by
      rw [← hw0] at hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h <;> exact absurd (hwinj h) (by decide)
    simp only [hasP3StartBool, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨{w 0, w 1, w 2}, List.mem_toFinset.mp (hEdges ▸ hwedge 0), hw0 ▸ by simp,
      {w 2, w 3, w 4}, List.mem_toFinset.mp (hEdges ▸ hwedge 1),
      ⟨hv_not₁, by rw [h01, card_singleton]⟩, {w 4, w 5, w 6},
      List.mem_toFinset.mp (hEdges ▸ hwedge 2), by rw [h12, card_singleton], hdisj02⟩

private lemma twoCenters_eq_of_list {n : ℕ} {U : UniformHypergraph 3 (Fin n)}
    (L : List (Finset (Fin n))) (hEdges : U.edges = L.toFinset) (S : Finset (Fin n))
    (hcheck : ((List.finRange n).filter fun v ↦ !(hasP3StartBool L v)).toFinset = S) :
    twoCenters U = S := by
  rw [← hcheck]; ext v
  rw [mem_twoCenters_iff, List.mem_toFinset, List.mem_filter, Bool.not_eq_true']
  simp only [List.mem_finRange, true_and, ← Bool.not_eq_true]
  exact (hasP3StartBool_iff_not_isKCenter_two hEdges v).not_left.symm

end ConcreteCenterHelpers

/-! ### 2. Concrete Center, `2`-Center, and Center-Pair Characterizations -/

section ConcreteSmallGraphs

/-- `2` is the unique `1`-center of `loosePath 3 2`. -/
theorem isCenter_loosePath_two_iff (v : Fin (1 + (3 - 1) * 2)) :
    IsCenter (loosePath 3 2) v ↔ v = 2 := by
  rw [isCenter_iff_forall_mem_edges
    (isLinear_toHypergraph_iff.mp (isLooseHypertree_loosePath (by decide) 2).isLinear)
    (isConnected_loosePath_three 2), edges_loosePath_two]
  fin_cases v <;> decide

/-- The center pairs of `loosePath 3 2` are `{0, 3}`, `{0, 4}`, `{1, 3}`, and `{1, 4}`. -/
theorem centerPairs_loosePath_two_eq :
    centerPairs (loosePath 3 2) = {{0, 3}, {0, 4}, {1, 3}, {1, 4}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}]
    (by rw [edges_loosePath_two]; simp) _ (by decide)

/-- `loosePath 3 2` has `4` center pairs. -/
theorem card_centerPairs_loosePath_two : #(centerPairs (loosePath 3 2)) = 4 := by
  rw [centerPairs_loosePath_two_eq]; decide

/-- The center pairs of `loosePath 3 3` are `{0, 4}`, `{1, 4}`, `{2, 5}`, and `{2, 6}`. -/
theorem centerPairs_loosePath_three_eq :
    centerPairs (loosePath 3 3) = {{0, 4}, {1, 4}, {2, 5}, {2, 6}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}]
    (by rw [edges_loosePath_three]; simp) _ (by decide)

/-- `loosePath 3 3` has `4` center pairs. -/
theorem card_centerPairs_loosePath_three : #(centerPairs (loosePath 3 3)) = 4 := by
  rw [centerPairs_loosePath_three_eq]; decide

/-- The center pairs of `looseCycle 3 3` are `{0, 3}`, `{1, 4}`, and `{2, 5}`. -/
theorem centerPairs_looseCycle_three_eq :
    centerPairs (looseCycle 3 3) = {{0, 3}, {1, 4}, {2, 5}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {4, 5, 0}]
    (by rw [edges_looseCycle_three]; simp) _ (by decide)

/-- `looseCycle 3 3` has `3` center pairs. -/
theorem card_centerPairs_looseCycle_three :
    #(centerPairs (looseCycle 3 3)) = 3 := by
  rw [centerPairs_looseCycle_three_eq]; decide

/-- `graphL15` has no `1`-center. -/
theorem not_isCenter_graphL15 (v : Fin 7) : ¬ IsCenter graphL15 v := by
  rw [isCenter_iff_forall_mem_edges isLinear_graphL15 isConnected_graphL15, edges_graphL15]
  fin_cases v <;> decide

/-- `graphL15` has no center pairs. -/
theorem centerPairs_graphL15_eq_empty : centerPairs graphL15 = ∅ :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}]
    (by rw [edges_graphL15]; simp) _ (by decide)

/-- `graphL11` has no `1`-center. -/
theorem not_isCenter_graphL11 (v : Fin 8) : ¬ IsCenter graphL11 v := by
  rw [isCenter_iff_forall_mem_edges isLinear_graphL11 isConnected_graphL11, edges_graphL11]
  fin_cases v <;> decide

/-- The unique center pair of `graphL11` is `{0, 3}`. -/
theorem centerPairs_graphL11_eq : centerPairs graphL11 = {{0, 3}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}]
    (by rw [edges_graphL11]; simp) _ (by decide)

/-- The `2`-centers of `graphL11` are `{0, 1, 5}`. -/
theorem twoCenters_graphL11_eq : twoCenters graphL11 = {0, 1, 5} :=
  twoCenters_eq_of_list [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}]
    (by rw [edges_graphL11]; simp) _ (by decide)

/-- `graphL12` has no `1`-center. -/
theorem not_isCenter_graphL12 (v : Fin 8) : ¬ IsCenter graphL12 v := by
  rw [isCenter_iff_forall_mem_edges isLinear_graphL12 isConnected_graphL12, edges_graphL12]
  fin_cases v <;> decide

/-- The unique center pair of `graphL12` is `{1, 4}`. -/
theorem centerPairs_graphL12_eq : centerPairs graphL12 = {{1, 4}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}]
    (by rw [edges_graphL12]; simp) _ (by decide)

/-- The `2`-centers of `graphL12` are `{0, 1, 2}`. -/
theorem twoCenters_graphL12_eq : twoCenters graphL12 = {0, 1, 2} :=
  twoCenters_eq_of_list [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}]
    (by rw [edges_graphL12]; simp) _ (by decide)

/-- `graphL8` has no `1`-center. -/
theorem not_isCenter_graphL8 (v : Fin 9) : ¬ IsCenter graphL8 v := by
  rw [isCenter_iff_forall_mem_edges isLinear_graphL8 isConnected_graphL8, edges_graphL8]
  fin_cases v <;> decide

/-- The center pairs of `graphL8` are `{0, 4}` and `{1, 4}`. -/
theorem centerPairs_graphL8_eq : centerPairs graphL8 = {{0, 4}, {1, 4}} :=
  centerPairs_eq_of_list [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}]
    (by rw [edges_graphL8]; simp) _ (by decide)

/-- The `2`-centers of `graphL8` are `{2, 3, 4}`. -/
theorem twoCenters_graphL8_eq : twoCenters graphL8 = {2, 3, 4} :=
  twoCenters_eq_of_list [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}]
    (by rw [edges_graphL8]; simp) _ (by decide)

/-- `graphL13` has no `1`-center. -/
theorem not_isCenter_graphL13 (v : Fin 9) : ¬ IsCenter graphL13 v := by
  rw [isCenter_iff_forall_mem_edges isLinear_graphL13 isConnected_graphL13, edges_graphL13]
  fin_cases v <;> decide

/-- `graphL13` has no center pairs. -/
theorem centerPairs_graphL13_eq : centerPairs graphL13 = ∅ :=
  centerPairs_eq_of_list [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}]
    (by rw [edges_graphL13]; simp) _ (by decide)

/-- The `2`-centers of `graphL13` are `{0, 1, 2}`. -/
theorem twoCenters_graphL13_eq : twoCenters graphL13 = {0, 1, 2} :=
  twoCenters_eq_of_list [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}]
    (by rw [edges_graphL13]; simp) _ (by decide)

end ConcreteSmallGraphs

/-! ### 3. Induced-Subhypergraph Density and Center-Pair Monotonicity Helpers -/

section InducedDensity

private noncomputable def embedEquiv {U V : Type*} [Fintype U] [DecidableEq V] (f : U → V)
    (hinj : Function.Injective f) : U ≃ ↥(Finset.univ.image f) :=
  Equiv.ofBijective (fun u ↦ ⟨f u, mem_image_of_mem f (mem_univ u)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun q ↦ by
      rcases mem_image.mp q.2 with ⟨u, _, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩

private lemma isCenterPair_of_edges_subset {U : Type*} [DecidableEq U]
    {F H : UniformHypergraph 3 U} (hsub : F.edges ⊆ H.edges) {p : Finset U}
    (hp : IsCenterPair H p) : IsCenterPair F p := by
  rw [isCenterPair_def] at hp ⊢
  refine ⟨hp.1, fun x hx y hy hxy hadj ↦ hp.2.1 x hx y hy hxy ?_,
    fun e he ↦ hp.2.2 e (hsub he)⟩
  rcases hadj with ⟨s, hs, hxs, hys⟩
  rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
  exact ⟨_, coe_mem_toHypergraph_edgeSet.mpr (hsub he), hxs, hys⟩

/-- Restricting a `3`-graph `G` to the image of an embedding `F.IsEmbed G f` can only decrease the
number of center pairs: `#(centerPairs (G.restrict (Finset.univ.image f))) ≤ #(centerPairs F)`. -/
theorem card_centerPairs_restrict_le_of_isEmbed {U V : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] {F : UniformHypergraph 3 U} {G : UniformHypergraph 3 V}
    {f : U → V} (hf : F.IsEmbed G f) :
    #(centerPairs (G.restrict (Finset.univ.image f))) ≤ #(centerPairs F) := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  let S := Finset.univ.image f
  let φ := embedEquiv f hinj
  let H' : UniformHypergraph 3 U := (G.restrict S).mapEquiv φ.symm
  have hsub : F.edges ⊆ H'.edges := fun e he ↦ by
    rw [mem_mapEquiv_edges_iff, Equiv.symm_symm, mem_edges_restrict_iff]
    change (e.map φ.toEmbedding).map (Function.Embedding.subtype _) ∈ G.edges
    rw [Finset.map_map, Finset.map_eq_image]
    exact hhom.image_mem he
  rw [Iso.card_centerPairs_eq (isoMapEquiv φ.symm (G.restrict S))]
  exact card_le_card fun p hp ↦
    mem_centerPairs_iff.mpr (isCenterPair_of_edges_subset hsub (mem_centerPairs_iff.mp hp))

/-- In a linear `3`-graph `G`, the subhypergraph induced on an embedded `P_2` has no extra
edges. -/
theorem edges_induce_loosePath_two_eq {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {f : Fin 5 → V} (hf : (loosePath 3 2).IsEmbed G f) :
    (G.induce (Finset.univ.image f)).edges = {{f 0, f 1, f 2}, {f 2, f 3, f 4}} := by
  rcases isEmbed_iff.mp hf with ⟨_, hhom⟩
  have he0F : ({0, 1, 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  have he1F : ({2, 3, 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
    rw [edges_loosePath_two]; simp
  have he0G : ({f 0, f 1, f 2} : Finset V) ∈ G.edges := by
    simpa [image_insert] using hhom.image_mem he0F
  have he1G : ({f 2, f 3, f 4} : Finset V) ∈ G.edges := by
    simpa [image_insert] using hhom.image_mem he1F
  have hsub_mem : ∀ {a b c : Fin 5}, ({f a, f b, f c} : Finset V) ∈ G.edges →
      ({f a, f b, f c} : Finset V) ∈ (G.induce (Finset.univ.image f)).edges := fun hG ↦
    mem_induce_edges_iff.mpr ⟨hG, fun v hv ↦ by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)⟩
  ext e; rw [mem_insert, mem_singleton]
  refine ⟨fun he ↦ ?_, fun h ↦ h.elim (· ▸ hsub_mem he0G) (· ▸ hsub_mem he1G)⟩
  rcases mem_induce_edges_iff.mp he with ⟨heG, heU⟩
  by_contra hneither; push Not at hneither
  have hle0 := isLinear_iff_card_inter_le_one.mp hlin heG he0G hneither.1
  have hle1 := isLinear_iff_card_inter_le_one.mp hlin heG he1G hneither.2
  have hU_eq : Finset.univ.image f = ({f 0, f 1, f 2} : Finset V) ∪ {f 2, f 3, f 4} := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
      fun h ↦ by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩⟩
  have he_sub : e ⊆ (e ∩ {f 0, f 1, f 2}) ∪ (e ∩ {f 2, f 3, f 4}) := by
    rw [← inter_union_distrib_left, ← hU_eq]; exact subset_inter Subset.rfl heU
  have hcard3 := (card_le_card he_sub).trans (card_union_le _ _)
  rw [G.edge_card e heG] at hcard3; omega

/-- The subhypergraph induced on an embedded `P_2` in a linear `3`-graph has exactly `2` edges. -/
theorem card_edges_induce_loosePath_two_eq_two {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) :
    #(G.induce (Finset.univ.image f)).edges = 2 := by
  rw [edges_induce_loosePath_two_eq hlin hf]
  have hne : ({f 0, f 1, f 2} : Finset V) ≠ {f 2, f 3, f 4} := fun h ↦ by
    have h0 : f 0 ∈ ({f 2, f 3, f 4} : Finset V) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at h0
    rcases h0 with h0 | h0 | h0 <;> exact absurd ((isEmbed_iff.mp hf).1 h0) (by decide)
  exact card_pair hne

/-- In a linear `3`-graph `G`, the only edges induced on an embedded `C_3` are the three cycle
edges and possibly `{f 1, f 3, f 5}`. -/
theorem edges_induce_looseCycle_three_subset {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f) :
    (G.induce (Finset.univ.image f)).edges ⊆
      {{f 0, f 1, f 2}, {f 2, f 3, f 4}, {f 4, f 5, f 0}, {f 1, f 3, f 5}} := by
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have hmem : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges →
      ({f a, f b, f c} : Finset V) ∈ G.edges := fun a b c h ↦ by
    simpa [image_insert] using hhom.image_mem h
  have he1G := hmem 0 1 2 (by rw [edges_looseCycle_three]; simp)
  have he2G := hmem 2 3 4 (by rw [edges_looseCycle_three]; simp)
  have he3G := hmem 4 5 0 (by rw [edges_looseCycle_three]; simp)
  intro e he; rcases mem_induce_edges_iff.mp he with ⟨heG, heU⟩
  simp only [mem_insert, mem_singleton]
  by_cases h1 : e = {f 0, f 1, f 2}; · exact Or.inl h1
  by_cases h2 : e = {f 2, f 3, f 4}; · exact Or.inr (Or.inl h2)
  by_cases h3 : e = {f 4, f 5, f 0}; · exact Or.inr (Or.inr (Or.inl h3))
  have hno2 : ∀ {a b c : Fin 6}, ({f a, f b, f c} : Finset V) ∈ G.edges →
      e ≠ {f a, f b, f c} → ∀ {x y : Fin 6}, x ≠ y →
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → f x ∈ e → f y ∉ e :=
    fun {a b c} he₀ hne {x y} hxy hx hy hfx hfy ↦ hne <|
      hlin.eq_of_pair_subset heG he₀ (hinj.ne hxy) hfx hfy
        (by rcases hx with rfl | rfl | rfl <;> simp) (by rcases hy with rfl | rfl | rfl <;> simp)
  have card2 : ∀ {a b : Fin 6}, (∀ i : Fin 6, f i ∈ e → i = a ∨ i = b) → False := fun {a b} h ↦ by
    have hsub : e ⊆ {f a, f b} := fun v hv ↦ by
      rcases mem_image.mp (heU hv) with ⟨i, _, rfl⟩; rcases h i hv with rfl | rfl <;> simp
    have hle : #({f a, f b} : Finset V) ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
    have hcard := (card_le_card hsub).trans hle
    rw [G.edge_card e heG] at hcard; omega
  have hf0 : f 0 ∉ e := fun h0 ↦ card2 (a := 0) (b := 3) fun i hi ↦ by
    fin_cases i
    · exact Or.inl rfl
    · exact absurd hi (hno2 he1G h1 (by decide) (by simp) (by simp) h0)
    · exact absurd hi (hno2 he1G h1 (by decide) (by simp) (by simp) h0)
    · exact Or.inr rfl
    · exact absurd hi (hno2 he3G h3 (by decide) (by simp) (by simp) h0)
    · exact absurd hi (hno2 he3G h3 (by decide) (by simp) (by simp) h0)
  have hf2 : f 2 ∉ e := fun h2' ↦ card2 (a := 2) (b := 5) fun i hi ↦ by
    fin_cases i
    · exact absurd hi hf0
    · exact absurd hi (hno2 he1G h1 (by decide) (by simp) (by simp) h2')
    · exact Or.inl rfl
    · exact absurd hi (hno2 he2G h2 (by decide) (by simp) (by simp) h2')
    · exact absurd hi (hno2 he2G h2 (by decide) (by simp) (by simp) h2')
    · exact Or.inr rfl
  have hf4 : f 4 ∉ e := fun h4' ↦ card2 (a := 4) (b := 1) fun i hi ↦ by
    fin_cases i
    · exact absurd hi hf0
    · exact Or.inr rfl
    · exact absurd hi hf2
    · exact absurd hi (hno2 he2G h2 (by decide) (by simp) (by simp) h4')
    · exact Or.inl rfl
    · exact absurd hi (hno2 he3G h3 (by decide) (by simp) (by simp) h4')
  refine Or.inr (Or.inr (Or.inr (eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_)))
  · rcases mem_image.mp (heU hv) with ⟨i, _, rfl⟩
    fin_cases i <;> dsimp only at hv <;>
      first | exact absurd hv hf0 | exact absurd hv hf2 | exact absurd hv hf4 | simp
  · rw [G.edge_card e heG]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

/-- The subhypergraph induced on an embedded `C_3` in a linear `3`-graph has at most `4` edges. -/
theorem card_edges_induce_looseCycle_three_le_four {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f) :
    #(G.induce (Finset.univ.image f)).edges ≤ 4 :=
  (card_le_card (edges_induce_looseCycle_three_subset hlin hf)).trans <|
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

private lemma injOn_inter_of_isLinear {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (S : Finset V) :
    Set.InjOn (fun e ↦ e ∩ S) (incEdgesAt G S 2 : Set (Finset V)) := fun e₁ h₁ e₂ h₂ hEq ↦ by
  rw [mem_coe, mem_incEdgesAt_iff] at h₁ h₂
  obtain ⟨x, y, hxy, hxy_eq⟩ := card_eq_two.mp h₁.2
  have hx₁ : x ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_self x {y}
  have hy₁ : y ∈ e₁ ∩ S := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self y)
  dsimp only at hEq
  have hx₂ : x ∈ e₂ ∩ S := hEq ▸ hx₁; have hy₂ : y ∈ e₂ ∩ S := hEq ▸ hy₁
  exact hlin.eq_of_pair_subset h₁.1 h₂.1 hxy
    (mem_inter.mp hx₁).1 (mem_inter.mp hy₁).1 (mem_inter.mp hx₂).1 (mem_inter.mp hy₂).1

private lemma injOn_subtype_inter_of_isLinear {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (S : Finset V) :
    Set.InjOn (fun e ↦ (e ∩ S).subtype (· ∈ S)) (incEdgesAt G S 2 : Set (Finset V)) :=
  fun e₁ h₁ e₂ h₂ hEq ↦ injOn_inter_of_isLinear hlin S h₁ h₂ <| by
    have hmap := congrArg (Finset.map (Function.Embedding.subtype (· ∈ S))) hEq
    have hm : ∀ e : Finset V,
        ((e ∩ S).subtype (· ∈ S)).map (Function.Embedding.subtype _) = e ∩ S := fun e ↦ by
      ext v; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, (mem_inter.mp hv).2, hv, rfl⟩⟩
    rwa [hm e₁, hm e₂] at hmap

private lemma c3_inter_pair_cases {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {f : Fin 6 → V} (hf : (looseCycle 3 3).IsEmbed G f)
    {e : Finset V} (he : e ∈ incEdgesAt G (Finset.univ.image f) 2) :
    ∃ i j : Fin 6, i < j ∧ e ∩ Finset.univ.image f = {f i, f j} ∧
      (i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
       i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 5 ∨ i = 3 ∧ j = 5) := by
  rcases isEmbed_iff.mp hf with ⟨_, hhom⟩
  rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc2⟩
  obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp hc2
  have hu_m := huv_eq ▸ mem_insert_self u {v}
  have hv_m := huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  obtain ⟨i₀, _, hi₀⟩ := mem_image.mp (mem_inter.mp hu_m).2
  obtain ⟨j₀, _, hj₀⟩ := mem_image.mp (mem_inter.mp hv_m).2
  subst hi₀ hj₀
  have hij_ne : i₀ ≠ j₀ := fun h ↦ huv (congrArg f h)
  have hno_two : ∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges →
      i₀ ∈ ({a, b, c} : Finset (Fin 6)) → j₀ ∈ ({a, b, c} : Finset (Fin 6)) → False :=
    fun a b c he₀ hi hj ↦ by
      have hne : e ≠ ({a, b, c} : Finset (Fin 6)).image f := fun h ↦ by
        have hc3 := G.edge_card e heG
        rw [h, inter_eq_left.mpr (image_subset_image (subset_univ _))] at hc2
        rw [h] at hc3; omega
      exact hne (hlin.eq_of_pair_subset heG (hhom.image_mem he₀) huv
        (mem_inter.mp hu_m).1 (mem_inter.mp hv_m).1
        (mem_image_of_mem f hi) (mem_image_of_mem f hj))
  have hcheck : ∀ i j : Fin 6, i < j →
      (∀ a b c : Fin 6, ({a, b, c} : Finset (Fin 6)) ∈ (looseCycle 3 3).edges →
        ¬ (i ∈ ({a, b, c} : Finset (Fin 6)) ∧ j ∈ ({a, b, c} : Finset (Fin 6)))) →
      i = 0 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
        i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 5 ∨ i = 3 ∧ j = 5 := fun i j hij hnot ↦ by
    have h0 := hnot 0 1 2 (by rw [edges_looseCycle_three]; simp)
    have h1 := hnot 2 3 4 (by rw [edges_looseCycle_three]; simp)
    have h2 := hnot 4 5 0 (by rw [edges_looseCycle_three]; simp)
    revert hij h0 h1 h2; fin_cases i <;> fin_cases j <;> decide
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact ⟨i₀, j₀, hlt, huv_eq, hcheck i₀ j₀ hlt fun a b c he₀ ⟨hi, hj⟩ ↦ hno_two a b c he₀ hi hj⟩
  · exact ⟨j₀, i₀, hgt, huv_eq.trans (pair_comm _ _),
      hcheck j₀ i₀ hgt fun a b c he₀ ⟨hj, hi⟩ ↦ hno_two a b c he₀ hi hj⟩

/-- If an embedded `C_3` in a linear `3`-graph induces `4` edges, then at most `3` external edges
meet it in `2` vertices (namely at most one on each of its `3` center pairs). -/
theorem card_incEdgesAt_two_looseCycle_three_le_of_card_four {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f)
    (h4 : #(G.induce (Finset.univ.image f)).edges = 4) :
    #(incEdgesAt G (Finset.univ.image f) 2) ≤ 3 := by
  let U_set := Finset.univ.image f
  let E₄ : Finset (Finset V) :=
    {{f 0, f 1, f 2}, {f 2, f 3, f 4}, {f 4, f 5, f 0}, {f 1, f 3, f 5}}
  have hE₄_card : #E₄ ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have hE₄_eq : (G.induce U_set).edges = E₄ :=
    eq_of_subset_of_card_le (edges_induce_looseCycle_three_subset hlin hf) (h4 ▸ hE₄_card)
  have hf135 : ({f 1, f 3, f 5} : Finset V) ∈ G.edges :=
    (mem_induce_edges_iff.mp (hE₄_eq ▸ (by simp [E₄] : {f 1, f 3, f 5} ∈ E₄))).1
  let P₃ : Finset (Finset V) := {{f 0, f 3}, {f 1, f 4}, {f 2, f 5}}
  have hmap : ∀ e ∈ incEdgesAt G U_set 2, e ∩ U_set ∈ P₃ := fun e he ↦ by
    obtain ⟨i, j, _, hpair, hcases⟩ := c3_inter_pair_cases hlin hf he
    rcases mem_incEdgesAt_iff.mp he with ⟨heG, hc2⟩
    have hne135 : e ≠ {f 1, f 3, f 5} := fun h ↦ by
      have hsub : ({f 1, f 3, f 5} : Finset V) ⊆ U_set := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact mem_image_of_mem f (mem_univ _)
      have hc3 := G.edge_card e heG
      rw [h, inter_eq_left.mpr hsub] at hc2; rw [h] at hc3; omega
    have hnot_sub : ¬ ({f i, f j} ⊆ ({f 1, f 3, f 5} : Finset V)) := fun hsub ↦ by
      have hij : f i ≠ f j := (isEmbed_iff.mp hf).1.ne (by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      have h1 : f i ∈ e ∩ U_set := hpair ▸ mem_insert_self _ _
      have h2 : f j ∈ e ∩ U_set := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
      exact hne135 (hlin.eq_of_pair_subset heG hf135 hij
        (mem_inter.mp h1).1 (mem_inter.mp h2).1
        (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _))))
    rw [hpair]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P₃] at hnot_sub ⊢
  calc #(incEdgesAt G U_set 2)
      ≤ #P₃ := card_le_card_of_injOn (fun e ↦ e ∩ U_set)
          (fun e he ↦ mem_coe.mpr (hmap e he)) (injOn_inter_of_isLinear hlin U_set)
    _ ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

private lemma isCenterPair_c3_induce_pair {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f) {a b : Fin 6}
    (hab : a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 4 ∨ a = 2 ∧ b = 5) :
    IsCenterPair (G.restrict (Finset.univ.image f))
      (({f a, f b} : Finset V).subtype (· ∈ Finset.univ.image f)) := by
  let U_set := Finset.univ.image f
  have hsub : ({f a, f b} : Finset V) ⊆ U_set :=
    insert_subset_iff.mpr ⟨mem_image_of_mem f (mem_univ _),
      singleton_subset_iff.mpr (mem_image_of_mem f (mem_univ _))⟩
  rw [isCenterPair_subtype_restrict_iff_induce hsub]
  have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rw [isCenterPair_pair_iff ((isEmbed_iff.mp hf).1.ne hab_ne)]
  have hind_sub := edges_induce_looseCycle_three_subset hlin hf
  refine ⟨fun ⟨s, hs, ha_s, hb_s⟩ ↦ ?_, fun e he ↦ ?_⟩
  · rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
    have he4 := hind_sub he
    rw [Finset.mem_coe] at ha_s hb_s
    simp only [mem_insert, mem_singleton] at he4
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases he4 with rfl | rfl | rfl | rfl <;>
      rw [mem_insert, mem_insert, mem_singleton] at ha_s hb_s <;>
      rcases ha_s with ha' | ha' | ha' <;> rcases hb_s with hb' | hb' | hb' <;>
      first
        | exact absurd ((isEmbed_iff.mp hf).1 ha') (by decide)
        | exact absurd ((isEmbed_iff.mp hf).1 hb') (by decide)
  · have he4 := hind_sub he; simp only [mem_insert, mem_singleton] at he4
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases he4 with rfl | rfl | rfl | rfl <;> simp

/-- For an embedded `C_3` (`U_set := Finset.univ.image f`) and external vertex `v₀ ∉ U_set`, if
every `v₀`-free edge in `E_2(U_set)` meets `U_set` in a center pair of `G.restrict U_set`, then
`#(incEdgesAt G U_set 2) ≤ 4`. -/
theorem card_incEdgesAt_two_looseCycle_three_compl_le {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 6 → V}
    (hf : (looseCycle 3 3).IsEmbed G f) {v₀ : V} (hv₀ : v₀ ∉ Finset.univ.image f)
    (hcp : ∀ e ∈ incEdgesAt G (Finset.univ.image f) 2, v₀ ∉ e →
      IsCenterPair (G.restrict (Finset.univ.image f))
        ((e ∩ Finset.univ.image f).subtype (· ∈ Finset.univ.image f))) :
    #(incEdgesAt G (Finset.univ.image f) 2) ≤ 4 := by
  classical
  let U_set := Finset.univ.image f
  let E₂ := incEdgesAt G U_set 2
  let P : Finset V → Prop :=
    fun e ↦ IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set))
  let E_cp := E₂.filter P
  let E_non := E₂.filter fun e ↦ ¬ P e
  have hE_cp_le : #E_cp ≤ 3 := by
    have hle_cp : #E_cp ≤ #(centerPairs (G.restrict U_set)) :=
      card_le_card_of_injOn (fun e ↦ (e ∩ U_set).subtype (· ∈ U_set))
        (fun e he ↦ mem_coe.mpr (mem_centerPairs_iff.mpr (mem_filter.mp he).2))
        (fun e₁ h₁ e₂ h₂ hEq ↦ injOn_subtype_inter_of_isLinear hlin U_set
          (mem_coe.mpr (mem_filter.mp (mem_coe.mp h₁)).1)
          (mem_coe.mpr (mem_filter.mp (mem_coe.mp h₂)).1) hEq)
    have hle_c3 := card_centerPairs_restrict_le_of_isEmbed hf
    rw [card_centerPairs_looseCycle_three] at hle_c3
    exact hle_cp.trans hle_c3
  have hE_non_le : #E_non ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_
    rcases mem_filter.mp h₁ with ⟨he₁, hnot₁⟩; rcases mem_filter.mp h₂ with ⟨he₂, hnot₂⟩
    have hv₀₁ : v₀ ∈ e₁ := by_contra fun hn ↦ hnot₁ (hcp e₁ he₁ hn)
    have hv₀₂ : v₀ ∈ e₂ := by_contra fun hn ↦ hnot₂ (hcp e₂ he₂ hn)
    have hsub135 : ∀ {e : Finset V}, e ∈ E₂ → ¬ P e → e ∩ U_set ⊆ {f 1, f 3, f 5} :=
      fun {e} he hnotP ↦ by
        obtain ⟨i, j, _, hpair, hcases⟩ := c3_inter_pair_cases hlin hf he
        rw [hpair]
        have failCP : ∀ {a b : Fin 6}, e ∩ U_set = {f a, f b} →
            (a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 4 ∨ a = 2 ∧ b = 5) → False := fun heq hab ↦
          hnotP (by dsimp only [P]; rw [heq]; exact isCenterPair_c3_induce_pair hlin hf hab)
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (failCP hpair (Or.inl ⟨rfl, rfl⟩)) False.elim
        · exact absurd (failCP hpair (Or.inr (Or.inl ⟨rfl, rfl⟩))) False.elim
        · exact absurd (failCP hpair (Or.inr (Or.inr ⟨rfl, rfl⟩))) False.elim
        · simp
        · simp
        · simp
    have hs1 := hsub135 he₁ hnot₁; have hs2 := hsub135 he₂ hnot₂
    have hc1 := (mem_incEdgesAt_iff.mp he₁).2; have hc2 := (mem_incEdgesAt_iff.mp he₂).2
    have hinter_ne : ((e₁ ∩ U_set) ∩ (e₂ ∩ U_set)).Nonempty := by
      by_contra h_empty; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
      have hu : #((e₁ ∩ U_set) ∪ (e₂ ∩ U_set)) = 4 := by
        rw [card_union_of_disjoint h_empty, hc1, hc2]
      have hle : #((e₁ ∩ U_set) ∪ (e₂ ∩ U_set)) ≤ #({f 1, f 3, f 5} : Finset V) :=
        card_le_card (union_subset hs1 hs2)
      have h3 : #({f 1, f 3, f 5} : Finset V) ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      omega
    obtain ⟨y, hy⟩ := hinter_ne; rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    have hyv₀ : v₀ ≠ y := fun h ↦ hv₀ (h ▸ (mem_inter.mp hy₁).2)
    exact hlin.eq_of_pair_subset (mem_incEdgesAt_iff.mp he₁).1
      (mem_incEdgesAt_iff.mp he₂).1 hyv₀ hv₀₁ (mem_inter.mp hy₁).1 hv₀₂ (mem_inter.mp hy₂).1
  change #E₂ ≤ 4
  have hpart : #E₂ = #E_cp + #E_non := (Finset.card_filter_add_card_filter_not (s := E₂) P).symm
  omega

/-- Every `7`-vertex subset in a linear `3`-uniform hypergraph induces at most `7` hyperedges. -/
theorem card_edges_induce_le_seven_of_card_eq_seven {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {S : Finset V} (hS : #S = 7) :
    #(G.induce S).edges ≤ 7 := by
  have hmul := (hlin.restrict S).choose_two_mul_card_edges_le
  rw [card_edges_restrict, Fintype.card_coe, hS] at hmul
  have h3 : Nat.choose 3 2 = 3 := by decide
  have h21 : Nat.choose 7 2 = 21 := by decide
  rw [h3, h21] at hmul; omega

end InducedDensity

/-! ### 4. `P_2` Extraction from Non-Star Components and `P_3`/`C_3` Extension -/

section PathTwoExtractionAndExtension

private lemma embeds_p2_p3 : (loosePath 3 2).Embeds (loosePath 3 3) := by
  refine embeds_iff.mpr ⟨Fin.castLE (by decide), isEmbed_iff.mpr
    ⟨Fin.castLE_injective (by decide), isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [edges_loosePath_two] at he; rw [edges_loosePath_three]
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl <;> decide

private lemma embeds_p2_c3 : (loosePath 3 2).Embeds (looseCycle 3 3) := by
  refine embeds_iff.mpr ⟨Fin.castLE (by decide), isEmbed_iff.mpr
    ⟨Fin.castLE_injective (by decide), isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [edges_loosePath_two] at he; rw [edges_looseCycle_three]
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl <;> decide

/-- Every finite connected linear non-star `3`-uniform hypergraph embeds `loosePath 3 2`. -/
theorem exists_isEmbed_loosePath_two_of_not_isStarSubgraph {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hlin : H.IsLinear) (hconn : H.toHypergraph.IsConnected)
    (hns : ¬ IsStarSubgraph H) :
    (loosePath 3 2).Embeds H := by
  rw [isStarSubgraph_iff_not_embeds_p3_c3 hlin hconn, not_and_or, not_not, not_not] at hns
  rcases hns with hp3 | hc3
  · obtain ⟨f₁, hf₁⟩ := embeds_iff.mp embeds_p2_p3; obtain ⟨f₂, hf₂⟩ := embeds_iff.mp hp3
    exact (hf₂.comp hf₁).embeds
  · obtain ⟨f₁, hf₁⟩ := embeds_iff.mp embeds_p2_c3; obtain ⟨f₂, hf₂⟩ := embeds_iff.mp hc3
    exact (hf₂.comp hf₁).embeds

private def listP2 : List (Finset (Fin 5)) := [{0, 1, 2}, {2, 3, 4}]
private def listP3' : List (Finset (Fin 7)) := [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}]
private def listC3' : List (Finset (Fin 6)) := [{0, 1, 2}, {2, 3, 4}, {4, 5, 0}]

private lemma edges_p3_eq_list : (loosePath 3 3).edges = listP3'.toFinset := by
  rw [edges_loosePath_three]; simp [listP3']

private lemma edges_c3_eq_list : (looseCycle 3 3).edges = listC3'.toFinset := by
  rw [edges_looseCycle_three]; simp [listC3']

private def validSimpMap {m k : ℕ} (LF : List (Finset (Fin m))) (L : List (Finset (Fin k)))
    (σ : Fin m → Fin k) : Bool :=
  ((List.finRange m).all fun x ↦ (List.finRange m).all fun y ↦ (x == y) || !(σ x == σ y)) &&
    LF.all (fun e ↦ L.any (fun f ↦ decide (e.image σ = f)))

private lemma embeds_induce_valid {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    {m k : ℕ} {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))}
    (hLF : F.edges = LF.toFinset) {S : Finset V} (ψ : Fin k → V)
    (hψ_inj : Function.Injective ψ) (hψ_mem : ∀ t : Fin k, ψ t ∈ S)
    {L : List (Finset (Fin k))} (hL : ∀ e ∈ L, e.image ψ ∈ G.edges)
    {σ : Fin m → Fin k} (hvalid : validSimpMap LF L σ = true) :
    F.Embeds (G.induce S) := by
  rcases Bool.and_eq_true_iff.mp hvalid with ⟨hinj, hall⟩
  have hσ : Function.Injective σ := fun x y hxy ↦ by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hinj x (List.mem_finRange x))
      y (List.mem_finRange y)
    rcases Bool.or_eq_true_iff.mp h1 with heq | hne
    · exact beq_iff_eq.mp heq
    · simp [hxy] at hne
  refine embeds_iff.mpr ⟨ψ ∘ σ, isEmbed_iff.mpr ⟨hψ_inj.comp hσ, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [hLF, List.mem_toFinset] at he
  obtain ⟨e', he'L, he'eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall e he)
  rw [show e.image (ψ ∘ σ) = e'.image ψ by rw [← image_image, of_decide_eq_true he'eq],
    mem_induce_edges_iff]
  exact ⟨hL e' he'L, fun v hv ↦ by rcases mem_image.mp hv with ⟨t, _, rfl⟩; exact hψ_mem t⟩

private def ext1Map {V : Type*} {n : ℕ} (f : Fin n → V) (a : V) : Fin (n + 1) → V :=
  fun t ↦ if h : t.1 < n then f ⟨t.1, h⟩ else a

private def ext2Map {V : Type*} {n : ℕ} (f : Fin n → V) (a b : V) : Fin (n + 2) → V :=
  fun t ↦ if h : t.1 < n then f ⟨t.1, h⟩ else if t.1 = n then a else b

private lemma embeds_induce_ext1 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V} {m n : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))} (hLF : F.edges = LF.toFinset)
    {f : Fin n → V} (hfinj : Function.Injective f) {L₀ : List (Finset (Fin n))}
    (hL₀ : ∀ e ∈ L₀, e.image f ∈ G.edges) {g : Finset V} (hg : g ∈ G.edges)
    {i j : Fin n} {a : V} (ha : a ∉ Finset.univ.image f) (hg_eq : g = {f i, f j, a})
    {σ : Fin m → Fin (n + 1)}
    (hvalid : validSimpMap LF
      ({i.castSucc, j.castSucc, Fin.last n} :: L₀.map (·.image Fin.castSucc)) σ = true) :
    F.Embeds (G.induce (Finset.univ.image f ∪ g)) :=
  embeds_induce_valid hLF (ext1Map f a)
    (fun x y hxy ↦ by
      dsimp only [ext1Map] at hxy
      by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> simp only [hx, hy, ↓reduceDIte] at hxy
      · exact Fin.ext (Fin.mk.inj (hfinj hxy))
      · exact (ha (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
      · exact (ha (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
      · exact Fin.ext (by omega))
    (fun t ↦ by
      dsimp only [ext1Map]; split_ifs
      · exact mem_union_left _ (mem_image_of_mem f (mem_univ _))
      · exact mem_union_right _ (hg_eq ▸ by simp))
    (fun e he ↦ by
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · have hc : ∀ u : Fin n, ext1Map f a u.castSucc = f u := fun u ↦ by simp [ext1Map, u.2]
        have hl : ext1Map f a (Fin.last n) = a := by simp [ext1Map]
        simpa [image_insert, image_singleton, hc, hl, ← hg_eq] using hg
      · have hcomp : ext1Map f a ∘ Fin.castSucc = f := funext fun u ↦ by simp [ext1Map, u.2]
        rw [image_image, hcomp]; exact hL₀ e₀ he₀)
    hvalid

private lemma embeds_induce_ext2 {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V} {m n : ℕ}
    {F : UniformHypergraph 3 (Fin m)} {LF : List (Finset (Fin m))} (hLF : F.edges = LF.toFinset)
    {f : Fin n → V} (hfinj : Function.Injective f) {L₀ : List (Finset (Fin n))}
    (hL₀ : ∀ e ∈ L₀, e.image f ∈ G.edges) {g : Finset V} (hg : g ∈ G.edges)
    {i : Fin n} {a b : V} (hab : a ≠ b) (ha : a ∉ Finset.univ.image f)
    (hb : b ∉ Finset.univ.image f) (hg_eq : g = {f i, a, b}) {σ : Fin m → Fin (n + 2)}
    (hvalid : validSimpMap LF
      ({Fin.castAdd 2 i, Fin.natAdd n 0, Fin.natAdd n 1} :: L₀.map (·.image (Fin.castAdd 2)))
      σ = true) :
    F.Embeds (G.induce (Finset.univ.image f ∪ g)) :=
  embeds_induce_valid hLF (ext2Map f a b)
    (fun x y hxy ↦ by
      dsimp only [ext2Map] at hxy
      by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> simp only [hx, hy, ↓reduceDIte] at hxy
      · exact Fin.ext (Fin.mk.inj (hfinj hxy))
      · split_ifs at hxy
        · exact (ha (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
        · exact (hb (mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, hxy⟩)).elim
      · split_ifs at hxy
        · exact (ha (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
        · exact (hb (mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, hxy.symm⟩)).elim
      · by_cases hx2 : x.1 = n <;> by_cases hy2 : y.1 = n <;>
          simp only [hx2, hy2, ↓reduceIte] at hxy
        · exact Fin.ext (by omega)
        · exact (hab hxy).elim
        · exact (hab hxy.symm).elim
        · exact Fin.ext (by omega))
    (fun t ↦ by
      dsimp only [ext2Map]; split_ifs
      · exact mem_union_left _ (mem_image_of_mem f (mem_univ _))
      · exact mem_union_right _ (hg_eq ▸ by simp)
      · exact mem_union_right _ (hg_eq ▸ by simp))
    (fun e he ↦ by
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e₀, he₀, rfl⟩
      · have hc : ∀ u : Fin n, ext2Map f a b (Fin.castAdd 2 u) = f u :=
          fun u ↦ by simp [ext2Map, u.2]
        have h0 : ext2Map f a b (Fin.natAdd n 0) = a := by simp [ext2Map]
        have h1 : ext2Map f a b (Fin.natAdd n 1) = b := by
          have hlt : ¬ (n + 1 < n) := by omega
          simp [ext2Map, hlt]
        simpa [image_insert, image_singleton, hc, h0, h1, ← hg_eq] using hg
      · have hcomp : ext2Map f a b ∘ Fin.castAdd 2 = f := funext fun u ↦ by simp [ext2Map, u.2]
        rw [image_image, hcomp]; exact hL₀ e₀ he₀)
    hvalid

/-- Adding an edge `g ∉ {{f 0, f 1, f 2}, {f 2, f 3, f 4}}` that meets an embedded `P_2` without
containing its center `f 2` produces an embedded `P_3` or `C_3` in
`G.induce (univ.image f ∪ g)`. -/
theorem embeds_p3_or_c3_of_p2_add_edge {V : Type*} [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {f : Fin 5 → V}
    (hf : (loosePath 3 2).IsEmbed G f) {g : Finset V} (hg : g ∈ G.edges)
    (hg_not : g ∉ ({{f 0, f 1, f 2}, {f 2, f 3, f 4}} : Finset (Finset V)))
    (hg_inter : (g ∩ Finset.univ.image f).Nonempty) (hf2_not : f 2 ∉ g) :
    (loosePath 3 3).Embeds (G.induce (Finset.univ.image f ∪ g)) ∨
      (looseCycle 3 3).Embeds (G.induce (Finset.univ.image f ∪ g)) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hmemP2 : ∀ e ∈ listP2, e.image f ∈ G.edges := fun e he ↦ by
    have he0F : ({0, 1, 2} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
      rw [edges_loosePath_two]; simp
    have he1F : ({2, 3, 4} : Finset (Fin 5)) ∈ (loosePath 3 2).edges := by
      rw [edges_loosePath_two]; simp
    simp only [listP2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa [image_insert] using hfhom.image_mem he0F
    · simpa [image_insert] using hfhom.image_mem he1F
  have hg3 : #g = 3 := G.edge_card g hg
  have hc_pos : 1 ≤ #(g ∩ Finset.univ.image f) := card_pos.mpr hg_inter
  have hc_le : #(g ∩ Finset.univ.image f) ≤ 3 := (card_le_card inter_subset_left).trans_eq hg3
  have eq_iu : ∀ s : Finset V, (g ∩ s) ∪ (g \ s) = g := fun s ↦ by
    ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  rcases (by omega : #(g ∩ Finset.univ.image f) = 1 ∨ #(g ∩ Finset.univ.image f) = 2 ∨
      #(g ∩ Finset.univ.image f) = 3) with hc1 | hc2 | hc3
  · obtain ⟨u, hu⟩ := card_eq_one.mp hc1
    obtain ⟨i, _, hi⟩ := mem_image.mp (mem_inter.mp (hu ▸ mem_singleton_self u)).2
    subst hi
    have hsdiff_card : #(g \ Finset.univ.image f) = 2 := by
      have := card_inter_add_card_sdiff g (Finset.univ.image f); omega
    obtain ⟨a, b, hab, hsdiff⟩ := card_eq_two.mp hsdiff_card
    have ha_not : a ∉ Finset.univ.image f := (mem_sdiff.mp (hsdiff ▸ mem_insert_self a {b})).2
    have hb_not : b ∉ Finset.univ.image f :=
      (mem_sdiff.mp (hsdiff ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hg_eq : g = {f i, a, b} := by
      ext z; rw [← eq_iu (Finset.univ.image f), hu, hsdiff]
      simp only [mem_union, mem_insert, mem_singleton]
    have hfi_g : f i ∈ g := hg_eq ▸ by simp
    fin_cases i
    · exact Or.inl (embeds_induce_ext2 edges_p3_eq_list hfinj hmemP2 hg hab ha_not hb_not hg_eq
        (σ := ![5, 6, 0, 1, 2, 3, 4]) (by decide))
    · exact Or.inl (embeds_induce_ext2 edges_p3_eq_list hfinj hmemP2 hg hab ha_not hb_not hg_eq
        (σ := ![5, 6, 1, 0, 2, 3, 4]) (by decide))
    · exact absurd hfi_g hf2_not
    · exact Or.inl (embeds_induce_ext2 edges_p3_eq_list hfinj hmemP2 hg hab ha_not hb_not hg_eq
        (σ := ![0, 1, 2, 4, 3, 5, 6]) (by decide))
    · exact Or.inl (embeds_induce_ext2 edges_p3_eq_list hfinj hmemP2 hg hab ha_not hb_not hg_eq
        (σ := ![0, 1, 2, 3, 4, 5, 6]) (by decide))
  · obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp hc2
    obtain ⟨i₀, _, hi₀⟩ := mem_image.mp (mem_inter.mp (huv_eq ▸ mem_insert_self u {v})).2
    obtain ⟨j₀, _, hj₀⟩ :=
      mem_image.mp (mem_inter.mp (huv_eq ▸ mem_insert_of_mem (mem_singleton_self v))).2
    subst hi₀ hj₀
    have hij_ne : i₀ ≠ j₀ := fun h ↦ huv (congrArg f h)
    have hsdiff_card : #(g \ Finset.univ.image f) = 1 := by
      have := card_inter_add_card_sdiff g (Finset.univ.image f); omega
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hsdiff_card
    have ha_not : a ∉ Finset.univ.image f := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).2
    have hpart_raw : g = {f i₀, f j₀, a} := by
      ext z; rw [← eq_iu (Finset.univ.image f), huv_eq, ha_eq]
      simp only [mem_union, mem_insert, mem_singleton]; tauto
    have decomp : ∀ i j : Fin 5, i < j → g = {f i, f j, a} →
        (looseCycle 3 3).Embeds (G.induce (Finset.univ.image f ∪ g)) :=
      fun i j hij hg_eq ↦ by
      have hfi_g : f i ∈ g := hg_eq ▸ by simp
      have hfj_g : f j ∈ g := hg_eq ▸ by simp
      have hno_edge : ∀ e₀ ∈ listP2, i ∈ e₀ → j ∈ e₀ → False := fun e₀ he₀ hi hj ↦ by
        have hne : g ≠ e₀.image f := fun h ↦ by
          simp only [listP2, List.mem_cons, List.not_mem_nil, or_false] at he₀
          rcases he₀ with rfl | rfl <;> exact hg_not (by simp [h])
        exact hne (hlin.eq_of_pair_subset hg (hmemP2 e₀ he₀) (hfinj.ne (ne_of_lt hij))
          hfi_g hfj_g (mem_image_of_mem f hi) (mem_image_of_mem f hj))
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact absurd (hno_edge {0, 1, 2} (by simp [listP2]) (by simp) (by simp)) id
      · exact absurd hfj_g hf2_not
      · exact embeds_induce_ext1 edges_c3_eq_list hfinj hmemP2 hg ha_not hg_eq
          (σ := ![0, 1, 2, 4, 3, 5]) (by decide)
      · exact embeds_induce_ext1 edges_c3_eq_list hfinj hmemP2 hg ha_not hg_eq
          (σ := ![0, 1, 2, 3, 4, 5]) (by decide)
      · exact absurd hfj_g hf2_not
      · exact embeds_induce_ext1 edges_c3_eq_list hfinj hmemP2 hg ha_not hg_eq
          (σ := ![1, 0, 2, 4, 3, 5]) (by decide)
      · exact embeds_induce_ext1 edges_c3_eq_list hfinj hmemP2 hg ha_not hg_eq
          (σ := ![1, 0, 2, 3, 4, 5]) (by decide)
      · exact absurd hfi_g hf2_not
      · exact absurd hfi_g hf2_not
      · exact absurd (hno_edge {2, 3, 4} (by simp [listP2]) (by simp) (by simp)) id
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact Or.inr (decomp i₀ j₀ hlt hpart_raw)
    · exact Or.inr (decomp j₀ i₀ hgt (hpart_raw.trans (by ext z; simp [or_left_comm])))
  · have hsub : g ⊆ Finset.univ.image f :=
      (eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans_subset inter_subset_right
    have hind : g ∈ (G.induce (Finset.univ.image f)).edges := mem_induce_edges_iff.mpr ⟨hg, hsub⟩
    rw [edges_induce_loosePath_two_eq hlin hf] at hind
    exact absurd hind hg_not

end PathTwoExtractionAndExtension

end Papers.arxiv_2601_19068
