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

public import Papers.arxiv_2601_19068.Defs

/-!
# Small Linear `3`-Graphs, the Extremal Hypergraph `G₀`, and Disjoint-Union Lower Bounds

This module establishes the structural properties (edge count, linearity, and connectedness) of the
seven `4`-edge linear `3`-graphs `L_8`, `L_{11}`, `L_{12}`, `L_{13}`, `L_{14}`, `L_{15}`, `L_{16}`,
and of the `11`-vertex, `15`-edge extremal linear `3`-graph `G₀` (`extremalG0`), including its
vertex degrees, `P_5`-freeness, and verification of `IsExtremalCandidate extremalG0`. It also proves
the general embedding characterization for connected uniform hypergraphs into `disjointCopies m H`
and deduces the lower bound `15 * m ≤ (loosePath 3 5).linearExtremalNumber (11 * m)` achieved by
`disjointCopies m extremalG0`.

## Main declarations

- `Papers.arxiv_2601_19068.card_edges_graphL8`, `isLinear_graphL8`, `isConnected_graphL8` (and
  counterparts for `graphL11`, `graphL12`, `graphL13`, `graphL14`, `graphL15`, `graphL16`):
  edge counts, linearity, and connectedness of the Colbourn–Dinitz small `3`-graphs.
- `Papers.arxiv_2601_19068.card_edges_extremalG0`, `isLinear_extremalG0`,
  `isConnected_extremalG0`, `degree_extremalG0_of_lt_five`, `degree_extremalG0_of_five_le`,
  `minDegree_extremalG0`, `maxDegree_extremalG0`: basic invariants of `extremalG0`.
- `Papers.arxiv_2601_19068.not_embeds_loosePath_five_extremalG0`,
  `isExtremalCandidate_extremalG0`: `P_5`-freeness of `extremalG0` and joint non-vacuity of
  `IsExtremalCandidate`.
- `Papers.arxiv_2601_19068.embeds_disjointCopies_iff_of_isConnected`,
  `not_embeds_disjointCopies_of_isConnected`: connected hypergraph embeddings into vertex-disjoint
  copies.
- `Papers.arxiv_2601_19068.isLinear_disjointCopies_extremalG0`,
  `not_embeds_loosePath_five_disjointCopies_extremalG0`,
  `card_edges_disjointCopies_extremalG0`,
  `eleven_mul_card_edges_disjointCopies_extremalG0`,
  `fifteen_mul_le_linearExtremalNumber_loosePath_five`: extremal family `m · G₀` and lower bound on
  `ex_L(11m, P_5)`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 229–292: `card_edges_extremalG0`,
    `isLinear_extremalG0`, `isConnected_extremalG0`, `degree_extremalG0_of_lt_five`,
    `degree_extremalG0_of_five_le`, `minDegree_extremalG0`, `maxDegree_extremalG0`,
    `not_embeds_loosePath_five_extremalG0`, `isLinear_disjointCopies_extremalG0`,
    `not_embeds_loosePath_five_disjointCopies_extremalG0`, `card_edges_disjointCopies_extremalG0`,
    `eleven_mul_card_edges_disjointCopies_extremalG0`,
    `fifteen_mul_le_linearExtremalNumber_loosePath_five`.
  - Lines 308–432: `card_edges_graphL8`, `isLinear_graphL8`,
    `isConnected_graphL8` through `card_edges_graphL16`, `isLinear_graphL16`,
    `isConnected_graphL16`.
  - Lines 435–443: `isExtremalCandidate_extremalG0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Finite Verification Helpers for Concrete `3`-Uniform Hypergraphs -/

section ConcreteHelpers

private def isLinearList {n : ℕ} : List (Finset (Fin n)) → Bool
  | [] => true
  | e :: es => es.all (fun f ↦ decide (#(e ∩ f) ≤ 1)) && isLinearList es

private lemma card_inter_le_one_of_isLinearList {n : ℕ} :
    ∀ {L : List (Finset (Fin n))}, isLinearList L = true →
      ∀ ⦃e₁⦄, e₁ ∈ L → ∀ ⦃e₂⦄, e₂ ∈ L → e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1
  | [], _, _, he₁, _, _, _ => nomatch he₁
  | _ :: _, hL, _, he₁, _, he₂, hne => by
    rcases Bool.and_eq_true_iff.mp hL with ⟨hall, hrest⟩
    rcases List.mem_cons.mp he₁ with rfl | he₁' <;>
      rcases List.mem_cons.mp he₂ with rfl | he₂'
    · exact (hne rfl).elim
    · exact of_decide_eq_true (List.all_eq_true.mp hall _ he₂')
    · rw [inter_comm]
      exact of_decide_eq_true (List.all_eq_true.mp hall _ he₁')
    · exact card_inter_le_one_of_isLinearList hrest he₁' he₂' hne

private lemma nodup_of_isLinearList {n : ℕ} :
    ∀ {L : List (Finset (Fin n))}, isLinearList L = true →
      (∀ e ∈ L, 2 ≤ #e) → L.Nodup
  | [], _, _ => List.nodup_nil
  | e :: es, hL, hcard => by
    rcases Bool.and_eq_true_iff.mp hL with ⟨hall, hrest⟩
    refine List.nodup_cons.mpr ⟨fun he ↦ ?_,
      nodup_of_isLinearList hrest fun f hf ↦ hcard f (List.mem_cons_of_mem e hf)⟩
    have h1 : #(e ∩ e) ≤ 1 := of_decide_eq_true (List.all_eq_true.mp hall e he)
    rw [inter_self] at h1
    have h2 : 2 ≤ #e := hcard e List.mem_cons_self
    omega

private lemma isLinear_of_list {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {L : List (Finset (Fin n))} (hEdges : H.edges = L.toFinset)
    (hLin : isLinearList L = true) : H.IsLinear := by
  refine isLinear_iff_card_inter_le_one.mpr fun e₁ he₁ e₂ he₂ hne ↦ ?_
  rw [hEdges, List.mem_toFinset] at he₁ he₂
  exact card_inter_le_one_of_isLinearList hLin he₁ he₂ hne

private lemma nodup_of_edges_eq_toFinset {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {L : List (Finset (Fin n))} (hEdges : H.edges = L.toFinset)
    (hLin : isLinearList L = true) : L.Nodup := by
  refine nodup_of_isLinearList hLin fun e he ↦ ?_
  have heH : e ∈ H.edges := hEdges ▸ List.mem_toFinset.mpr he
  have h3 := H.edge_card e heH
  omega

private lemma card_edges_of_list {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {L : List (Finset (Fin n))} (hEdges : H.edges = L.toFinset)
    (hLin : isLinearList L = true) : #H.edges = L.length := by
  rw [hEdges, List.toFinset_card_of_nodup (nodup_of_edges_eq_toFinset hEdges hLin)]

private def reachesInTwo {n : ℕ} (L : List (Finset (Fin n))) (v₀ : Fin n) : Bool :=
  (List.finRange n).all fun v ↦
    (v == v₀) || L.any fun e₁ ↦ decide (v₀ ∈ e₁) &&
      (decide (v ∈ e₁) || L.any fun e₂ ↦ decide (v ∈ e₂) && decide (e₁ ∩ e₂).Nonempty)

private lemma isConnected_of_reachesInTwo {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {L : List (Finset (Fin n))} (hEdges : H.edges = L.toFinset) (v₀ : Fin n)
    (hReach : reachesInTwo L v₀ = true) : H.toHypergraph.IsConnected := by
  have hv₀ : v₀ ∈ H.toHypergraph.vertexSet := by simp
  have hmemE : ∀ {e : Finset (Fin n)}, e ∈ L → (e : Set (Fin n)) ∈ H.toHypergraph.edgeSet :=
    fun he ↦ coe_mem_toHypergraph_edgeSet.mpr (hEdges ▸ List.mem_toFinset.mpr he)
  have hall : ∀ v : Fin n, H.toHypergraph.VertReachable v₀ v := fun v ↦ by
    have hv := List.all_eq_true.mp hReach v (List.mem_finRange v)
    rcases Bool.or_eq_true_iff.mp hv with heq | hany₁
    · rw [beq_iff_eq.mp heq]
      exact Hypergraph.VertReachable.refl hv₀
    · obtain ⟨e₁, he₁L, he₁B⟩ := List.any_eq_true.mp hany₁
      rcases Bool.and_eq_true_iff.mp he₁B with ⟨hv₀e₁, hstep⟩
      have hv₀_in : v₀ ∈ (e₁ : Set (Fin n)) := of_decide_eq_true hv₀e₁
      rcases Bool.or_eq_true_iff.mp hstep with hve₁ | hany₂
      · exact Hypergraph.VertReachable.of_mem_edgeSet (hmemE he₁L) hv₀_in
          (of_decide_eq_true hve₁)
      · obtain ⟨e₂, he₂L, he₂B⟩ := List.any_eq_true.mp hany₂
        rcases Bool.and_eq_true_iff.mp he₂B with ⟨hve₂, hinter⟩
        obtain ⟨u, hu⟩ := of_decide_eq_true hinter
        rcases mem_inter.mp hu with ⟨hue₁, hue₂⟩
        exact (Hypergraph.VertReachable.of_mem_edgeSet (hmemE he₁L) hv₀_in hue₁).trans
          (Hypergraph.VertReachable.of_mem_edgeSet (hmemE he₂L) hue₂
            (of_decide_eq_true hve₂))
  exact ⟨⟨v₀, hv₀⟩, fun u _ v _ ↦ (hall u).symm.trans (hall v)⟩

end ConcreteHelpers

/-! ### 2. Small `4`-Edge Linear `3`-Graphs (`L_8`–`L_{16}`) -/

section SmallGraphs

private def listL8 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}]

private lemma edges_graphL8_eq : graphL8.edges = listL8.toFinset := by
  rw [edges_graphL8]; simp [listL8]

/-- `graphL8` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL8 : #graphL8.edges = 4 :=
  card_edges_of_list edges_graphL8_eq (by decide)

/-- `graphL8` is linear. -/
theorem isLinear_graphL8 : graphL8.IsLinear :=
  isLinear_of_list edges_graphL8_eq (by decide)

/-- `graphL8` is connected. -/
theorem isConnected_graphL8 : graphL8.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL8_eq 2 (by decide)

private def listL11 : List (Finset (Fin 8)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}]

private lemma edges_graphL11_eq : graphL11.edges = listL11.toFinset := by
  rw [edges_graphL11]; simp [listL11]

/-- `graphL11` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL11 : #graphL11.edges = 4 :=
  card_edges_of_list edges_graphL11_eq (by decide)

/-- `graphL11` is linear. -/
theorem isLinear_graphL11 : graphL11.IsLinear :=
  isLinear_of_list edges_graphL11_eq (by decide)

/-- `graphL11` is connected. -/
theorem isConnected_graphL11 : graphL11.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL11_eq 0 (by decide)

private def listL12 : List (Finset (Fin 8)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}]

private lemma edges_graphL12_eq : graphL12.edges = listL12.toFinset := by
  rw [edges_graphL12]; simp [listL12]

/-- `graphL12` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL12 : #graphL12.edges = 4 :=
  card_edges_of_list edges_graphL12_eq (by decide)

/-- `graphL12` is linear. -/
theorem isLinear_graphL12 : graphL12.IsLinear :=
  isLinear_of_list edges_graphL12_eq (by decide)

/-- `graphL12` is connected. -/
theorem isConnected_graphL12 : graphL12.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL12_eq 0 (by decide)

private def listL13 : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}]

private lemma edges_graphL13_eq : graphL13.edges = listL13.toFinset := by
  rw [edges_graphL13]; simp [listL13]

/-- `graphL13` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL13 : #graphL13.edges = 4 :=
  card_edges_of_list edges_graphL13_eq (by decide)

/-- `graphL13` is linear. -/
theorem isLinear_graphL13 : graphL13.IsLinear :=
  isLinear_of_list edges_graphL13_eq (by decide)

/-- `graphL13` is connected. -/
theorem isConnected_graphL13 : graphL13.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL13_eq 0 (by decide)

private def listL14 : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}]

private lemma edges_graphL14_eq : graphL14.edges = listL14.toFinset := by
  rw [edges_graphL14]; simp [listL14]

/-- `graphL14` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL14 : #graphL14.edges = 4 :=
  card_edges_of_list edges_graphL14_eq (by decide)

/-- `graphL14` is linear. -/
theorem isLinear_graphL14 : graphL14.IsLinear :=
  isLinear_of_list edges_graphL14_eq (by decide)

/-- `graphL14` is connected. -/
theorem isConnected_graphL14 : graphL14.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL14_eq 0 (by decide)

private def listL15 : List (Finset (Fin 7)) :=
  [{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}]

private lemma edges_graphL15_eq : graphL15.edges = listL15.toFinset := by
  rw [edges_graphL15]; simp [listL15]

/-- `graphL15` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL15 : #graphL15.edges = 4 :=
  card_edges_of_list edges_graphL15_eq (by decide)

/-- `graphL15` is linear. -/
theorem isLinear_graphL15 : graphL15.IsLinear :=
  isLinear_of_list edges_graphL15_eq (by decide)

/-- `graphL15` is connected. -/
theorem isConnected_graphL15 : graphL15.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL15_eq 2 (by decide)

private def listL16 : List (Finset (Fin 6)) :=
  [{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}]

private lemma edges_graphL16_eq : graphL16.edges = listL16.toFinset := by
  rw [edges_graphL16]; simp [listL16]

/-- `graphL16` has exactly `4` hyperedges. -/
@[simp]
theorem card_edges_graphL16 : #graphL16.edges = 4 :=
  card_edges_of_list edges_graphL16_eq (by decide)

/-- `graphL16` is linear. -/
theorem isLinear_graphL16 : graphL16.IsLinear :=
  isLinear_of_list edges_graphL16_eq (by decide)

/-- `graphL16` is connected. -/
theorem isConnected_graphL16 : graphL16.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_graphL16_eq 0 (by decide)

end SmallGraphs

/-! ### 3. The `11`-Vertex, `15`-Edge Extremal Linear `3`-Graph `G₀` (`extremalG0`) -/

section ExtremalG0

private def extremalG0List : List (Finset (Fin 11)) :=
  [{0, 5, 6}, {0, 7, 9}, {0, 8, 10},
   {1, 5, 9}, {1, 6, 10}, {1, 7, 8},
   {2, 5, 7}, {2, 6, 8}, {2, 9, 10},
   {3, 5, 8}, {3, 6, 9}, {3, 7, 10},
   {4, 5, 10}, {4, 6, 7}, {4, 8, 9}]

private lemma edges_extremalG0_eq : extremalG0.edges = extremalG0List.toFinset := by
  rw [edges_extremalG0]; simp [extremalG0List]

private lemma isLinearList_extremalG0 : isLinearList extremalG0List = true := by decide

private lemma nodup_extremalG0List : extremalG0List.Nodup :=
  nodup_of_edges_eq_toFinset edges_extremalG0_eq isLinearList_extremalG0

/-- The extremal `3`-graph `extremalG0` has `15` hyperedges. -/
@[simp]
theorem card_edges_extremalG0 : #extremalG0.edges = 15 :=
  card_edges_of_list edges_extremalG0_eq isLinearList_extremalG0

/-- The extremal `3`-graph `extremalG0` is linear. -/
theorem isLinear_extremalG0 : extremalG0.IsLinear :=
  isLinear_of_list edges_extremalG0_eq isLinearList_extremalG0

/-- The extremal `3`-graph `extremalG0` is connected. -/
theorem isConnected_extremalG0 : extremalG0.toHypergraph.IsConnected :=
  isConnected_of_reachesInTwo edges_extremalG0_eq 0 (by decide)

private lemma degree_extremalG0_eq_countP (v : Fin 11) :
    extremalG0.degree v = extremalG0List.countP (fun e ↦ decide (v ∈ e)) := by
  have hfilt : extremalG0List.toFinset.filter (v ∈ ·) =
      (extremalG0List.filter fun e ↦ decide (v ∈ e)).toFinset := by
    ext e; simp
  rw [degree_def, incEdges_def, edges_extremalG0_eq, hfilt,
    List.toFinset_card_of_nodup (nodup_extremalG0List.filter _), List.countP_eq_length_filter]

/-- Every vertex `v ∈ {0, 1, 2, 3, 4}` (`v_1, ..., v_5`) of `extremalG0` has degree `3`. -/
theorem degree_extremalG0_of_lt_five {v : Fin 11} (hv : v.1 < 5) :
    extremalG0.degree v = 3 := by
  fin_cases v <;> first | (rw [degree_extremalG0_eq_countP]; decide) | (simp at hv)

/-- Every vertex `v ∈ {5, 6, 7, 8, 9, 10}` (`u_1, ..., u_6`) of `extremalG0` has degree `5`. -/
theorem degree_extremalG0_of_five_le {v : Fin 11} (hv : 5 ≤ v.1) :
    extremalG0.degree v = 5 := by
  fin_cases v <;> first | (rw [degree_extremalG0_eq_countP]; decide) | (simp at hv)

/-- `extremalG0` has minimum vertex degree `3`. -/
@[simp]
theorem minDegree_extremalG0 : extremalG0.minDegree = 3 := by
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree fun v ↦ ?_)
  · exact (minDegree_le_degree extremalG0 0).trans_eq (degree_extremalG0_of_lt_five (by decide))
  · by_cases hv : v.1 < 5
    · rw [degree_extremalG0_of_lt_five hv]
    · rw [degree_extremalG0_of_five_le (by omega)]; decide

/-- `extremalG0` has maximum vertex degree `5`. -/
@[simp]
theorem maxDegree_extremalG0 : extremalG0.maxDegree = 5 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le fun v ↦ ?_) ?_
  · by_cases hv : v.1 < 5
    · rw [degree_extremalG0_of_lt_five hv]; decide
    · rw [degree_extremalG0_of_five_le (by omega)]
  · exact (degree_extremalG0_of_five_le (v := 5) (by decide)).symm.trans_le
      (degree_le_maxDegree extremalG0 5)

/-! #### `P_5`-freeness of `extremalG0` -/

private def indLow (x : Fin 11) : ℕ := if x.1 < 5 then 1 else 0

private lemma card_low_of_mem_extremalG0 :
    ∀ {e : Finset (Fin 11)}, e ∈ extremalG0.edges →
      #(e.filter fun x : Fin 11 ↦ x.1 < 5) = 1 := by
  have hall : extremalG0List.all
      (fun e ↦ decide (#(e.filter fun x : Fin 11 ↦ x.1 < 5) = 1)) = true := by decide
  intro e he
  rw [edges_extremalG0_eq, List.mem_toFinset] at he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

private lemma card_filter_triple_low {a b c : Fin 11}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    #(({a, b, c} : Finset (Fin 11)).filter fun x : Fin 11 ↦ x.1 < 5) =
      indLow a + indLow b + indLow c := by
  have hab' : a ∉ ({b, c} : Finset (Fin 11)) := by simp [hab, hac]
  have hbc' : b ∉ ({c} : Finset (Fin 11)) := by simp [hbc]
  rw [filter_insert, filter_insert, filter_singleton]
  dsimp only [indLow]
  split_ifs <;> simp_all

private lemma indLow_edge_eq_one {w : Fin 11 → Fin 11} (hwinj : Function.Injective w)
    (hwedge : ∀ j : Fin 5,
      ({w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩,
        w ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin 11)) ∈ extremalG0.edges)
    (j : Fin 5) :
    indLow (w ⟨2 * j.1, by omega⟩) + indLow (w ⟨2 * j.1 + 1, by omega⟩) +
      indLow (w ⟨2 * j.1 + 2, by omega⟩) = 1 := by
  rw [← card_filter_triple_low
    (hwinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
    (hwinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
    (hwinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega))]
  exact card_low_of_mem_extremalG0 (hwedge j)

private def pairColor (a b : Fin 6) : Fin 5 :=
  if ({0, ⟨a.1 + 5, by omega⟩, ⟨b.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0List then 0
  else if ({1, ⟨a.1 + 5, by omega⟩, ⟨b.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0List then 1
  else if ({2, ⟨a.1 + 5, by omega⟩, ⟨b.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0List then 2
  else if ({3, ⟨a.1 + 5, by omega⟩, ⟨b.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0List then 3
  else 4

private lemma pairColor_mem_edges {a b : Fin 6} (hne : a ≠ b) :
    ({⟨(pairColor a b).1, by omega⟩, ⟨a.1 + 5, by omega⟩,
      ⟨b.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0.edges := by
  have hall : (List.finRange 6).all (fun x ↦ (List.finRange 6).all fun y ↦
      (x == y) || decide (({⟨(pairColor x y).1, by omega⟩, ⟨x.1 + 5, by omega⟩,
        ⟨y.1 + 5, by omega⟩} : Finset (Fin 11)) ∈ extremalG0List)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_finRange a))
    b (List.mem_finRange b)
  rcases Bool.or_eq_true_iff.mp h1 with heq | hmem
  · exact (hne (beq_iff_eq.mp heq)).elim
  · rw [edges_extremalG0_eq, List.mem_toFinset]
    exact of_decide_eq_true hmem

private lemma pairColor_eq_of_mem {c u₁ u₂ : Fin 11} (hc : c.1 < 5) (hu₁ : 5 ≤ u₁.1)
    (hu₂ : 5 ≤ u₂.1) (he : ({c, u₁, u₂} : Finset (Fin 11)) ∈ extremalG0.edges) :
    pairColor ⟨u₁.1 - 5, by omega⟩ ⟨u₂.1 - 5, by omega⟩ = ⟨c.1, hc⟩ := by
  have hu_ne : u₁ ≠ u₂ := fun h ↦ by
    subst h
    have hcard : #({c, u₁, u₁} : Finset (Fin 11)) = 3 := extremalG0.edge_card _ he
    have hpair : ({c, u₁, u₁} : Finset (Fin 11)) = {c, u₁} := by simp
    rw [hpair] at hcard
    have hle : #({c, u₁} : Finset (Fin 11)) ≤ 2 := (card_insert_le c {u₁}).trans (by simp)
    omega
  let a : Fin 6 := ⟨u₁.1 - 5, by omega⟩
  let b : Fin 6 := ⟨u₂.1 - 5, by omega⟩
  have ha : (⟨a.1 + 5, by omega⟩ : Fin 11) = u₁ := Fin.ext (by dsimp [a]; omega)
  have hb : (⟨b.1 + 5, by omega⟩ : Fin 11) = u₂ := Fin.ext (by dsimp [b]; omega)
  have hab : a ≠ b := fun h ↦ hu_ne (ha ▸ hb ▸ by congr 1; rw [h])
  have he' : ({⟨(pairColor a b).1, by omega⟩, u₁, u₂} : Finset (Fin 11)) ∈ extremalG0.edges := by
    simpa only [ha, hb] using pairColor_mem_edges hab
  have heq := isLinear_extremalG0.eq_of_pair_subset he he' hu_ne
    (by simp) (by simp) (by simp) (by simp)
  have hcmem : c ∈ ({⟨(pairColor a b).1, by omega⟩, u₁, u₂} : Finset (Fin 11)) :=
    heq ▸ (by simp)
  rcases mem_insert.mp hcmem with hcc | hrest
  · exact Fin.ext (congrArg Fin.val hcc).symm
  · rcases mem_insert.mp hrest with rfl | hcu₂
    · omega
    · rw [mem_singleton.mp hcu₂] at hc; omega

private def extendRainbow : ℕ → Fin 6 → List (Fin 6) → List (Fin 5) → Bool
  | 0, _, _, _ => true
  | k + 1, curr, visU, visC =>
      (List.finRange 6).any fun nxt ↦
        decide (nxt ∉ visU) && decide (pairColor curr nxt ∉ visC) &&
          extendRainbow k nxt (nxt :: visU) (pairColor curr nxt :: visC)

private lemma extendRainbow_eq_true_of_seq {σf : Fin 6 → Fin 6} (hσ_inj : Function.Injective σf)
    {cf : Fin 5 → Fin 5} (hc_inj : Function.Injective cf)
    (hcf : ∀ t : Fin 5, pairColor (σf ⟨t.1, by omega⟩) (σf ⟨t.1 + 1, by omega⟩) = cf t) :
    ∀ (k m : ℕ) (hmk : m + k = 5) (visU : List (Fin 6)) (visC : List (Fin 5)),
      (∀ j : Fin 6, m < j.1 → σf j ∉ visU) →
      (∀ t : Fin 5, m ≤ t.1 → cf t ∉ visC) →
      extendRainbow k (σf ⟨m, by omega⟩) visU visC = true
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, m, hmk, visU, visC, hvisU, hvisC => by
    let nxt : Fin 6 := σf ⟨m + 1, by omega⟩
    let col : Fin 5 := pairColor (σf ⟨m, by omega⟩) nxt
    have hcol : col = cf ⟨m, by omega⟩ := hcf ⟨m, by omega⟩
    have hcol_not : pairColor (σf ⟨m, by omega⟩) nxt ∉ visC := by
      change col ∉ visC
      rw [hcol]
      exact hvisC ⟨m, by omega⟩ (by dsimp; omega)
    refine List.any_eq_true.mpr ⟨nxt, List.mem_finRange nxt, ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hvisU ⟨m + 1, by omega⟩ (by dsimp; omega)),
       decide_eq_true hcol_not⟩, ?_⟩
    refine extendRainbow_eq_true_of_seq hσ_inj hc_inj hcf k (m + 1) (by omega)
      (nxt :: visU) (col :: visC) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
    · rw [List.mem_cons, not_or]
      refine ⟨fun heq ↦ ?_, hvisU j (by omega)⟩
      have hidx := congrArg Fin.val (hσ_inj heq)
      dsimp at hidx; omega
    · rw [List.mem_cons, not_or]
      refine ⟨fun heq ↦ ?_, hvisC t (by omega)⟩
      have hidx := congrArg Fin.val (hc_inj (heq.trans hcol))
      dsimp at hidx; omega

private lemma extendRainbow_five_eq_false (x₀ : Fin 6) :
    extendRainbow 5 x₀ [x₀] [] = false := by
  have hall : (List.finRange 6).all (fun x ↦ !extendRainbow 5 x [x] []) = true := by decide
  simpa using List.all_eq_true.mp hall x₀ (List.mem_finRange x₀)

private lemma sum_fin11 (f : Fin 11 → ℕ) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have hl : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).Nodup := by decide
  have hu : (univ : Finset (Fin 11)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).toFinset := by decide
  rw [hu, List.sum_toFinset _ hl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma triple_swap_first (a b c : Fin 11) :
    ({b, a, c} : Finset (Fin 11)) = {a, b, c} := by
  ext x; simp [or_left_comm]

private lemma triple_rot_right (a b c : Fin 11) :
    ({c, a, b} : Finset (Fin 11)) = {a, b, c} := by
  ext x
  simp only [mem_insert, mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr h1))
    (fun h2 ↦ h2.elim Or.inl (Or.inr ∘ Or.inl)),
    fun h ↦ h.elim (Or.inr ∘ Or.inl)
      (fun h2 ↦ h2.elim (Or.inr ∘ Or.inr) Or.inl)⟩

private def mkIdxC (b0 b9 : Bool) : Fin 5 → Fin 11
  | 0 => if b0 then 0 else 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => if b9 then 9 else 10

private def mkIdxU (b0 b9 : Bool) : Fin 6 → Fin 11
  | 0 => if b0 then 1 else 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => if b9 then 10 else 9

private lemma injective_mkIdxC (b0 b9 : Bool) : Function.Injective (mkIdxC b0 b9) := by
  cases b0 <;> cases b9 <;> decide

private lemma injective_mkIdxU (b0 b9 : Bool) : Function.Injective (mkIdxU b0 b9) := by
  cases b0 <;> cases b9 <;> decide

private lemma cu_edge_mem_of_seq {w : Fin 11 → Fin 11}
    (hwedge : ∀ j : Fin 5,
      ({w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩,
        w ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin 11)) ∈ extremalG0.edges)
    (b0 b9 : Bool) (t : Fin 5) :
    ({w (mkIdxC b0 b9 t), w (mkIdxU b0 b9 ⟨t.1, by omega⟩),
      w (mkIdxU b0 b9 ⟨t.1 + 1, by omega⟩)} : Finset (Fin 11)) ∈ extremalG0.edges := by
  fin_cases t
  · cases b0
    · dsimp [mkIdxC, mkIdxU]; rw [triple_swap_first]; exact hwedge 0
    · exact hwedge 0
  · dsimp [mkIdxC, mkIdxU]; rw [triple_swap_first]; exact hwedge 1
  · dsimp [mkIdxC, mkIdxU]; rw [triple_swap_first]; exact hwedge 2
  · dsimp [mkIdxC, mkIdxU]; rw [triple_swap_first]; exact hwedge 3
  · cases b9
    · dsimp [mkIdxC, mkIdxU]; rw [triple_rot_right]; exact hwedge 4
    · dsimp [mkIdxC, mkIdxU]; rw [triple_swap_first]; exact hwedge 4

/-- The extremal `3`-graph `extremalG0` is `P_5`-free (`¬ (loosePath 3 5).Embeds extremalG0`). -/
theorem not_embeds_loosePath_five_extremalG0 : ¬ (loosePath 3 5).Embeds extremalG0 := by
  intro hemb
  obtain ⟨w, hw⟩ := (exists_isLinearPathSeq_iff_embeds_loosePath extremalG0 5).mpr hemb
  rcases isLinearPathSeq_def extremalG0 5 w ▸ hw with ⟨hwinj, hwedge⟩
  have hwbij : Function.Bijective w := Finite.injective_iff_bijective.mp hwinj
  have hsum_univ : ∑ i : Fin 11, indLow (w i) = 5 := by
    have heq : ∑ i : Fin 11, indLow (w i) =
        ∑ i : Fin 11, indLow (Equiv.ofBijective w hwbij i) := rfl
    rw [heq, Equiv.sum_comp (Equiv.ofBijective w hwbij) indLow]
    decide
  have hexpand := sum_fin11 (fun i ↦ indLow (w i))
  have hE0 := indLow_edge_eq_one hwinj hwedge 0
  have hE1 := indLow_edge_eq_one hwinj hwedge 1
  have hE2 := indLow_edge_eq_one hwinj hwedge 2
  have hE3 := indLow_edge_eq_one hwinj hwedge 3
  have hE4 := indLow_edge_eq_one hwinj hwedge 4
  change indLow (w 0) + indLow (w 1) + indLow (w 2) = 1 at hE0
  change indLow (w 2) + indLow (w 3) + indLow (w 4) = 1 at hE1
  change indLow (w 4) + indLow (w 5) + indLow (w 6) = 1 at hE2
  change indLow (w 6) + indLow (w 7) + indLow (w 8) = 1 at hE3
  change indLow (w 8) + indLow (w 9) + indLow (w 10) = 1 at hE4
  have h2_0 : indLow (w 2) = 0 := by omega
  have h4_0 : indLow (w 4) = 0 := by omega
  have h6_0 : indLow (w 6) = 0 := by omega
  have h8_0 : indLow (w 8) = 0 := by omega
  have h3_1 : indLow (w 3) = 1 := by omega
  have h5_1 : indLow (w 5) = 1 := by omega
  have h7_1 : indLow (w 7) = 1 := by omega
  have h01 : indLow (w 0) + indLow (w 1) = 1 := by omega
  have h910 : indLow (w 9) + indLow (w 10) = 1 := by omega
  have h_ge_of_zero : ∀ {x : Fin 11}, indLow x = 0 → 5 ≤ x.1 := fun {x} hx ↦ by
    dsimp [indLow] at hx; split_ifs at hx; omega
  have h_lt_of_one : ∀ {x : Fin 11}, indLow x = 1 → x.1 < 5 := fun {x} hx ↦ by
    dsimp [indLow] at hx; split_ifs at hx; omega
  let b0 : Bool := decide ((w 0).1 < 5)
  let b9 : Bool := decide ((w 9).1 < 5)
  let c : Fin 5 → Fin 11 := fun t ↦ w (mkIdxC b0 b9 t)
  let u : Fin 6 → Fin 11 := fun i ↦ w (mkIdxU b0 b9 i)
  have hc_inj : Function.Injective c := hwinj.comp (injective_mkIdxC b0 b9)
  have hu_inj : Function.Injective u := hwinj.comp (injective_mkIdxU b0 b9)
  have hc_lt : ∀ t : Fin 5, (c t).1 < 5 := fun t ↦ by
    fin_cases t
    · dsimp [c, mkIdxC, b0]
      by_cases h0 : (w 0).1 < 5
      · simp [h0]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h0z : indLow (w 0) = 0 := by dsimp [indLow]; simp [h0]
        exact h_lt_of_one (by omega)
    · exact h_lt_of_one h3_1
    · exact h_lt_of_one h5_1
    · exact h_lt_of_one h7_1
    · dsimp [c, mkIdxC, b9]
      by_cases h9 : (w 9).1 < 5
      · simp [h9]
      · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h9z : indLow (w 9) = 0 := by dsimp [indLow]; simp [h9]
        exact h_lt_of_one (by omega)
  have hu_ge : ∀ i : Fin 6, 5 ≤ (u i).1 := fun i ↦ by
    fin_cases i
    · dsimp [u, mkIdxU, b0]
      by_cases h0 : (w 0).1 < 5
      · simp only [h0, decide_true, ↓reduceIte]
        have h0o : indLow (w 0) = 1 := by dsimp [indLow]; simp [h0]
        exact h_ge_of_zero (by omega)
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · exact h_ge_of_zero h2_0
    · exact h_ge_of_zero h4_0
    · exact h_ge_of_zero h6_0
    · exact h_ge_of_zero h8_0
    · dsimp [u, mkIdxU, b9]
      by_cases h9 : (w 9).1 < 5
      · simp only [h9, decide_true, ↓reduceIte]
        have h9o : indLow (w 9) = 1 := by dsimp [indLow]; simp [h9]
        exact h_ge_of_zero (by omega)
      · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hcu_edges : ∀ t : Fin 5,
      ({c t, u ⟨t.1, by omega⟩, u ⟨t.1 + 1, by omega⟩} : Finset (Fin 11)) ∈
        extremalG0.edges := cu_edge_mem_of_seq hwedge b0 b9
  let σf : Fin 6 → Fin 6 := fun i ↦ ⟨(u i).1 - 5, by omega⟩
  have hσ_inj : Function.Injective σf := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    have hi := hu_ge i; have hj := hu_ge j
    exact hu_inj (Fin.ext (by dsimp [σf] at hv; omega))
  let cf : Fin 5 → Fin 5 := fun t ↦ ⟨(c t).1, hc_lt t⟩
  have hcf_inj : Function.Injective cf := fun s t hst ↦ by
    have hv : (cf s).1 = (cf t).1 := congrArg Fin.val hst
    exact hc_inj (Fin.ext hv)
  have hcf_eq : ∀ t : Fin 5,
      pairColor (σf ⟨t.1, by omega⟩) (σf ⟨t.1 + 1, by omega⟩) = cf t := fun t ↦
    pairColor_eq_of_mem (hc_lt t) (hu_ge ⟨t.1, by omega⟩) (hu_ge ⟨t.1 + 1, by omega⟩)
      (hcu_edges t)
  have htrue : extendRainbow 5 (σf 0) [σf 0] [] = true :=
    extendRainbow_eq_true_of_seq hσ_inj hcf_inj hcf_eq 5 0 rfl [σf 0] []
      (fun j hj ↦ by
        rw [List.mem_singleton]
        intro heq
        have hidx := congrArg Fin.val (hσ_inj heq)
        dsimp at hidx; omega)
      (fun _ _ ↦ List.not_mem_nil)
  rw [extendRainbow_five_eq_false (σf 0)] at htrue
  exact Bool.false_ne_true htrue

/-- **Joint non-vacuity witness**: `extremalG0` satisfies every hypothesis of
`IsExtremalCandidate`. -/
theorem isExtremalCandidate_extremalG0 : IsExtremalCandidate extremalG0 where
  isLinear := isLinear_extremalG0
  isConnected := isConnected_extremalG0
  not_embeds_p5 := not_embeds_loosePath_five_extremalG0
  dense := by rw [Fintype.card_fin, card_edges_extremalG0]
  proper_induce_le T hT := by
    rw [Fintype.card_fin] at hT
    have hle : Fintype.card ↥T ≤ 10 := by rw [Fintype.card_coe]; omega
    have hbound := mul_card_edges_le_of_isLinear_of_card_le_ten
      (extremalG0.restrict T) (isLinear_extremalG0.restrict T) hle
    rwa [card_edges_restrict, Fintype.card_coe] at hbound

end ExtremalG0

/-! ### 4. Connected Embeddings into `disjointCopies` and the Extremal Family `m · G₀` -/

section DisjointCopiesExtremal

/-- A connected `r`-uniform hypergraph `F` embeds into `disjointCopies m H` if and only if `0 < m`
and `F` embeds into `H`: any embedding maps all vertices of `F` into a single copy fiber. -/
theorem embeds_disjointCopies_iff_of_isConnected {r m : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hconn : F.toHypergraph.IsConnected) :
    F.Embeds (disjointCopies m H) ↔ 0 < m ∧ F.Embeds H := by
  constructor
  · intro hemb
    obtain ⟨u₀, hu₀⟩ := hconn.1
    obtain ⟨f, hf⟩ := embeds_iff.mp hemb
    obtain ⟨hfinj, hfhom⟩ := isEmbed_iff.mp hf
    have hm : 0 < m := (f u₀).1.pos
    have hconst : ∀ u : U, (f u).1 = (f u₀).1 := fun u ↦ by
      have hreach : F.toHypergraph.VertReachable u₀ u := hconn.2 hu₀ (by simp)
      rcases hreach with ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | @tail x y _ hadj ih =>
        rcases hadj with ⟨s, hs, hx, hy⟩
        rw [toHypergraph_edgeSet] at hs
        rcases hs with ⟨e, heF, rfl⟩
        have himg : e.image f ∈ (disjointCopies m H).edges := hfhom.image_mem heF
        obtain ⟨i, e₀, _, hmap⟩ := mem_edges_disjointCopies_iff.mp himg
        have hfx : f x ∈ e₀.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ :=
          hmap ▸ mem_image_of_mem f hx
        have hfy : f y ∈ e₀.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ :=
          hmap ▸ mem_image_of_mem f hy
        rcases mem_map.mp hfx with ⟨_, _, hpx⟩
        rcases mem_map.mp hfy with ⟨_, _, hpy⟩
        have hxi : (f x).1 = i := (Prod.ext_iff.mp hpx).1.symm
        have hyi : (f y).1 = i := (Prod.ext_iff.mp hpy).1.symm
        exact hyi.trans (hxi.symm.trans ih)
    let g : U → V := fun u ↦ (f u).2
    have hginj : Function.Injective g := fun u₁ u₂ hg ↦
      hfinj (Prod.ext ((hconst u₁).trans (hconst u₂).symm) hg)
    refine ⟨hm, embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e heF ↦ ?_⟩⟩⟩
    obtain ⟨i, e₀, he₀H, hmap⟩ := mem_edges_disjointCopies_iff.mp (hfhom.image_mem heF)
    have hproj : e.image g = e₀ := by
      have h1 : (e.image f).image Prod.snd = e.image g := by
        rw [image_image]; rfl
      rw [← h1, ← hmap, map_eq_image, image_image]
      exact image_id
    rwa [hproj]
  · rintro ⟨hm, hemb⟩
    obtain ⟨g, hg⟩ := embeds_iff.mp hemb
    obtain ⟨hginj, hghom⟩ := isEmbed_iff.mp hg
    let i₀ : Fin m := ⟨0, hm⟩
    let f : U → Fin m × V := fun u ↦ (i₀, g u)
    have hfinj : Function.Injective f := fun u₁ u₂ hf ↦ hginj (Prod.ext_iff.mp hf).2
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e heF ↦ ?_⟩⟩
    refine mem_edges_disjointCopies_iff.mpr ⟨i₀, e.image g, hghom.image_mem heF, ?_⟩
    rw [map_eq_image, image_image]
    rfl

/-- If `F` is connected and does not embed into `H`, then `F` does not embed into `disjointCopies m
H` for any `m : ℕ`. -/
theorem not_embeds_disjointCopies_of_isConnected {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hconn : F.toHypergraph.IsConnected) (hfree : ¬ F.Embeds H) (m : ℕ) :
    ¬ F.Embeds (disjointCopies m H) := fun hemb ↦
  hfree ((embeds_disjointCopies_iff_of_isConnected hconn).mp hemb).2

/-- The vertex-disjoint union `disjointCopies m extremalG0` of `m` copies of `G₀` is linear. -/
theorem isLinear_disjointCopies_extremalG0 (m : ℕ) :
    (disjointCopies m extremalG0).IsLinear :=
  isLinear_extremalG0.disjointCopies m

/-- For every `m : ℕ`, `disjointCopies m extremalG0` contains no copy of `P_5`. -/
theorem not_embeds_loosePath_five_disjointCopies_extremalG0 (m : ℕ) :
    ¬ (loosePath 3 5).Embeds (disjointCopies m extremalG0) := by
  have hconn : (loosePath 3 5).toHypergraph.IsConnected :=
    ((isLooseHypertree_iff_isLooseForest_and_isConnected (by decide) (loosePath 3 5)).mp
      (isLooseHypertree_loosePath (by decide) 5)).2
  exact not_embeds_disjointCopies_of_isConnected hconn not_embeds_loosePath_five_extremalG0 m

/-- `disjointCopies m extremalG0` has `15 * m` hyperedges. -/
@[scoped simp]
theorem card_edges_disjointCopies_extremalG0 (m : ℕ) :
    #(disjointCopies m extremalG0).edges = 15 * m := by
  rw [card_edges_disjointCopies (by decide) m extremalG0, card_edges_extremalG0, mul_comm]

/-- `disjointCopies m extremalG0` achieves exact equality `11 * |E| = 15 * |V|`. -/
theorem eleven_mul_card_edges_disjointCopies_extremalG0 (m : ℕ) :
    11 * #(disjointCopies m extremalG0).edges = 15 * Fintype.card (Fin m × Fin 11) := by
  rw [card_edges_disjointCopies_extremalG0, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Extremal construction lower bound: `15 * m ≤ ex_L(11 * m, P_5)` for every `m : ℕ`. -/
theorem fifteen_mul_le_linearExtremalNumber_loosePath_five (m : ℕ) :
    15 * m ≤ (loosePath 3 5).linearExtremalNumber (11 * m) := by
  have hle := card_edges_le_linearExtremalNumber_of_fintype
    (not_embeds_loosePath_five_disjointCopies_extremalG0 m)
    (isLinear_disjointCopies_extremalG0 m)
  rw [card_edges_disjointCopies_extremalG0, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm m 11] at hle
  exact hle

end DisjointCopiesExtremal

end Papers.arxiv_2601_19068
