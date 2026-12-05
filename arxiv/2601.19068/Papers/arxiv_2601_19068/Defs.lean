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

public import PaperLib.Combinatorics.Hypergraph.LinearPathTuran

/-!
# Shared Definitions, Small `3`-Graphs, Extremal Graph `G₀`, and Density Lemma for `P_5`

This module formalizes the foundational definitions, small linear `3`-graphs, extremal `11`-vertex
hypergraph `G₀`, standing extremal-candidate invariants, Lemma 2.1,
`k`-centers and center pairs, subset-connecting paths, and edge-labeled link graphs for
`arXiv:2601.19068v1`.

## Main declarations

- `Papers.arxiv_2601_19068.incEdgesAt`, `incEdgesSet`, `card_incEdgesSet_eq_add`,
  `card_edges_eq_induce_compl_add_incEdgesSet`: vertex-subset incidence families `E_i(S)` (`i =
  1, 2, 3`) and `E(S)`.
- `Papers.arxiv_2601_19068.graphL8`, `graphL11`, `graphL12`, `graphL13`, `graphL14`, `graphL15`,
  `graphL16`, `extremalG0`: Colbourn–Dinitz small linear `3`-graphs with `4` edges and the
  `11`-vertex, `15`-edge extremal linear `3`-graph `G₀`.
- `Papers.arxiv_2601_19068.IsExtremalCandidate`, `eleven_le_card_of_isLinear_dense`,
  `IsExtremalCandidate.mul_card_le_incEdgesSet`, `IsExtremalCandidate.card_incEdgesSet_rat_ge`,
  `IsExtremalCandidate.two_le_minDegree`: standing minimal-counterexample / extremal-component
  hypotheses and Lemma 2.1.
- `Papers.arxiv_2601_19068.IsLinearPathSeq`, `IsKCenter`, `IsCenter`, `IsStarSubgraph`,
  `IsCenterPair`, `centerPairs`, `twoCenters`, `maxDisjointCenterPairs`, `ConnectsSubsets`,
  `EdgeConnectsSubsets`: Section 3 structural invariants.
- `Papers.arxiv_2601_19068.linkGraph`, `linkLabel`, `linkColorGraph`, `HasEdgeDegreeGe`:
  Section 4 edge-labeled link graph `(H, l) = L(G, S)` and edge degree-list comparison.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 236–292: `extremalG0`.
  - Lines 301–307: `incEdgesAt`, `incEdgesSet`.
  - Lines 310–432: `graphL8`, `graphL11`, `graphL12`, `graphL13`,
    `graphL14`, `graphL15`, `graphL16`.
  - Lines 435–443: `IsExtremalCandidate`,
    `eleven_le_card_of_isLinear_dense`, `IsExtremalCandidate.mul_card_le_incEdgesSet`,
    `IsExtremalCandidate.card_incEdgesSet_rat_ge`, `IsExtremalCandidate.two_le_minDegree`.
  - Lines 461–469: `IsKCenter`, `IsCenter`, `IsStarSubgraph`, `IsCenterPair`, `centerPairs`,
    `twoCenters`, `maxDisjointCenterPairs`.
  - Lines 633–635: `ConnectsSubsets`, `EdgeConnectsSubsets`.
  - Lines 1500–1516: `linkGraph`, `linkLabel`, `linkColorGraph`, `HasEdgeDegreeGe`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for statement discrepancies in
Example 3.3 and Proposition 3.4).
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Set-Incidence Hyperedge Families `E_i(S)` and `E(S)` -/

section IncidenceFamilies

variable {V : Type*} [DecidableEq V]

/-- For a `3`-uniform hypergraph `G` and vertex subset `S : Finset V`, `incEdgesAt G S i` denotes
`E_i(S) = {e ∈ G.edges | #(e ∩ S) = i}`. -/
def incEdgesAt (G : UniformHypergraph 3 V) (S : Finset V) (i : ℕ) : Finset (Finset V) :=
  G.edges.filter fun e ↦ #(e ∩ S) = i

lemma incEdgesAt_def (G : UniformHypergraph 3 V) (S : Finset V) (i : ℕ) :
    incEdgesAt G S i = G.edges.filter fun e ↦ #(e ∩ S) = i := by rfl

@[simp, grind =]
theorem mem_incEdgesAt_iff {G : UniformHypergraph 3 V} {S : Finset V} {i : ℕ} {e : Finset V} :
    e ∈ incEdgesAt G S i ↔ e ∈ G.edges ∧ #(e ∩ S) = i := by
  rw [incEdgesAt_def, mem_filter]

/-- For a `3`-uniform hypergraph `G` and vertex subset `S : Finset V`, `incEdgesSet G S` denotes
`E(S) = {e ∈ G.edges | (e ∩ S).Nonempty}`, the set of all hyperedges incident to `S`. -/
def incEdgesSet (G : UniformHypergraph 3 V) (S : Finset V) : Finset (Finset V) :=
  G.edges.filter fun e ↦ (e ∩ S).Nonempty

lemma incEdgesSet_def (G : UniformHypergraph 3 V) (S : Finset V) :
    incEdgesSet G S = G.edges.filter fun e ↦ (e ∩ S).Nonempty := by rfl

@[simp, grind =]
theorem mem_incEdgesSet_iff {G : UniformHypergraph 3 V} {S : Finset V} {e : Finset V} :
    e ∈ incEdgesSet G S ↔ e ∈ G.edges ∧ (e ∩ S).Nonempty := by
  rw [incEdgesSet_def, mem_filter]

/-- `E_3(S)` coincides with the hyperedge set `(G.induce S).edges` of the induced subhypergraph
`G[S]`. -/
@[simp]
theorem incEdgesAt_three_eq_induce (G : UniformHypergraph 3 V) (S : Finset V) :
    incEdgesAt G S 3 = (G.induce S).edges := by
  ext e
  rw [mem_incEdgesAt_iff, mem_induce_edges_iff]
  refine and_congr_right fun he ↦ ?_
  have he3 : #e = 3 := G.edge_card e he
  constructor
  · intro hcard
    have heq : e ∩ S = e :=
      Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    exact heq ▸ inter_subset_right
  · intro hsub
    rw [inter_eq_left.mpr hsub, he3]

/-- The `3`-intersecting edge family `E_3(S)` has the same cardinality as `(G.induce S).edges`. -/
theorem card_incEdgesAt_three (G : UniformHypergraph 3 V) (S : Finset V) :
    #(incEdgesAt G S 3) = #(G.induce S).edges := by
  rw [incEdgesAt_three_eq_induce]

/-- On a finite vertex type `V`, `E_0(S)` coincides with `(G.induce Sᶜ).edges`. -/
@[simp]
theorem incEdgesAt_zero_eq_induce_compl [Fintype V] (G : UniformHypergraph 3 V) (S : Finset V) :
    incEdgesAt G S 0 = (G.induce (Sᶜ : Finset V)).edges := by
  ext e
  rw [mem_incEdgesAt_iff, mem_induce_edges_iff, card_eq_zero, ← disjoint_iff_inter_eq_empty,
    subset_compl_iff_disjoint_right]

/-- `E(S)` decomposes as `E_1(S) ∪ E_2(S) ∪ E_3(S)`. -/
theorem incEdgesSet_eq_union (G : UniformHypergraph 3 V) (S : Finset V) :
    incEdgesSet G S = incEdgesAt G S 1 ∪ incEdgesAt G S 2 ∪ incEdgesAt G S 3 := by
  ext e
  simp only [mem_incEdgesSet_iff, mem_union, mem_incEdgesAt_iff]
  constructor
  · rintro ⟨he, hne⟩
    have hpos : 0 < #(e ∩ S) := card_pos.mpr hne
    have hle : #(e ∩ S) ≤ 3 := (card_le_card inter_subset_left).trans_eq (G.edge_card e he)
    rcases (by omega : #(e ∩ S) = 1 ∨ #(e ∩ S) = 2 ∨ #(e ∩ S) = 3) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨he, h1⟩)
    · exact Or.inl (Or.inr ⟨he, h2⟩)
    · exact Or.inr ⟨he, h3⟩
  · rintro ((⟨he, h1⟩ | ⟨he, h2⟩) | ⟨he, h3⟩) <;>
      exact ⟨he, card_pos.mp (by omega)⟩

/-- Cardinality decomposition `|E(S)| = |E_1(S)| + |E_2(S)| + |E_3(S)|`. -/
theorem card_incEdgesSet_eq_add (G : UniformHypergraph 3 V) (S : Finset V) :
    #(incEdgesSet G S) =
      #(incEdgesAt G S 1) + #(incEdgesAt G S 2) + #(incEdgesAt G S 3) := by
  have hd12 : Disjoint (incEdgesAt G S 1) (incEdgesAt G S 2) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (mem_incEdgesAt_iff.mp h1).2; have := (mem_incEdgesAt_iff.mp h2).2; omega
  have hd123 : Disjoint (incEdgesAt G S 1 ∪ incEdgesAt G S 2) (incEdgesAt G S 3) :=
    disjoint_left.mpr fun _ h12 h3 ↦ by
      have := (mem_incEdgesAt_iff.mp h3).2
      rcases mem_union.mp h12 with h1 | h2
      · have := (mem_incEdgesAt_iff.mp h1).2; omega
      · have := (mem_incEdgesAt_iff.mp h2).2; omega
  rw [incEdgesSet_eq_union, card_union_of_disjoint hd123, card_union_of_disjoint hd12]

@[simp]
theorem incEdgesSet_empty (G : UniformHypergraph 3 V) : incEdgesSet G ∅ = ∅ := by
  ext e; simp

@[simp]
theorem incEdgesSet_univ [Fintype V] (G : UniformHypergraph 3 V) :
    incEdgesSet G univ = G.edges := by
  ext e
  simp only [mem_incEdgesSet_iff, inter_univ, and_iff_left_iff_imp]
  intro he
  exact card_pos.mp (by rw [G.edge_card e he]; decide)

@[simp]
theorem incEdgesSet_singleton (G : UniformHypergraph 3 V) (v : V) :
    incEdgesSet G {v} = G.incEdges v := by
  ext e
  simp only [mem_incEdgesSet_iff, mem_incEdges_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx⟩ ↦ ?_, fun hv ↦ ⟨v, mem_inter.mpr ⟨hv, by simp⟩⟩⟩
  rcases mem_inter.mp hx with ⟨hxe, hxv⟩
  rwa [mem_singleton.mp hxv] at hxe

/-- The number of edges incident to `{v}` equals the degree of `v` in `G`. -/
theorem card_incEdgesSet_singleton (G : UniformHypergraph 3 V) (v : V) :
    #(incEdgesSet G {v}) = G.degree v := by
  rw [incEdgesSet_singleton, degree_def]

/-- Hyperedges incident to `S ∪ T` equal the union of hyperedges incident to `S` and `T`. -/
theorem incEdgesSet_union (G : UniformHypergraph 3 V) (S T : Finset V) :
    incEdgesSet G (S ∪ T) = incEdgesSet G S ∪ incEdgesSet G T := by
  ext e
  simp only [mem_incEdgesSet_iff, mem_union, inter_union_distrib_left]
  exact ⟨fun ⟨he, x, hx⟩ ↦ (mem_union.mp hx).elim (fun h ↦ Or.inl ⟨he, x, h⟩)
      (fun h ↦ Or.inr ⟨he, x, h⟩),
    fun h ↦ h.elim (fun ⟨he, x, hx⟩ ↦ ⟨he, x, mem_union_left _ hx⟩)
      (fun ⟨he, x, hx⟩ ↦ ⟨he, x, mem_union_right _ hx⟩)⟩

/-- Complement partition `#G.edges = #(G.induce Sᶜ).edges + #(incEdgesSet G S)` on a finite vertex
type `V`. -/
theorem card_edges_eq_induce_compl_add_incEdgesSet [Fintype V] (G : UniformHypergraph 3 V)
    (S : Finset V) :
    #G.edges = #(G.induce (Sᶜ : Finset V)).edges + #(incEdgesSet G S) := by
  have hd : Disjoint (G.induce (Sᶜ : Finset V)).edges (incEdgesSet G S) :=
    disjoint_left.mpr fun e h0 hne ↦ by
      rw [← incEdgesAt_zero_eq_induce_compl, mem_incEdgesAt_iff] at h0
      have hpos := card_pos.mpr (mem_incEdgesSet_iff.mp hne).2
      omega
  have hu : (G.induce (Sᶜ : Finset V)).edges ∪ incEdgesSet G S = G.edges := by
    ext e
    rw [mem_union, ← incEdgesAt_zero_eq_induce_compl, mem_incEdgesAt_iff, mem_incEdgesSet_iff,
      card_eq_zero]
    by_cases hne : (e ∩ S).Nonempty
    · simp [hne, hne.ne_empty]
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  rw [← card_union_of_disjoint hd, hu]

end IncidenceFamilies

/-! ### 2. Small Linear `3`-Graphs (`L_8`–`L_{16}`) and Extremal Graph `G₀` -/

section SmallGraphs

private def mkUniform3 {n : ℕ} (E : Finset (Finset (Fin n))) (h : ∀ e ∈ E, #e = 3) :
    UniformHypergraph 3 (Fin n) :=
  ⟨E, h⟩

/-- The `9`-vertex, `4`-edge linear `3`-graph `L_8` with hyperedges `{0, 1, 2}`, `{2, 3, 4}`,
`{4, 5, 6}`, `{4, 7, 8}`. -/
def graphL8 : UniformHypergraph 3 (Fin 9) :=
  mkUniform3 {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL8 : graphL8.edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {4, 7, 8}} := by rfl

/-- The `8`-vertex, `4`-edge linear `3`-graph `L_{11}` with hyperedges `{0, 1, 2}`, `{2, 3, 4}`,
`{0, 4, 5}`, `{0, 6, 7}`. -/
def graphL11 : UniformHypergraph 3 (Fin 8) :=
  mkUniform3 {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL11 : graphL11.edges = {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {0, 6, 7}} := by rfl

/-- The `8`-vertex, `4`-edge linear `3`-graph `L_{12}` with hyperedges `{0, 1, 2}`, `{2, 3, 4}`,
`{0, 4, 5}`, `{1, 6, 7}`. -/
def graphL12 : UniformHypergraph 3 (Fin 8) :=
  mkUniform3 {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL12 : graphL12.edges = {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {1, 6, 7}} := by rfl

/-- The `9`-vertex, `4`-edge linear `3`-graph `L_{13}` with hyperedges `{0, 1, 2}`, `{0, 3, 4}`,
`{1, 5, 6}`, `{2, 7, 8}`. -/
def graphL13 : UniformHypergraph 3 (Fin 9) :=
  mkUniform3 {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL13 : graphL13.edges = {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}} := by rfl

/-- The `7`-vertex, `4`-edge linear `3`-graph `L_{14}` with hyperedges `{0, 1, 2}`, `{2, 3, 4}`,
`{4, 5, 6}`, `{0, 3, 6}`. -/
def graphL14 : UniformHypergraph 3 (Fin 7) :=
  mkUniform3 {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL14 : graphL14.edges = {{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {0, 3, 6}} := by rfl

/-- The `7`-vertex, `4`-edge linear `3`-graph `L_{15}` with hyperedges `{0, 1, 2}`, `{2, 3, 4}`,
`{0, 4, 5}`, `{2, 5, 6}`. -/
def graphL15 : UniformHypergraph 3 (Fin 7) :=
  mkUniform3 {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL15 : graphL15.edges = {{0, 1, 2}, {2, 3, 4}, {0, 4, 5}, {2, 5, 6}} := by rfl

/-- The `6`-vertex, `4`-edge Pasch configuration `L_{16}` with hyperedges `{0, 1, 2}`, `{0, 3, 4}`,
`{2, 3, 5}`, `{1, 4, 5}`. -/
def graphL16 : UniformHypergraph 3 (Fin 6) :=
  mkUniform3 {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}} (by
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide)

lemma edges_graphL16 : graphL16.edges = {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {1, 4, 5}} := by rfl

/-- The `11`-vertex, `15`-edge extremal linear `3`-graph `G₀`, with vertices `0..4` representing
degree-`3` vertices `v_1, ..., v_5` and vertices `5..10` representing degree-`5` vertices
`u_1, ..., u_6`. -/
def extremalG0 : UniformHypergraph 3 (Fin 11) :=
  mkUniform3
    {{0, 5, 6}, {0, 7, 9}, {0, 8, 10},
     {1, 5, 9}, {1, 6, 10}, {1, 7, 8},
     {2, 5, 7}, {2, 6, 8}, {2, 9, 10},
     {3, 5, 8}, {3, 6, 9}, {3, 7, 10},
     {4, 5, 10}, {4, 6, 7}, {4, 8, 9}}
    (by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

lemma edges_extremalG0 :
    extremalG0.edges =
      {{0, 5, 6}, {0, 7, 9}, {0, 8, 10},
       {1, 5, 9}, {1, 6, 10}, {1, 7, 8},
       {2, 5, 7}, {2, 6, 8}, {2, 9, 10},
       {3, 5, 8}, {3, 6, 9}, {3, 7, 10},
       {4, 5, 10}, {4, 6, 7}, {4, 8, 9}} := by rfl

end SmallGraphs

/-! ### 3. Standing Extremal-Candidate Hypothesis and Lemma 2.1 -/

section ExtremalCandidate

variable {V : Type*} [Fintype V]

/-- Every nonempty linear `3`-uniform hypergraph `H` on `n = |V|` vertices with
`15 * n ≤ 11 * #H.edges` has at least `11` vertices. -/
theorem eleven_le_card_of_isLinear_dense (H : UniformHypergraph 3 V) (hlin : H.IsLinear)
    (hne : 1 ≤ Fintype.card V) (hdense : 15 * Fintype.card V ≤ 11 * #H.edges) :
    11 ≤ Fintype.card V := by
  classical
  have hdeg : ∀ v : V, H.degree v ≤ (Fintype.card V - 1) / 2 := fun v ↦ by
    have h2 := hlin.degree_mul_sub_one_le v
    omega
  have hsum : 3 * #H.edges ≤ Fintype.card V * ((Fintype.card V - 1) / 2) := by
    rw [← H.sum_degree_eq_mul_card_edges]
    calc ∑ v : V, H.degree v
        ≤ ∑ _v : V, ((Fintype.card V - 1) / 2) := sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card V * ((Fintype.card V - 1) / 2) := by
        rw [sum_const, card_univ, smul_eq_mul]
  by_contra hlt
  set n := Fintype.card V
  have hdense' : 15 * n ≤ 11 * #H.edges := hdense
  have hsum' : 3 * #H.edges ≤ n * ((n - 1) / 2) := hsum
  rcases (by omega :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10) with
    h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hdense' hsum'; omega)

/-- Conversely, every linear `3`-uniform hypergraph `H` on `n ≤ 10` vertices unconditionally
satisfies `11 * #H.edges ≤ 15 * n`. -/
theorem mul_card_edges_le_of_isLinear_of_card_le_ten (H : UniformHypergraph 3 V)
    (hlin : H.IsLinear) (hle : Fintype.card V ≤ 10) :
    11 * #H.edges ≤ 15 * Fintype.card V := by
  by_cases h0 : Fintype.card V = 0
  · have hempty : H.edges = ∅ := by
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      have := H.edge_card e he
      have : #e ≤ Fintype.card V := card_le_univ e
      omega
    simp [hempty, h0]
  · by_contra hgt
    have h11 := eleven_le_card_of_isLinear_dense H hlin (by omega) (by omega)
    omega

variable [DecidableEq V]

/-- Minimal-counterexample and extremal-component predicate for a connected `P_5`-free linear
`3`-uniform hypergraph `G` on `V`: `15 * |V| ≤ 11 * #G.edges`, and every proper vertex subset `T`
(`#T < |V|`) satisfies `11 * #(G.induce T).edges ≤ 15 * #T`. -/
structure IsExtremalCandidate (G : UniformHypergraph 3 V) : Prop where
  /-- `G` is linear. -/
  isLinear : G.IsLinear
  /-- `G` is connected. -/
  isConnected : G.toHypergraph.IsConnected
  /-- `G` contains no `P_5` (`loosePath 3 5`). -/
  not_embeds_p5 : ¬ (loosePath 3 5).Embeds G
  /-- `G` has edge density at least `15 / 11`. -/
  dense : 15 * Fintype.card V ≤ 11 * #G.edges
  /-- Every proper vertex subset induces at most `(15 / 11) * #T` edges. -/
  proper_induce_le : ∀ ⦃T : Finset V⦄, #T < Fintype.card V → 11 * #(G.induce T).edges ≤ 15 * #T

/-- Every extremal candidate has at least one vertex. -/
theorem IsExtremalCandidate.one_le_card {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) :
    1 ≤ Fintype.card V := by
  rcases hG.isConnected.1 with ⟨v, _⟩
  have : Nonempty V := ⟨v⟩
  exact Fintype.card_pos

/-- The vertex type of an extremal candidate is nonempty. -/
theorem IsExtremalCandidate.nonempty {G : UniformHypergraph 3 V} (hG : IsExtremalCandidate G) :
    Nonempty V := by
  rcases hG.isConnected.1 with ⟨v, _⟩
  exact ⟨v⟩

/-- Every extremal candidate has at least `11` vertices. -/
theorem IsExtremalCandidate.eleven_le_card {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) : 11 ≤ Fintype.card V :=
  eleven_le_card_of_isLinear_dense G hG.isLinear hG.one_le_card hG.dense

/-- For every vertex subset `S : Finset V` of an extremal candidate `G`,
`15 * #S ≤ 11 * #(incEdgesSet G S)`. -/
theorem IsExtremalCandidate.mul_card_le_incEdgesSet {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) (S : Finset V) :
    15 * #S ≤ 11 * #(incEdgesSet G S) := by
  by_cases hS : S = ∅
  · subst hS; simp
  · have hpos : 0 < #S := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
    have hle : #S ≤ Fintype.card V := card_le_univ S
    have hlt : #(Sᶜ : Finset V) < Fintype.card V := by
      rw [card_compl]; omega
    have hind := hG.proper_induce_le hlt
    have hpart := card_edges_eq_induce_compl_add_incEdgesSet G S
    have hcompl : #(Sᶜ : Finset V) + #S = Fintype.card V := card_compl_add_card S
    have hdense := hG.dense
    omega

/-- Rational edge-incidence lower bound `(15 / 11) * |S| ≤ |E(S)|` for every vertex subset
`S : Finset V` of an extremal candidate `G`. -/
theorem IsExtremalCandidate.card_incEdgesSet_rat_ge {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) (S : Finset V) :
    (15 : ℚ) / 11 * (#S : ℚ) ≤ (#(incEdgesSet G S) : ℚ) := by
  have h := hG.mul_card_le_incEdgesSet S
  have hq : (15 : ℚ) * (#S : ℚ) ≤ 11 * (#(incEdgesSet G S) : ℚ) := by exact_mod_cast h
  linarith

/-- Every vertex in an extremal candidate `G` has degree at least `2`. -/
theorem IsExtremalCandidate.two_le_degree {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) (v : V) : 2 ≤ G.degree v := by
  have h := hG.mul_card_le_incEdgesSet {v}
  rw [card_singleton, card_incEdgesSet_singleton] at h
  omega

/-- Every extremal candidate `G` has minimum degree at least `2`. -/
theorem IsExtremalCandidate.two_le_minDegree {G : UniformHypergraph 3 V}
    (hG : IsExtremalCandidate G) : 2 ≤ @UniformHypergraph.minDegree 3 V _ _ hG.nonempty G := by
  let _ : Nonempty V := hG.nonempty
  exact le_minDegree_of_forall_le_degree hG.two_le_degree

end ExtremalCandidate

/-! ### 4. Ordered Linear Paths, `k`-Centers, Center Pairs, `γ(U)`, and Connecting Paths -/

section CentersAndPaths

variable {V : Type*}

/-- An ordered vertex sequence `w : Fin (2 * k + 1) → V` is a **linear path of length `k`** in `U`
if `w` is injective and `{w(2j), w(2j+1), w(2j+2)} ∈ U.edges` for every `j : Fin k`. -/
def IsLinearPathSeq [DecidableEq V] (U : UniformHypergraph 3 V) (k : ℕ)
    (w : Fin (2 * k + 1) → V) : Prop :=
  Function.Injective w ∧
    ∀ j : Fin k,
      ({w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩, w ⟨2 * j.1 + 2, by omega⟩} : Finset V) ∈
        U.edges

lemma isLinearPathSeq_def [DecidableEq V] (U : UniformHypergraph 3 V) (k : ℕ)
    (w : Fin (2 * k + 1) → V) :
    IsLinearPathSeq U k w =
      (Function.Injective w ∧
        ∀ j : Fin k,
          ({w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩,
            w ⟨2 * j.1 + 2, by omega⟩} : Finset V) ∈ U.edges) := by rfl

/-- Existence of an ordered linear path sequence of length `k` in `U` is equivalent to
`(loosePath 3 k).Embeds U`. -/
theorem exists_isLinearPathSeq_iff_embeds_loosePath [DecidableEq V] (U : UniformHypergraph 3 V)
    (k : ℕ) :
    (∃ w : Fin (2 * k + 1) → V, IsLinearPathSeq U k w) ↔ (loosePath 3 k).Embeds U := by
  let castEquiv : Fin (1 + (3 - 1) * k) ≃ Fin (2 * k + 1) := finCongr (by omega)
  have hedge_eq : ∀ (w : Fin (2 * k + 1) → V) (j : Fin k),
      (loosePathEdge 3 k j).image (w ∘ castEquiv) =
        {w ⟨2 * j.1, by omega⟩, w ⟨2 * j.1 + 1, by omega⟩, w ⟨2 * j.1 + 2, by omega⟩} := by
    intro w j
    ext v
    simp only [mem_image, mem_loosePathEdge_iff, Function.comp_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have hx : x.1 = 2 * j.1 ∨ x.1 = 2 * j.1 + 1 ∨ x.1 = 2 * j.1 + 2 := by omega
      rcases hx with hx | hx | hx
      · left; congr 1; exact Fin.ext hx
      · right; left; congr 1; exact Fin.ext hx
      · right; right; congr 1; exact Fin.ext hx
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨2 * j.1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
          congrArg w (Fin.ext rfl)⟩
      · exact ⟨⟨2 * j.1 + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
          congrArg w (Fin.ext rfl)⟩
      · exact ⟨⟨2 * j.1 + 2, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
          congrArg w (Fin.ext rfl)⟩
  constructor
  · rintro ⟨w, hwinj, hwedges⟩
    refine embeds_iff.mpr ⟨w ∘ castEquiv, isEmbed_iff.mpr ⟨hwinj.comp castEquiv.injective,
      isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases mem_edges_loosePath_iff.mp he with ⟨j, rfl⟩
    rw [hedge_eq w j]
    exact hwedges j
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨f ∘ castEquiv.symm, hfinj.comp castEquiv.symm.injective, fun j ↦ ?_⟩
    have hcomp : (f ∘ castEquiv.symm) ∘ castEquiv = f := by ext x; simp
    have h := hfhom.image_mem (mem_edges_loosePath_iff.mpr ⟨j, rfl⟩)
    rwa [← hcomp, hedge_eq (f ∘ castEquiv.symm) j] at h

/-- A vertex `u₀ : V` is a **`k`-center** of `U` if no linear path in `U` starting at `u₀` has
length strictly greater than `k`. -/
def IsKCenter [DecidableEq V] (U : UniformHypergraph 3 V) (k : ℕ) (u₀ : V) : Prop :=
  ∀ ⦃m : ℕ⦄, k < m → ∀ w : Fin (2 * m + 1) → V, IsLinearPathSeq U m w → w ⟨0, by omega⟩ ≠ u₀

lemma isKCenter_def [DecidableEq V] (U : UniformHypergraph 3 V) (k : ℕ) (u₀ : V) :
    IsKCenter U k u₀ =
      (∀ ⦃m : ℕ⦄, k < m → ∀ w : Fin (2 * m + 1) → V, IsLinearPathSeq U m w →
        w ⟨0, by omega⟩ ≠ u₀) := by rfl

@[simp, grind =]
theorem isKCenter_iff_not_succ [DecidableEq V] {U : UniformHypergraph 3 V} {k : ℕ} {u₀ : V} :
    IsKCenter U k u₀ ↔
      ∀ w : Fin (2 * (k + 1) + 1) → V, IsLinearPathSeq U (k + 1) w → w ⟨0, by omega⟩ ≠ u₀ := by
  refine ⟨fun h w hw ↦ h (Nat.lt_succ_self k) w hw, fun h m hkm w hw h0 ↦ ?_⟩
  let w' : Fin (2 * (k + 1) + 1) → V := fun i ↦ w ⟨i.1, by omega⟩
  have hw' : IsLinearPathSeq U (k + 1) w' :=
    ⟨fun a b hab ↦ Fin.ext (Fin.mk.inj (hw.1 hab)),
      fun j ↦ hw.2 ⟨j.1, by omega⟩⟩
  exact h w' hw' h0

/-- A **`1`-center** (center) of `U`. -/
def IsCenter [DecidableEq V] (U : UniformHypergraph 3 V) (u₀ : V) : Prop :=
  IsKCenter U 1 u₀

lemma isCenter_def [DecidableEq V] (U : UniformHypergraph 3 V) (u₀ : V) :
    IsCenter U u₀ = IsKCenter U 1 u₀ := by rfl

/-- `U` is a **loose star** if it is isomorphic to `looseStarUniform 3 k` for some `k : ℕ`
(including `k = 0`, an isolated vertex, and `k = 1`, a single hyperedge). -/
def IsStarSubgraph (U : UniformHypergraph 3 V) : Prop :=
  ∃ k : ℕ, U.IsIso (looseStarUniform 3 k)

lemma isStarSubgraph_def (U : UniformHypergraph 3 V) :
    IsStarSubgraph U = ∃ k : ℕ, U.IsIso (looseStarUniform 3 k) := by rfl

/-- A `2`-element vertex subset `p : Finset V` is a **center pair** of `U` if its two vertices are
not adjacent in `U` and every hyperedge of `U` intersects `p`. -/
def IsCenterPair [DecidableEq V] (U : UniformHypergraph 3 V) (p : Finset V) : Prop :=
  #p = 2 ∧ (∀ x ∈ p, ∀ y ∈ p, x ≠ y → ¬ U.toHypergraph.Adj x y) ∧
    ∀ e ∈ U.edges, (e ∩ p).Nonempty

lemma isCenterPair_def [DecidableEq V] (U : UniformHypergraph 3 V) (p : Finset V) :
    IsCenterPair U p =
      (#p = 2 ∧ (∀ x ∈ p, ∀ y ∈ p, x ≠ y → ¬ U.toHypergraph.Adj x y) ∧
        ∀ e ∈ U.edges, (e ∩ p).Nonempty) := by rfl

@[simp, grind =]
theorem isCenterPair_pair_iff [DecidableEq V] {U : UniformHypergraph 3 V} {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) :
    IsCenterPair U {u₁, u₂} ↔
      ¬ U.toHypergraph.Adj u₁ u₂ ∧ ∀ e ∈ U.edges, u₁ ∈ e ∨ u₂ ∈ e := by
  rw [isCenterPair_def, card_pair hne]
  refine ⟨fun ⟨_, hadj, hcov⟩ ↦ ⟨hadj u₁ (by simp) u₂ (by simp) hne, fun e he ↦ ?_⟩,
    fun ⟨hadj, hcov⟩ ↦ ⟨rfl, fun x hx y hy hxy ↦ ?_, fun e he ↦ ?_⟩⟩
  · rcases hcov e he with ⟨z, hz⟩
    rcases mem_inter.mp hz with ⟨hze, hzp⟩
    rcases mem_insert.mp hzp with rfl | hzu₂
    · exact Or.inl hze
    · exact Or.inr (mem_singleton.mp hzu₂ ▸ hze)
  · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · rw [mem_singleton.mp hy']; exact hadj
    · rw [mem_singleton.mp hx']
      rcases mem_singleton.mp hx' with _; exact fun h ↦ hadj h.symm
    · rw [mem_singleton.mp hx', mem_singleton.mp hy'] at hxy; exact (hxy rfl).elim
  · rcases hcov e he with h1 | h2
    · exact ⟨u₁, mem_inter.mpr ⟨h1, by simp⟩⟩
    · exact ⟨u₂, mem_inter.mpr ⟨h2, by simp⟩⟩

/-- The finite set of all center pairs of `U` (`a(U) = #(centerPairs U)`). -/
noncomputable def centerPairs [Fintype V] [DecidableEq V] (U : UniformHypergraph 3 V) :
    Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard 2).filter (IsCenterPair U)

@[simp, grind =]
theorem mem_centerPairs_iff [Fintype V] [DecidableEq V] {U : UniformHypergraph 3 V}
    {p : Finset V} :
    p ∈ centerPairs U ↔ IsCenterPair U p := by
  classical
  simp only [centerPairs, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The finite set of all `2`-centers of `U` (`b(U) = #(twoCenters U)`). -/
noncomputable def twoCenters [Fintype V] [DecidableEq V] (U : UniformHypergraph 3 V) :
    Finset V := by
  classical
  exact univ.filter (IsKCenter U 2)

@[simp, grind =]
theorem mem_twoCenters_iff [Fintype V] [DecidableEq V] {U : UniformHypergraph 3 V} {v : V} :
    v ∈ twoCenters U ↔ IsKCenter U 2 v := by
  classical
  simp [twoCenters]

/-- The invariant `γ(U)`, defined as the maximum number of pairwise-disjoint center pairs in
`U`. -/
noncomputable def maxDisjointCenterPairs [Fintype V] [DecidableEq V]
    (U : UniformHypergraph 3 V) : ℕ := by
  classical
  exact ((centerPairs U).powerset.filter fun M : Finset (Finset V) ↦
    (↑M : Set (Finset V)).PairwiseDisjoint id).sup Finset.card

/-- Every pairwise-disjoint family of center pairs of `U` has cardinality at most
`maxDisjointCenterPairs U`. -/
theorem le_maxDisjointCenterPairs_of_pairwiseDisjoint [Fintype V] [DecidableEq V]
    {U : UniformHypergraph 3 V} {M : Finset (Finset V)}
    (hsub : ∀ p ∈ M, IsCenterPair U p) (hdisj : (↑M : Set (Finset V)).PairwiseDisjoint id) :
    #M ≤ maxDisjointCenterPairs U := by
  classical
  unfold maxDisjointCenterPairs
  refine le_sup (mem_filter.mpr ⟨mem_powerset.mpr fun p hp ↦
    mem_centerPairs_iff.mpr (hsub p hp), hdisj⟩)

/-- There exists a pairwise-disjoint family of center pairs of `U` attaining
`maxDisjointCenterPairs U`. -/
theorem exists_eq_maxDisjointCenterPairs [Fintype V] [DecidableEq V]
    (U : UniformHypergraph 3 V) :
    ∃ M : Finset (Finset V),
      (∀ p ∈ M, IsCenterPair U p) ∧ (↑M : Set (Finset V)).PairwiseDisjoint id ∧
      #M = maxDisjointCenterPairs U := by
  classical
  let fam := (centerPairs U).powerset.filter fun M : Finset (Finset V) ↦
    (↑M : Set (Finset V)).PairwiseDisjoint id
  have hne : fam.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hM, hsup⟩ := exists_mem_eq_sup fam hne Finset.card
  rcases mem_filter.mp hM with ⟨hpow, hdisj⟩
  exact ⟨M, fun p hp ↦ mem_centerPairs_iff.mp (mem_powerset.mp hpow hp), hdisj, hsup.symm⟩

/-- For three pairwise-disjoint vertex subsets `U_set, V_set, W_set : Finset V`, a linear path
`w : Fin (2 * k + 1) → V` of length `k ≥ 1` in `G` **connects `U_set` and `V_set` by `W_set`**
if a nonempty prefix of length `i ∈ {1, 2}` lies in `U_set`, a nonempty suffix from
`2 * k + 1 - s` (`s ∈ {1, 2}`) lies in `V_set`, and the remaining interior vertices form
`W_set`. -/
def ConnectsSubsets [DecidableEq V] (G : UniformHypergraph 3 V)
    (U_set V_set W_set : Finset V) (k : ℕ) (w : Fin (2 * k + 1) → V) : Prop :=
  1 ≤ k ∧ Disjoint U_set V_set ∧ Disjoint U_set W_set ∧ Disjoint V_set W_set ∧
    IsLinearPathSeq G k w ∧
    ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
      (∀ t : Fin (2 * k + 1), w t ∈ U_set ↔ t.1 < i) ∧
      (∀ t : Fin (2 * k + 1), w t ∈ V_set ↔ 2 * k + 1 - s ≤ t.1) ∧
      W_set = (univ.filter fun t : Fin (2 * k + 1) ↦ i ≤ t.1 ∧ t.1 < 2 * k + 1 - s).image w

lemma connectsSubsets_def [DecidableEq V] (G : UniformHypergraph 3 V)
    (U_set V_set W_set : Finset V) (k : ℕ) (w : Fin (2 * k + 1) → V) :
    ConnectsSubsets G U_set V_set W_set k w =
      (1 ≤ k ∧ Disjoint U_set V_set ∧ Disjoint U_set W_set ∧ Disjoint V_set W_set ∧
        IsLinearPathSeq G k w ∧
        ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
          (∀ t : Fin (2 * k + 1), w t ∈ U_set ↔ t.1 < i) ∧
          (∀ t : Fin (2 * k + 1), w t ∈ V_set ↔ 2 * k + 1 - s ≤ t.1) ∧
          W_set = (univ.filter fun t : Fin (2 * k + 1) ↦
            i ≤ t.1 ∧ t.1 < 2 * k + 1 - s).image w) := by rfl

/-- A hyperedge `e ∈ G.edges` **connects** disjoint vertex subsets `U_set` and `V_set` when both
`e ∩ U_set` and `e ∩ V_set` are nonempty. -/
def EdgeConnectsSubsets [DecidableEq V] (G : UniformHypergraph 3 V)
    (U_set V_set e : Finset V) : Prop :=
  Disjoint U_set V_set ∧ e ∈ G.edges ∧ (e ∩ U_set).Nonempty ∧ (e ∩ V_set).Nonempty

lemma edgeConnectsSubsets_def [DecidableEq V] (G : UniformHypergraph 3 V)
    (U_set V_set e : Finset V) :
    EdgeConnectsSubsets G U_set V_set e =
      (Disjoint U_set V_set ∧ e ∈ G.edges ∧ (e ∩ U_set).Nonempty ∧ (e ∩ V_set).Nonempty) := by rfl

end CentersAndPaths

/-! ### 5. Edge-Labeled Link Graph `(H, l) = L(G, S)` and Edge Degree Lists -/

section LinkGraph

variable {V : Type*} [DecidableEq V]

/-- The link simple graph `H` of `S : Finset V` in a `3`-uniform hypergraph `G`, carried on
`↥(Sᶜ : Finset V)`, where `x ≠ y` are adjacent iff `{x, y, z} ∈ G.edges` for some `z ∈ S`. -/
def linkGraph [Fintype V] (G : UniformHypergraph 3 V) (S : Finset V) :
    SimpleGraph ↥(Sᶜ : Finset V) where
  Adj x y := x ≠ y ∧ ∃ z ∈ S, ({x.1, y.1, z} : Finset V) ∈ G.edges
  symm := ⟨fun x y ⟨hne, z, hz, he⟩ ↦ ⟨hne.symm, z, hz, by
    have hset : ({y.1, x.1, z} : Finset V) = {x.1, y.1, z} := by ext w; simp [or_left_comm]
    rwa [hset]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem linkGraph_adj [Fintype V] {G : UniformHypergraph 3 V} {S : Finset V}
    {x y : ↥(Sᶜ : Finset V)} :
    (linkGraph G S).Adj x y ↔ x ≠ y ∧ ∃ z ∈ S, ({x.1, y.1, z} : Finset V) ∈ G.edges := by rfl

/-- By linearity of `G`, each edge `xy` of `linkGraph G S` has a unique label `z ∈ S` such that
`{x, y, z} ∈ G.edges`. -/
theorem existsUnique_linkLabel [Fintype V] {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {S : Finset V} {x y : ↥(Sᶜ : Finset V)} (hadj : (linkGraph G S).Adj x y) :
    ∃! z : V, z ∈ S ∧ ({x.1, y.1, z} : Finset V) ∈ G.edges := by
  rcases hadj with ⟨hne, z, hzS, hze⟩
  refine ⟨z, ⟨hzS, hze⟩, fun z' ⟨hz'S, hz'e⟩ ↦ ?_⟩
  have hxy : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
  have heq := hlin.eq_of_pair_subset hz'e hze hxy (by simp) (by simp) (by simp) (by simp)
  have hz'_mem : z' ∈ ({x.1, y.1, z} : Finset V) :=
    heq ▸ (by simp : z' ∈ ({x.1, y.1, z'} : Finset V))
  rcases mem_insert.mp hz'_mem with rfl | h1
  · exact absurd hz'S (mem_compl.mp x.2)
  · rcases mem_insert.mp h1 with rfl | h2
    · exact absurd hz'S (mem_compl.mp y.2)
    · exact mem_singleton.mp h2

/-- The unique edge label `l(xy) ∈ S` of an adjacent pair `x, y` in `linkGraph G S` when `G` is
linear. -/
noncomputable def linkLabel [Fintype V] {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {S : Finset V} {x y : ↥(Sᶜ : Finset V)} (hadj : (linkGraph G S).Adj x y) : V :=
  (existsUnique_linkLabel hlin hadj).choose

/-- Specification of `linkLabel`: the chosen label lies in `S` and forms a hyperedge of `G` with
`x` and `y`. -/
theorem linkLabel_spec [Fintype V] {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {S : Finset V} {x y : ↥(Sᶜ : Finset V)} (hadj : (linkGraph G S).Adj x y) :
    linkLabel hlin hadj ∈ S ∧ ({x.1, y.1, linkLabel hlin hadj} : Finset V) ∈ G.edges :=
  (existsUnique_linkLabel hlin hadj).choose_spec.1

/-- Any vertex `z ∈ S` forming a hyperedge of `G` with `x` and `y` equals `linkLabel`. -/
theorem linkLabel_eq_of_mem [Fintype V] {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {S : Finset V} {x y : ↥(Sᶜ : Finset V)} (hadj : (linkGraph G S).Adj x y)
    {z : V} (hzS : z ∈ S) (hze : ({x.1, y.1, z} : Finset V) ∈ G.edges) :
    linkLabel hlin hadj = z :=
  ((existsUnique_linkLabel hlin hadj).choose_spec.2 z ⟨hzS, hze⟩).symm

/-- Monochromatic subgraph of `linkGraph G S` consisting of `2`-edges labeled by `z : V`. -/
def linkColorGraph [Fintype V] (G : UniformHypergraph 3 V) (S : Finset V) (z : V) :
    SimpleGraph ↥(Sᶜ : Finset V) where
  Adj x y := x ≠ y ∧ z ∈ S ∧ ({x.1, y.1, z} : Finset V) ∈ G.edges
  symm := ⟨fun x y ⟨hne, hz, he⟩ ↦ ⟨hne.symm, hz, by
    have hset : ({y.1, x.1, z} : Finset V) = {x.1, y.1, z} := by ext w; simp [or_left_comm]
    rwa [hset]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem linkColorGraph_adj [Fintype V] {G : UniformHypergraph 3 V} {S : Finset V} {z : V}
    {x y : ↥(Sᶜ : Finset V)} :
    (linkColorGraph G S z).Adj x y ↔ x ≠ y ∧ z ∈ S ∧ ({x.1, y.1, z} : Finset V) ∈ G.edges := by rfl

/-- Every color class `linkColorGraph G S z` in a linear `3`-graph `G` is a matching: each vertex
has at most one neighbor of color `z`. -/
theorem linkColorGraph_subsingleton_neighbors [Fintype V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) (S : Finset V) (z : V) (x : ↥(Sᶜ : Finset V))
    {y₁ y₂ : ↥(Sᶜ : Finset V)} (h₁ : (linkColorGraph G S z).Adj x y₁)
    (h₂ : (linkColorGraph G S z).Adj x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨hne₁, hzS, he₁⟩
  rcases h₂ with ⟨_, _, he₂⟩
  have hxz : x.1 ≠ z := fun h ↦ mem_compl.mp x.2 (h ▸ hzS)
  have heq := hlin.eq_of_pair_subset he₁ he₂ hxz (by simp) (by simp) (by simp) (by simp)
  have hy₁_mem : y₁.1 ∈ ({x.1, y₂.1, z} : Finset V) :=
    heq ▸ (by simp : y₁.1 ∈ ({x.1, y₁.1, z} : Finset V))
  rcases mem_insert.mp hy₁_mem with hyx | hrest
  · exact absurd (Subtype.ext hyx.symm) hne₁
  · rcases mem_insert.mp hrest with hyy | hyz
    · exact Subtype.ext hyy
    · exact absurd (mem_singleton.mp hyz ▸ hzS) (mem_compl.mp y₁.2)

/-- Coordinatewise degree-list domination `d_G(e) ≥ (d₁, d₂, d₃)`: a hyperedge `e ∈ G.edges` can
be ordered as `e = {a, b, c}` with `d_G(a) ≥ d₁`, `d_G(b) ≥ d₂`, and `d_G(c) ≥ d₃`. -/
def HasEdgeDegreeGe (G : UniformHypergraph 3 V) (e : Finset V) (d₁ d₂ d₃ : ℕ) : Prop :=
  e ∈ G.edges ∧ ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e,
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d₁ ≤ G.degree a ∧ d₂ ≤ G.degree b ∧ d₃ ≤ G.degree c

lemma hasEdgeDegreeGe_def (G : UniformHypergraph 3 V) (e : Finset V) (d₁ d₂ d₃ : ℕ) :
    HasEdgeDegreeGe G e d₁ d₂ d₃ =
      (e ∈ G.edges ∧ ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ d₁ ≤ G.degree a ∧ d₂ ≤ G.degree b ∧ d₃ ≤ G.degree c) := by rfl

end LinkGraph

end Papers.arxiv_2601_19068
