module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Ge and Yamin Yu, "The bipartite analogue of a classical spanning tree enumeration formula,
Boolean functions, and their applications to counting odd spanning trees", arXiv:2602.13750v1,
https://arxiv.org/abs/2602.13750v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Spanning Tree Counts, Moon's Formula, and Bipartite Tree Degree Sums

This module formalizes the foundational spanning-tree counting API, Moon's degree-sequence
formula for complete graphs `K_n`, and bipartite tree degree-sum identities from Section 3 of Jun
Ge and Yamin Yu, *The bipartite analogue of a classical spanning tree enumeration formula, Boolean
functions, and their applications to counting odd spanning trees*
(`odd_spanning_tree.tex`, arXiv:2602.13750):

1. **Spanning tree count**: `Papers.«arxiv-2602.13750».spanningTreeCount G` counts labeled
   spanning trees `T ≤ G` via `Nat.card`, with `Set.ncard` conversion
   (`Papers.«arxiv-2602.13750».spanningTreeCount_eq_ncard`), isomorphism invariance
   (`Papers.«arxiv-2602.13750».Iso.spanningTreeCount_eq`), and Cayley's evaluation for
   `completeGraph V` (`Papers.«arxiv-2602.13750».spanningTreeCount_completeGraph`).
2. **Degree-prescribed spanning trees of `K_n`**: Moon's multinomial and factorial-division
   formulas for `completeGraph V`
   (`Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq`,
   `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq_div`, and `Fin n`
   specializations).
3. **Bipartite tree degree sums**: degree-sum identities on `completeBipartiteGraph A B`
   (`Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_left_eq`,
   `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_right_eq`,
   `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_left_sub_one`,
   `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_right_sub_one`).

All public degree statements use `(T.neighborSet v).ncard` so no decidability instances appear in
public signatures.

## Main declarations

- `Papers.«arxiv-2602.13750».spanningTreeCount`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_def`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_eq_ncard`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeGraph`,
  `Papers.«arxiv-2602.13750».Iso.spanningTreeCount_eq`
- `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq_div`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_fin_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_fin_degree_eq_div`
- `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_left_eq`,
  `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_right_eq`,
  `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_left_sub_one`,
  `Papers.«arxiv-2602.13750».IsTree.sum_ncard_neighborSet_right_sub_one`

## Source correspondence

Source file: `odd_spanning_tree.tex` (Section 3).

- `\label{Kn-degree}` (Berge–Lovász degree-sequence formula for $K_n$):
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_degree_eq_div`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_fin_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_fin_degree_eq_div`.
-/

public section

open SimpleGraph
open scoped Nat

namespace Papers.arxiv_2602_13750

/-! ### 1. Spanning Tree Count API -/

section SpanningTreeCount

/-- The number of labeled spanning trees of a simple graph `G`, i.e., `Nat.card` of the subtype
of trees `T ≤ G` on the vertex type of `G`. -/
@[expose] noncomputable def spanningTreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- Definitional unfolding of `Papers.«arxiv-2602.13750».spanningTreeCount`. -/
theorem spanningTreeCount_def {V : Type*} (G : SimpleGraph V) :
    spanningTreeCount G = Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
  rfl

/-- Characterization of `Papers.«arxiv-2602.13750».spanningTreeCount` via `Set.ncard`. -/
theorem spanningTreeCount_eq_ncard {V : Type*} (G : SimpleGraph V) :
    spanningTreeCount G = {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard := by
  rw [spanningTreeCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨T, h⟩ ↦ ⟨T, h⟩
      invFun := fun ⟨T, h⟩ ↦ ⟨T, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cayley's formula in spanning-tree form: for a finite nonempty vertex type `V`, the complete
graph `completeGraph V` has `(Fintype.card V) ^ (Fintype.card V - 2)` spanning trees. -/
theorem spanningTreeCount_completeGraph (V : Type*) [Fintype V] [Nonempty V] :
    spanningTreeCount (completeGraph V) = (Fintype.card V) ^ (Fintype.card V - 2) := by
  have heq : {T : SimpleGraph V // T ≤ completeGraph V ∧ T.IsTree} ≃
      {T : SimpleGraph V // T.IsTree} :=
    Equiv.subtypeEquivRight fun _ ↦ and_iff_right le_top
  rw [spanningTreeCount_def, Nat.card_congr heq, natCard_isTree V, Nat.card_eq_fintype_card]

private lemma isTree_map_equiv {V W : Type*} (e : V ≃ W) {T : SimpleGraph V} (hT : T.IsTree) :
    (T.map e.toEmbedding).IsTree :=
  (Iso.map e T).isTree_iff.mp hT

private lemma map_equiv_le_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (T : SimpleGraph V) :
    T.map e.toEquiv.toEmbedding ≤ G' ↔ T ≤ G := by
  rw [map_le_iff_le_comap]
  refine ⟨fun h u v huv ↦ e.map_adj_iff.mp (h huv),
    fun h u v huv ↦ e.map_adj_iff.mpr (h huv)⟩

private lemma map_toEmbedding_symm_map {V W : Type*} (e : V ≃ W) (T : SimpleGraph V) :
    (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
  rw [map_map, show (⇑e.symm.toEmbedding ∘ ⇑e.toEmbedding) = id from funext e.symm_apply_apply,
    map_id]

private lemma ncard_neighborSet_map_equiv {V W : Type*} (e : V ≃ W) (T : SimpleGraph V) (v : V) :
    ((T.map e.toEmbedding).neighborSet (e v)).ncard = (T.neighborSet v).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr ((Iso.map e T).mapNeighborSet v)).symm

/-- Graph isomorphisms preserve `Papers.«arxiv-2602.13750».spanningTreeCount`. -/
theorem Iso.spanningTreeCount_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : spanningTreeCount G = spanningTreeCount G' := by
  let fwd : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} →
      {T' : SimpleGraph W // T' ≤ G' ∧ T'.IsTree} :=
    fun ⟨T, hle, hT⟩ ↦
      ⟨T.map e.toEquiv.toEmbedding, (map_equiv_le_iff e T).mpr hle,
        isTree_map_equiv e.toEquiv hT⟩
  let bwd : {T' : SimpleGraph W // T' ≤ G' ∧ T'.IsTree} →
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    fun ⟨T', hle', hT'⟩ ↦
      ⟨T'.map e.symm.toEquiv.toEmbedding, (map_equiv_le_iff e.symm T').mpr hle',
        isTree_map_equiv e.symm.toEquiv hT'⟩
  have heq : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} ≃
      {T' : SimpleGraph W // T' ≤ G' ∧ T'.IsTree} :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨T, _, _⟩ ↦ Subtype.ext (map_toEmbedding_symm_map e.toEquiv T)
      right_inv := fun ⟨T', _, _⟩ ↦ Subtype.ext (map_toEmbedding_symm_map e.symm.toEquiv T') }
  rw [spanningTreeCount_def, spanningTreeCount_def, Nat.card_congr heq]

end SpanningTreeCount

/-! ### 2. Degree-Prescribed Spanning Trees of `K_n` -/

section CompleteGraphDegree

private lemma two_le_card_of_forall_one_le_sum_eq {V : Type*} [Fintype V] [Nonempty V]
    (d : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    2 ≤ Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  by_contra! hlt
  have h1 : Fintype.card V = 1 := by omega
  have hle : ∑ _v : V, 1 ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ ↦ hd v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum, h1] at hle
  omega

private lemma sum_sub_one_eq_card_sub_two {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (d : V → ℕ) (hd : ∀ v, 1 ≤ d v)
    (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    ∑ v : V, (d v - 1) = Fintype.card V - 2 := by
  rw [Finset.sum_tsub_distrib Finset.univ (fun v _ ↦ hd v),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum]
  omega

/-- On a finite nonempty vertex type `V`, the number of spanning trees of `completeGraph V` with
vertex degrees `d v` (where `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * Fintype.card V - 2`) equals
`Nat.multinomial Finset.univ (fun v ↦ d v - 1)`. -/
theorem natCard_spanningTree_completeGraph_degree_eq {V : Type*} [Fintype V] [Nonempty V]
    (d : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    Nat.card {T : SimpleGraph V // T ≤ completeGraph V ∧ T.IsTree ∧
        ∀ v, (T.neighborSet v).ncard = d v} =
      Nat.multinomial Finset.univ (fun v ↦ d v - 1) := by
  have hV2 : 2 ≤ Fintype.card V := two_le_card_of_forall_one_le_sum_eq d hd hsum
  have hsub : ∑ v : V, (d v - 1) = Fintype.card V - 2 :=
    sum_sub_one_eq_card_sub_two hV2 d hd hsum
  have heq : {T : SimpleGraph V // T ≤ completeGraph V ∧ T.IsTree ∧
        ∀ v, (T.neighborSet v).ncard = d v} ≃
      {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = d v} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨le_top, h⟩⟩
  rw [Nat.card_congr heq, natCard_isTree_ncard_neighborSet_eq hV2 d,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hsub⟩ h]

/-- Factorial-division form for the number of spanning trees of `completeGraph V` with prescribed
vertex degrees `d`. -/
theorem natCard_spanningTree_completeGraph_degree_eq_div {V : Type*} [Fintype V] [Nonempty V]
    (d : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    Nat.card {T : SimpleGraph V // T ≤ completeGraph V ∧ T.IsTree ∧
        ∀ v, (T.neighborSet v).ncard = d v} =
      (Fintype.card V - 2)! / ∏ v : V, (d v - 1)! := by
  have hV2 : 2 ≤ Fintype.card V := two_le_card_of_forall_one_le_sum_eq d hd hsum
  have hsub : ∑ v : V, (d v - 1) = Fintype.card V - 2 :=
    sum_sub_one_eq_card_sub_two hV2 d hd hsum
  have hspec := Nat.multinomial_spec Finset.univ (fun v : V ↦ d v - 1)
  have hpos : 0 < ∏ v : V, (d v - 1)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  rw [natCard_spanningTree_completeGraph_degree_eq d hd hsum,
    ← Nat.mul_div_cancel_left (Nat.multinomial Finset.univ (fun v : V ↦ d v - 1)) hpos,
    hspec, hsub]

/-- Specialization to `Fin n` of the multinomial degree-sequence formula for spanning trees of
`completeGraph (Fin n)`. -/
theorem natCard_spanningTree_completeGraph_fin_degree_eq {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (hsum : ∑ i, d i = 2 * n - 2) :
    Nat.card {T : SimpleGraph (Fin n) // T ≤ completeGraph (Fin n) ∧ T.IsTree ∧
        ∀ i, (T.neighborSet i).ncard = d i} =
      Nat.multinomial Finset.univ (fun i ↦ d i - 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact natCard_spanningTree_completeGraph_degree_eq d hd
    (by simpa [Fintype.card_fin] using hsum)

/-- Specialization to `Fin n` of the factorial-division degree-sequence formula for spanning trees
of `completeGraph (Fin n)`. -/
theorem natCard_spanningTree_completeGraph_fin_degree_eq_div {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (hsum : ∑ i, d i = 2 * n - 2) :
    Nat.card {T : SimpleGraph (Fin n) // T ≤ completeGraph (Fin n) ∧ T.IsTree ∧
        ∀ i, (T.neighborSet i).ncard = d i} =
      (n - 2)! / ∏ i : Fin n, (d i - 1)! := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using
    natCard_spanningTree_completeGraph_degree_eq_div d hd
      (by simpa [Fintype.card_fin] using hsum)

end CompleteGraphDegree

/-! ### 3. Bipartite Tree Degree Sums -/

section BipartiteDegreeSum

private lemma isBipartiteWith_of_le_completeBipartiteGraph {A B : Type*}
    {T : SimpleGraph (A ⊕ B)} (hle : T ≤ completeBipartiteGraph A B) :
    T.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  have hb := IsBipartiteWith.completeBipartiteGraph A B
  exact ⟨hb.disjoint, fun _ _ hadj ↦ hb.mem_of_adj (hle hadj)⟩

/-- In any spanning tree `T ≤ completeBipartiteGraph A B`, the sum of degrees over the left part
`A` equals `Fintype.card A + Fintype.card B - 1`. -/
theorem IsTree.sum_ncard_neighborSet_left_eq {A B : Type*} [Fintype A] [Fintype B]
    {T : SimpleGraph (A ⊕ B)} (hT : T.IsTree) (hle : T ≤ completeBipartiteGraph A B) :
    ∑ u : A, (T.neighborSet (Sum.inl u)).ncard = Fintype.card A + Fintype.card B - 1 := by
  classical
  let sA : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let sB : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : T.IsBipartiteWith (sA : Set (A ⊕ B)) (sB : Set (A ⊕ B)) := by
    have hsA : (sA : Set (A ⊕ B)) = Set.range Sum.inl := by simp [sA]
    have hsB : (sB : Set (A ⊕ B)) = Set.range Sum.inr := by simp [sB]
    rw [hsA, hsB]
    exact isBipartiteWith_of_le_completeBipartiteGraph hle
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges hb
  have hedge := hT.card_edgeFinset
  rw [Fintype.card_sum] at hedge
  rw [Finset.sum_map] at hsum
  simp_rw [Function.Embedding.coeFn_mk, ← T.ncard_neighborSet] at hsum
  omega

/-- In any spanning tree `T ≤ completeBipartiteGraph A B`, the sum of degrees over the right part
`B` equals `Fintype.card A + Fintype.card B - 1`. -/
theorem IsTree.sum_ncard_neighborSet_right_eq {A B : Type*} [Fintype A] [Fintype B]
    {T : SimpleGraph (A ⊕ B)} (hT : T.IsTree) (hle : T ≤ completeBipartiteGraph A B) :
    ∑ v : B, (T.neighborSet (Sum.inr v)).ncard = Fintype.card A + Fintype.card B - 1 := by
  classical
  let sA : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let sB : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : T.IsBipartiteWith (sA : Set (A ⊕ B)) (sB : Set (A ⊕ B)) := by
    have hsA : (sA : Set (A ⊕ B)) = Set.range Sum.inl := by simp [sA]
    have hsB : (sB : Set (A ⊕ B)) = Set.range Sum.inr := by simp [sB]
    rw [hsA, hsB]
    exact isBipartiteWith_of_le_completeBipartiteGraph hle
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges' hb
  have hedge := hT.card_edgeFinset
  rw [Fintype.card_sum] at hedge
  rw [Finset.sum_map] at hsum
  simp_rw [Function.Embedding.coeFn_mk, ← T.ncard_neighborSet] at hsum
  omega

/-- In any spanning tree `T ≤ completeBipartiteGraph A B` with nonempty parts `A` and `B`,
summing `(T.neighborSet (Sum.inl u)).ncard - 1` over `u : A` equals `Fintype.card B - 1`. -/
theorem IsTree.sum_ncard_neighborSet_left_sub_one {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {T : SimpleGraph (A ⊕ B)} (hT : T.IsTree)
    (hle : T ≤ completeBipartiteGraph A B) :
    ∑ u : A, ((T.neighborSet (Sum.inl u)).ncard - 1) = Fintype.card B - 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have _ : Nontrivial (A ⊕ B) := ⟨⟨Sum.inl a₀, Sum.inr b₀, Sum.inl_ne_inr⟩⟩
  have hpos : ∀ u ∈ (Finset.univ : Finset A), 1 ≤ (T.neighborSet (Sum.inl u)).ncard :=
    fun u _ ↦ hT.pos_ncard_neighborSet (Sum.inl u)
  rw [Finset.sum_tsub_distrib Finset.univ hpos, IsTree.sum_ncard_neighborSet_left_eq hT hle,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos
  omega

/-- In any spanning tree `T ≤ completeBipartiteGraph A B` with nonempty parts `A` and `B`,
summing `(T.neighborSet (Sum.inr v)).ncard - 1` over `v : B` equals `Fintype.card A - 1`. -/
theorem IsTree.sum_ncard_neighborSet_right_sub_one {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {T : SimpleGraph (A ⊕ B)} (hT : T.IsTree)
    (hle : T ≤ completeBipartiteGraph A B) :
    ∑ v : B, ((T.neighborSet (Sum.inr v)).ncard - 1) = Fintype.card A - 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have _ : Nontrivial (A ⊕ B) := ⟨⟨Sum.inl a₀, Sum.inr b₀, Sum.inl_ne_inr⟩⟩
  have hpos : ∀ v ∈ (Finset.univ : Finset B), 1 ≤ (T.neighborSet (Sum.inr v)).ncard :=
    fun v _ ↦ hT.pos_ncard_neighborSet (Sum.inr v)
  rw [Finset.sum_tsub_distrib Finset.univ hpos, IsTree.sum_ncard_neighborSet_right_eq hT hle,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos
  omega

end BipartiteDegreeSum

end Papers.arxiv_2602_13750
