module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.Construction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Vertex/Edge Cardinality Counts and Cross-Layer Connected Components of `P_n`

This module formalizes the Summary of Construction and  (lines 612–662)
of Section 3 of Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion*
(`arXiv:2608.01870`), under standard Lean axioms:

1. **Vertex and edge counts**: finite vertex enumerations `finsetLowerPointsX n`,
   `finsetUpperPointsY n`, and `finsetGeneratorSetV n` of cardinalities `12^n`, `12^n`, and
   `2 * 12^n`; decomposition of `polytopeGraph (polytopeP n)` into `sameLayerGraph n` and
   `crossLayerGraph n`; uniform same-layer degree `4 * n` (`degree_sameLayerGraph`); and exact
   edge counts `|E_same| = 4 * n * 12^n`, `|E_cross| = 25^n`, and `|E_n| = 25^n + 4 * n * 12^n`.
2. **Active-block sets and cross-layer components**: active-block sets
   `activeFirstGroup n u` (`I(u)`) and `activeSecondGroup n u` (`J(u)`), invariance along
   cross-layer edges (`lemma_components_invariant`), connectedness of each fiber `componentV n K L`
   (`V_{K,L}`) in `crossLayerGraph n` (`connected_induce_componentV`,
   `exists_connectedComponent_supp_eq_componentV`), and lower/upper layer cardinalities
   `3^|K| * 2^|L|` and `2^|K| * 3^|L|` (`card_componentLowerFinset`, `card_componentUpperFinset`).

## Main declarations

- `Papers.arxiv_2608_01870.finsetLowerPointsX`, `Papers.arxiv_2608_01870.finsetUpperPointsY`,
  `Papers.arxiv_2608_01870.finsetGeneratorSetV`, `Papers.arxiv_2608_01870.sameLayerGraph`,
  `Papers.arxiv_2608_01870.crossLayerGraph`, `Papers.arxiv_2608_01870.degree_sameLayerGraph`,
  `Papers.arxiv_2608_01870.card_edgeFinset_sameLayerGraph`,
  `Papers.arxiv_2608_01870.card_edgeFinset_crossLayerGraph`,
  `Papers.arxiv_2608_01870.card_edgeFinset_polytopeGraph`.
- `Papers.arxiv_2608_01870.activeFirstGroup`, `Papers.arxiv_2608_01870.activeSecondGroup`,
  `Papers.arxiv_2608_01870.lemma_components_invariant`, `Papers.arxiv_2608_01870.componentV`,
  `Papers.arxiv_2608_01870.connected_induce_componentV`,
  `Papers.arxiv_2608_01870.exists_connectedComponent_supp_eq_componentV`,
  `Papers.arxiv_2608_01870.componentLowerFinset`,
  `Papers.arxiv_2608_01870.componentUpperFinset`,
  `Papers.arxiv_2608_01870.card_componentLowerFinset`,
  `Papers.arxiv_2608_01870.card_componentUpperFinset`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 3, Summary of construction (lines 612–622): `finsetLowerPointsX`, `finsetUpperPointsY`,
  `finsetGeneratorSetV`, `card_vertexSet_polytopeP`, `sameLayerGraph`, `crossLayerGraph`,
  `degree_sameLayerGraph`, `card_edgeFinset_sameLayerGraph`, `card_edgeFinset_crossLayerGraph`,
  `card_edgeFinset_polytopeGraph`.
- Section 3,  (lines 626–658): `activeFirstGroup`, `activeSecondGroup`,
  `lemma_components_invariant`, `componentV`, `connected_induce_componentV`,
  `reachable_crossLayerGraph_of_mem_componentV`, `exists_connectedComponent_supp_eq_componentV`,
  `componentLowerFinset`, `componentUpperFinset`, `card_componentLowerFinset`,
  `card_componentUpperFinset`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

/-! ### 1. Vertex and Edge Cardinality Counts (Summary of Construction) -/

section VertexAndEdgeCounts

/-- Finite enumeration of the lower-layer point set `X_n = C^n × D^n`. -/
noncomputable def finsetLowerPointsX (n : ℕ) : Finset (Fin (4 * n) → ℝ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin n ↦ finsetC) ×ˢ
    (Fintype.piFinset fun _ : Fin n ↦ finsetD)).map (blocksEquiv n).symm.toEmbedding

/-- Finite enumeration of the upper-layer point set `Y_n = D^n × C^n`. -/
noncomputable def finsetUpperPointsY (n : ℕ) : Finset (Fin (4 * n) → ℝ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin n ↦ finsetD) ×ˢ
    (Fintype.piFinset fun _ : Fin n ↦ finsetC)).map (blocksEquiv n).symm.toEmbedding

@[simp]
theorem coe_finsetLowerPointsX (n : ℕ) :
    (finsetLowerPointsX n : Set (Fin (4 * n) → ℝ)) = lowerPointsX n := by
  classical
  ext x
  simp only [Finset.mem_coe, finsetLowerPointsX, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_product, Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩
    rw [lowerPointsX_def]
    simp only [blocksEquiv_symm_apply, Set.mem_ofPred_eq, block1_mkBlocks, block2_mkBlocks]
    exact ⟨fun i ↦ coe_finsetC ▸ Finset.mem_coe.mpr (hf i),
      fun j ↦ coe_finsetD ▸ Finset.mem_coe.mpr (hg j)⟩
  · intro hx
    refine ⟨block1 n x, block2 n x, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, mkBlocks_block1_block2 n x⟩
    · exact Finset.mem_coe.mp (coe_finsetC.symm ▸ hx.1 i)
    · exact Finset.mem_coe.mp (coe_finsetD.symm ▸ hx.2 j)

@[simp]
theorem coe_finsetUpperPointsY (n : ℕ) :
    (finsetUpperPointsY n : Set (Fin (4 * n) → ℝ)) = upperPointsY n := by
  classical
  ext x
  simp only [Finset.mem_coe, finsetUpperPointsY, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_product, Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩
    rw [upperPointsY_def]
    simp only [blocksEquiv_symm_apply, Set.mem_ofPred_eq, block1_mkBlocks, block2_mkBlocks]
    exact ⟨fun i ↦ coe_finsetD ▸ Finset.mem_coe.mpr (hf i),
      fun j ↦ coe_finsetC ▸ Finset.mem_coe.mpr (hg j)⟩
  · intro hx
    refine ⟨block1 n x, block2 n x, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, mkBlocks_block1_block2 n x⟩
    · exact Finset.mem_coe.mp (coe_finsetD.symm ▸ hx.1 i)
    · exact Finset.mem_coe.mp (coe_finsetC.symm ▸ hx.2 j)

@[simp]
theorem card_finsetLowerPointsX (n : ℕ) : (finsetLowerPointsX n).card = 12 ^ n := by
  classical
  simp [finsetLowerPointsX, Finset.card_map, Finset.card_product, Fintype.card_piFinset,
    card_finsetC, card_finsetD, ← Nat.mul_pow]

@[simp]
theorem card_finsetUpperPointsY (n : ℕ) : (finsetUpperPointsY n).card = 12 ^ n := by
  classical
  simp [finsetUpperPointsY, Finset.card_map, Finset.card_product, Fintype.card_piFinset,
    card_finsetC, card_finsetD, ← Nat.mul_pow]

/-- Finite enumeration of the vertex set `V_n = (X_n × {0}) ∪ (Y_n × {1})` of `P_n`. -/
noncomputable def finsetGeneratorSetV (n : ℕ) : Finset (Fin (4 * n + 1) → ℝ) :=
  ((finsetLowerPointsX n).map ⟨fun x ↦ Fin.snoc x 0, fun _ _ h ↦ snoc_zero_inj h⟩).disjUnion
    ((finsetUpperPointsY n).map ⟨fun y ↦ Fin.snoc y 1, fun _ _ h ↦ snoc_one_inj h⟩)
    (Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      rcases Finset.mem_map.mp h0 with ⟨x, -, rfl⟩
      rcases Finset.mem_map.mp h1 with ⟨y, -, h⟩
      exact snoc_zero_ne_snoc_one x y h.symm)

@[simp]
theorem coe_finsetGeneratorSetV (n : ℕ) :
    (finsetGeneratorSetV n : Set (Fin (4 * n + 1) → ℝ)) = generatorSetV n := by
  ext u
  rw [generatorSetV_def]
  simp only [Finset.mem_coe, finsetGeneratorSetV, Finset.mem_disjUnion, Finset.mem_map,
    Set.mem_union, Set.mem_image, ← coe_finsetLowerPointsX, ← coe_finsetUpperPointsY]
  rfl

@[simp]
theorem card_finsetGeneratorSetV (n : ℕ) : (finsetGeneratorSetV n).card = 2 * 12 ^ n := by
  rw [finsetGeneratorSetV, Finset.card_disjUnion]
  simp [two_mul]

/-- The vertex set `vertexSet (polytopeP n)` has cardinality `2 * 12 ^ n`. -/
theorem card_vertexSet_polytopeP (n : ℕ) [Fintype (vertexSet (polytopeP n))] :
    Fintype.card (vertexSet (polytopeP n)) = 2 * 12 ^ n := by
  have heq : (finsetGeneratorSetV n : Set (Fin (4 * n + 1) → ℝ)) = vertexSet (polytopeP n) := by
    rw [coe_finsetGeneratorSetV, vertexSet_polytopeP]
  let e : finsetGeneratorSetV n ≃ vertexSet (polytopeP n) :=
    { toFun := fun u ↦ ⟨u.1, (Set.ext_iff.mp heq u.1).mp u.2⟩
      invFun := fun u ↦ ⟨u.1, (Set.ext_iff.mp heq u.1).mpr u.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_congr e, Fintype.card_coe, card_finsetGeneratorSetV]

/-- Same-layer subgraph `(V_n, E_same)` of `polytopeGraph (polytopeP n)`, consisting of edges
whose endpoints lie in the same layer (`t = 0` or `t = 1`). -/
def sameLayerGraph (n : ℕ) : SimpleGraph (vertexSet (polytopeP n)) where
  Adj u v := (polytopeGraph (polytopeP n)).Adj u v ∧
    u.1 (Fin.last (4 * n)) = v.1 (Fin.last (4 * n))
  symm := ⟨fun _ _ h ↦ ⟨(polytopeGraph (polytopeP n)).symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (polytopeGraph (polytopeP n)).loopless.irrefl _ h.1⟩

/-- Cross-layer subgraph `(V_n, E_cross)` of `polytopeGraph (polytopeP n)`, consisting of edges
joining a lower-layer vertex (`t = 0`) and an upper-layer vertex (`t = 1`). -/
def crossLayerGraph (n : ℕ) : SimpleGraph (vertexSet (polytopeP n)) where
  Adj u v := (polytopeGraph (polytopeP n)).Adj u v ∧
    u.1 (Fin.last (4 * n)) ≠ v.1 (Fin.last (4 * n))
  symm := ⟨fun _ _ h ↦ ⟨(polytopeGraph (polytopeP n)).symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (polytopeGraph (polytopeP n)).loopless.irrefl _ h.1⟩

theorem sameLayerGraph_adj_snoc_zero_iff {n : ℕ} {x y : Fin (4 * n) → ℝ}
    (hx : x ∈ lowerPointsX n) (hy : y ∈ lowerPointsX n) :
    (sameLayerGraph n).Adj
      ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩
      ⟨Fin.snoc y 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hy⟩ ↔
    ∃ k : Fin n ⊕ Fin n,
      (∀ k', k' ≠ k → block n x k' = block n y k') ∧
      match k with
      | Sum.inl i => squareAdj (block1 n x i) (block1 n y i)
      | Sum.inr j => simplexAdj (block2 n x j) (block2 n y j) := by
  simp only [sameLayerGraph, polytopeGraph_adj_iff, Fin.snoc_last, and_true]
  refine ⟨fun h ↦ (lemma_same_layer_lower hx hy).mp h.2, fun h ↦ ?_⟩
  have hedge := (lemma_same_layer_lower hx hy).mpr h
  refine ⟨fun heq ↦ ?_, hedge⟩
  rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same, Convex.affineDim_singleton] at hedge
  omega

theorem sameLayerGraph_adj_snoc_one_iff {n : ℕ} {x y : Fin (4 * n) → ℝ}
    (hx : x ∈ upperPointsY n) (hy : y ∈ upperPointsY n) :
    (sameLayerGraph n).Adj
      ⟨Fin.snoc x 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hx⟩
      ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ ↔
    ∃ k : Fin n ⊕ Fin n,
      (∀ k', k' ≠ k → block n x k' = block n y k') ∧
      match k with
      | Sum.inl i => simplexAdj (block1 n x i) (block1 n y i)
      | Sum.inr j => squareAdj (block2 n x j) (block2 n y j) := by
  simp only [sameLayerGraph, polytopeGraph_adj_iff, Fin.snoc_last, and_true]
  refine ⟨fun h ↦ (lemma_same_layer_upper hx hy).mp h.2, fun h ↦ ?_⟩
  have hedge := (lemma_same_layer_upper hx hy).mpr h
  refine ⟨fun heq ↦ ?_, hedge⟩
  rw [heq, Convex.isEdge_iff, Convex.isKFace_iff, segment_same, Convex.affineDim_singleton] at hedge
  omega

theorem crossLayerGraph_adj_snoc_zero_snoc_one_iff {n : ℕ} {x y : Fin (4 * n) → ℝ}
    (hx : x ∈ lowerPointsX n) (hy : y ∈ upperPointsY n) :
    (crossLayerGraph n).Adj
      ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩
      ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ ↔
    (∀ i : Fin n, compatRelR (block1 n x i) (block1 n y i)) ∧
      (∀ j : Fin n, compatRelR (block2 n y j) (block2 n x j)) := by
  rw [← corollary_cross_rule hx hy]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨snoc_zero_ne_snoc_one x y, h⟩, by simp⟩⟩

theorem polytopeGraph_eq_sup_sameLayer_crossLayer (n : ℕ) :
    polytopeGraph (polytopeP n) = sameLayerGraph n ⊔ crossLayerGraph n := by
  ext u v
  simp only [SimpleGraph.sup_adj, sameLayerGraph, crossLayerGraph]
  tauto

theorem disjoint_sameLayerGraph_crossLayerGraph (n : ℕ) :
    Disjoint (sameLayerGraph n) (crossLayerGraph n) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, sameLayerGraph, crossLayerGraph, SimpleGraph.bot_adj]
  tauto

private def updateBlock (n : ℕ) (x : Fin (4 * n) → ℝ) (k : Fin n ⊕ Fin n) (w : Fin 2 → ℝ) :
    Fin (4 * n) → ℝ :=
  match k with
  | Sum.inl i => mkBlocks n (Function.update (block1 n x) i w) (block2 n x)
  | Sum.inr j => mkBlocks n (block1 n x) (Function.update (block2 n x) j w)

private lemma block_updateBlock_self (n : ℕ) (x : Fin (4 * n) → ℝ) (k : Fin n ⊕ Fin n)
    (w : Fin 2 → ℝ) :
    block n (updateBlock n x k w) k = w := by
  rcases k with i | j <;> simp [updateBlock]

private lemma block_updateBlock_of_ne (n : ℕ) (x : Fin (4 * n) → ℝ) {k k' : Fin n ⊕ Fin n}
    (hne : k' ≠ k) (w : Fin 2 → ℝ) :
    block n (updateBlock n x k w) k' = block n x k' := by
  rcases k with i | j <;> rcases k' with i' | j'
  · have hi : i' ≠ i := fun h ↦ hne (congrArg Sum.inl h)
    simp [updateBlock, Function.update_of_ne hi]
  · simp [updateBlock]
  · simp [updateBlock]
  · have hj : j' ≠ j := fun h ↦ hne (congrArg Sum.inr h)
    simp [updateBlock, Function.update_of_ne hj]

private lemma updateBlock_mem_lowerPointsX {n : ℕ} {x : Fin (4 * n) → ℝ} (hx : x ∈ lowerPointsX n)
    (k : Fin n ⊕ Fin n) (w : Fin 2 → ℝ)
    (hw : match k with | Sum.inl _ => w ∈ squareVertsC | Sum.inr _ => w ∈ simplexVertsD) :
    updateBlock n x k w ∈ lowerPointsX n := by
  rcases k with i | j
  · refine ⟨fun i' ↦ ?_, fun j' ↦ by simpa [updateBlock] using hx.2 j'⟩
    by_cases hi : i' = i
    · subst hi; simpa [updateBlock] using hw
    · simpa [updateBlock, Function.update_of_ne hi] using hx.1 i'
  · refine ⟨fun i' ↦ by simpa [updateBlock] using hx.1 i', fun j' ↦ ?_⟩
    by_cases hj : j' = j
    · subst hj; simpa [updateBlock] using hw
    · simpa [updateBlock, Function.update_of_ne hj] using hx.2 j'

private lemma updateBlock_mem_upperPointsY {n : ℕ} {x : Fin (4 * n) → ℝ} (hx : x ∈ upperPointsY n)
    (k : Fin n ⊕ Fin n) (w : Fin 2 → ℝ)
    (hw : match k with | Sum.inl _ => w ∈ simplexVertsD | Sum.inr _ => w ∈ squareVertsC) :
    updateBlock n x k w ∈ upperPointsY n := by
  rcases k with i | j
  · refine ⟨fun i' ↦ ?_, fun j' ↦ by simpa [updateBlock] using hx.2 j'⟩
    by_cases hi : i' = i
    · subst hi; simpa [updateBlock] using hw
    · simpa [updateBlock, Function.update_of_ne hi] using hx.1 i'
  · refine ⟨fun i' ↦ by simpa [updateBlock] using hx.1 i', fun j' ↦ ?_⟩
    by_cases hj : j' = j
    · subst hj; simpa [updateBlock] using hw
    · simpa [updateBlock, Function.update_of_ne hj] using hx.2 j'

private lemma eq_updateBlock_of_agree_except {n : ℕ} {x y : Fin (4 * n) → ℝ} {k : Fin n ⊕ Fin n}
    (hagree : ∀ k', k' ≠ k → block n x k' = block n y k') :
    y = updateBlock n x k (block n y k) := by
  refine ext_block (fun i ↦ ?_) (fun j ↦ ?_)
  · by_cases hi : (Sum.inl i : Fin n ⊕ Fin n) = k
    · subst hi; exact (block_updateBlock_self n x (Sum.inl i) _).symm
    · conv_rhs => rw [← block_inl, block_updateBlock_of_ne n x hi, block_inl]
      exact (hagree (Sum.inl i) hi).symm
  · by_cases hj : (Sum.inr j : Fin n ⊕ Fin n) = k
    · subst hj; exact (block_updateBlock_self n x (Sum.inr j) _).symm
    · conv_rhs => rw [← block_inr, block_updateBlock_of_ne n x hj, block_inr]
      exact (hagree (Sum.inr j) hj).symm

/-- Every vertex of `P_n` has degree `4 * n` in the same-layer subgraph `(V_n, E_same)`. -/
theorem degree_sameLayerGraph (n : ℕ) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (sameLayerGraph n).Adj] (u : vertexSet (polytopeP n)) :
    (sameLayerGraph n).degree u = 4 * n := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x, hx, hu_eq⟩ | ⟨y, hy, hu_eq⟩
  · have hu : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
      Subtype.ext hu_eq
    subst hu
    let adjF : (k : Fin n ⊕ Fin n) → Finset (Fin 2 → ℝ)
      | Sum.inl i => finsetC.filter (squareAdj (block1 n x i))
      | Sum.inr j => finsetD.filter (simplexAdj (block2 n x j))
    have hcard_f : ∀ k : Fin n ⊕ Fin n, (adjF k).card = 2 := by
      rintro (i | j)
      · exact card_squareAdj_neighbors (hx.1 i)
      · exact card_simplexAdj_neighbors (hx.2 j)
    let dom : Finset ((k : Fin n ⊕ Fin n) × (Fin 2 → ℝ)) := Finset.univ.sigma adjF
    have hdom_card : dom.card = 4 * n := by
      rw [Finset.card_sigma]
      simp [hcard_f, Fintype.card_sum]
      omega
    conv_rhs => rw [← hdom_card]
    symm
    refine Finset.card_bij
      (s := dom) (t := (sameLayerGraph n).neighborFinset
        ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩)
      (fun p hp ↦
        have hw : match p.1 with
            | Sum.inl _ => p.2 ∈ squareVertsC
            | Sum.inr _ => p.2 ∈ simplexVertsD := by
          revert hp
          rcases p with ⟨i | j, w⟩ <;> intro hp <;>
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
              Finset.mem_filter] at hp
          · exact coe_finsetC ▸ Finset.mem_coe.mpr hp.1
          · exact coe_finsetD ▸ Finset.mem_coe.mpr hp.1
        ⟨Fin.snoc (updateBlock n x p.1 p.2) 0,
          snoc_zero_mem_vertexSet_polytopeP_iff.mpr (updateBlock_mem_lowerPointsX hx p.1 p.2 hw)⟩)
      ?_ ?_ ?_
    · rintro ⟨k, w⟩ hp
      rcases k with i | j
      · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter] at hp
        have hw : w ∈ squareVertsC := coe_finsetC ▸ Finset.mem_coe.mpr hp.1
        rw [SimpleGraph.mem_neighborFinset,
          sameLayerGraph_adj_snoc_zero_iff hx (updateBlock_mem_lowerPointsX hx (Sum.inl i) w hw)]
        refine ⟨Sum.inl i, fun k' hk' ↦ (block_updateBlock_of_ne n x hk' w).symm, ?_⟩
        simpa [updateBlock] using hp.2
      · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter] at hp
        have hw : w ∈ simplexVertsD := coe_finsetD ▸ Finset.mem_coe.mpr hp.1
        rw [SimpleGraph.mem_neighborFinset,
          sameLayerGraph_adj_snoc_zero_iff hx (updateBlock_mem_lowerPointsX hx (Sum.inr j) w hw)]
        refine ⟨Sum.inr j, fun k' hk' ↦ (block_updateBlock_of_ne n x hk' w).symm, ?_⟩
        simpa [updateBlock] using hp.2
    · rintro ⟨k₁, w₁⟩ hp₁ ⟨k₂, w₂⟩ hp₂ heq
      have hvec : updateBlock n x k₁ w₁ = updateBlock n x k₂ w₂ :=
        snoc_zero_inj (congrArg Subtype.val heq)
      have hk : k₁ = k₂ := by
        by_contra hne
        have hblk := congrArg (fun z ↦ block n z k₁) hvec
        rw [block_updateBlock_self, block_updateBlock_of_ne n x hne] at hblk
        rcases k₁ with i | j
        · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
            Finset.mem_filter] at hp₁
          rw [squareAdj_def] at hp₁
          exact hp₁.2.1 hblk.symm
        · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
            Finset.mem_filter] at hp₁
          rw [simplexAdj_def] at hp₁
          exact hp₁.2 hblk.symm
      subst hk
      have hw : w₁ = w₂ := by
        have hblk := congrArg (fun z ↦ block n z k₁) hvec
        simpa [block_updateBlock_self] using hblk
      subst hw
      rfl
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases mem_vertexSet_polytopeP_cases v.2 with ⟨z, hz, hv_eq⟩ | ⟨z, hz, hv_eq⟩
      · have hv' : v = ⟨Fin.snoc z 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hz⟩ :=
          Subtype.ext hv_eq
        rw [hv', sameLayerGraph_adj_snoc_zero_iff hx hz] at hv
        obtain ⟨k, hagree, hadj⟩ := hv
        refine ⟨⟨k, block n z k⟩, ?_, ?_⟩
        · rcases k with i | j
          · have hzi : block1 n z i ∈ finsetC := Finset.mem_coe.mp (coe_finsetC.symm ▸ hz.1 i)
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter]
            exact ⟨hzi, hadj⟩
          · have hzj : block2 n z j ∈ finsetD := Finset.mem_coe.mp (coe_finsetD.symm ▸ hz.2 j)
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter]
            exact ⟨hzj, hadj⟩
        · apply Subtype.ext
          dsimp only
          rw [hv_eq, ← eq_updateBlock_of_agree_except hagree]
      · exfalso
        have hlast := hv.2
        rw [hv_eq] at hlast
        simp at hlast
  · have hu : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
      Subtype.ext hu_eq
    subst hu
    let adjF : (k : Fin n ⊕ Fin n) → Finset (Fin 2 → ℝ)
      | Sum.inl i => finsetD.filter (simplexAdj (block1 n y i))
      | Sum.inr j => finsetC.filter (squareAdj (block2 n y j))
    have hcard_f : ∀ k : Fin n ⊕ Fin n, (adjF k).card = 2 := by
      rintro (i | j)
      · exact card_simplexAdj_neighbors (hy.1 i)
      · exact card_squareAdj_neighbors (hy.2 j)
    let dom : Finset ((k : Fin n ⊕ Fin n) × (Fin 2 → ℝ)) := Finset.univ.sigma adjF
    have hdom_card : dom.card = 4 * n := by
      rw [Finset.card_sigma]
      simp [hcard_f, Fintype.card_sum]
      omega
    conv_rhs => rw [← hdom_card]
    symm
    refine Finset.card_bij
      (s := dom) (t := (sameLayerGraph n).neighborFinset
        ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩)
      (fun p hp ↦
        have hw : match p.1 with
            | Sum.inl _ => p.2 ∈ simplexVertsD
            | Sum.inr _ => p.2 ∈ squareVertsC := by
          revert hp
          rcases p with ⟨i | j, w⟩ <;> intro hp <;>
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
              Finset.mem_filter] at hp
          · exact coe_finsetD ▸ Finset.mem_coe.mpr hp.1
          · exact coe_finsetC ▸ Finset.mem_coe.mpr hp.1
        ⟨Fin.snoc (updateBlock n y p.1 p.2) 1,
          snoc_one_mem_vertexSet_polytopeP_iff.mpr (updateBlock_mem_upperPointsY hy p.1 p.2 hw)⟩)
      ?_ ?_ ?_
    · rintro ⟨k, w⟩ hp
      rcases k with i | j
      · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter] at hp
        have hw : w ∈ simplexVertsD := coe_finsetD ▸ Finset.mem_coe.mpr hp.1
        rw [SimpleGraph.mem_neighborFinset,
          sameLayerGraph_adj_snoc_one_iff hy (updateBlock_mem_upperPointsY hy (Sum.inl i) w hw)]
        refine ⟨Sum.inl i, fun k' hk' ↦ (block_updateBlock_of_ne n y hk' w).symm, ?_⟩
        simpa [updateBlock] using hp.2
      · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter] at hp
        have hw : w ∈ squareVertsC := coe_finsetC ▸ Finset.mem_coe.mpr hp.1
        rw [SimpleGraph.mem_neighborFinset,
          sameLayerGraph_adj_snoc_one_iff hy (updateBlock_mem_upperPointsY hy (Sum.inr j) w hw)]
        refine ⟨Sum.inr j, fun k' hk' ↦ (block_updateBlock_of_ne n y hk' w).symm, ?_⟩
        simpa [updateBlock] using hp.2
    · rintro ⟨k₁, w₁⟩ hp₁ ⟨k₂, w₂⟩ hp₂ heq
      have hvec : updateBlock n y k₁ w₁ = updateBlock n y k₂ w₂ :=
        snoc_one_inj (congrArg Subtype.val heq)
      have hk : k₁ = k₂ := by
        by_contra hne
        have hblk := congrArg (fun z ↦ block n z k₁) hvec
        rw [block_updateBlock_self, block_updateBlock_of_ne n y hne] at hblk
        rcases k₁ with i | j
        · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
            Finset.mem_filter] at hp₁
          rw [simplexAdj_def] at hp₁
          exact hp₁.2 hblk.symm
        · simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF,
            Finset.mem_filter] at hp₁
          rw [squareAdj_def] at hp₁
          exact hp₁.2.1 hblk.symm
      subst hk
      have hw : w₁ = w₂ := by
        have hblk := congrArg (fun z ↦ block n z k₁) hvec
        simpa [block_updateBlock_self] using hblk
      subst hw
      rfl
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases mem_vertexSet_polytopeP_cases v.2 with ⟨z, hz, hv_eq⟩ | ⟨z, hz, hv_eq⟩
      · exfalso
        have hlast := hv.2
        rw [hv_eq] at hlast
        simp at hlast
      · have hv' : v = ⟨Fin.snoc z 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hz⟩ :=
          Subtype.ext hv_eq
        rw [hv', sameLayerGraph_adj_snoc_one_iff hy hz] at hv
        obtain ⟨k, hagree, hadj⟩ := hv
        refine ⟨⟨k, block n z k⟩, ?_, ?_⟩
        · rcases k with i | j
          · have hzi : block1 n z i ∈ finsetD := Finset.mem_coe.mp (coe_finsetD.symm ▸ hz.1 i)
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter]
            exact ⟨hzi, hadj⟩
          · have hzj : block2 n z j ∈ finsetC := Finset.mem_coe.mp (coe_finsetC.symm ▸ hz.2 j)
            simp only [dom, Finset.mem_sigma, Finset.mem_univ, true_and, adjF, Finset.mem_filter]
            exact ⟨hzj, hadj⟩
        · apply Subtype.ext
          dsimp only
          rw [hv_eq, ← eq_updateBlock_of_agree_except hagree]

/-- The same-layer edge set `E_same` of `P_n` has cardinality `4 * n * 12 ^ n`. -/
theorem card_edgeFinset_sameLayerGraph (n : ℕ) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (sameLayerGraph n).Adj] :
    (sameLayerGraph n).edgeFinset.card = 4 * n * 12 ^ n := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (sameLayerGraph n)
  simp only [degree_sameLayerGraph, Finset.sum_const, Finset.card_univ,
    card_vertexSet_polytopeP, smul_eq_mul] at hsum
  have h2 : 2 * (sameLayerGraph n).edgeFinset.card = 2 * (4 * n * 12 ^ n) := by linarith
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2

/-- The cross-layer edge set `E_cross` of `P_n` has cardinality `25 ^ n`. -/
theorem card_edgeFinset_crossLayerGraph (n : ℕ) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (crossLayerGraph n).Adj] :
    (crossLayerGraph n).edgeFinset.card = 25 ^ n := by
  classical
  let Rfin : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    (finsetC ×ˢ finsetD).filter (fun p ↦ compatRelR p.1 p.2)
  have hRcard : Rfin.card = 5 := card_compatRelR
  let dom := (Fintype.piFinset fun _ : Fin n ↦ Rfin) ×ˢ (Fintype.piFinset fun _ : Fin n ↦ Rfin)
  have hdom_card : dom.card = 25 ^ n := by
    simp [dom, Finset.card_product, Fintype.card_piFinset, hRcard, ← Nat.mul_pow]
  rw [← hdom_card]
  symm
  refine Finset.card_bij (s := dom) (t := (crossLayerGraph n).edgeFinset)
    (fun pq hpq ↦
      have hp : pq.1 ∈ Fintype.piFinset fun _ : Fin n ↦ Rfin := (Finset.mem_product.mp hpq).1
      have hq : pq.2 ∈ Fintype.piFinset fun _ : Fin n ↦ Rfin := (Finset.mem_product.mp hpq).2
      have hx : mkBlocks n (fun i ↦ (pq.1 i).1) (fun j ↦ (pq.2 j).2) ∈ lowerPointsX n := by
        simp only [Fintype.mem_piFinset, Rfin, Finset.mem_filter] at hp hq
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · rw [block1_mkBlocks]
          exact coe_finsetC ▸ Finset.mem_coe.mpr (Finset.mem_product.mp (hp i).1).1
        · rw [block2_mkBlocks]
          exact coe_finsetD ▸ Finset.mem_coe.mpr (Finset.mem_product.mp (hq j).1).2
      have hy : mkBlocks n (fun i ↦ (pq.1 i).2) (fun j ↦ (pq.2 j).1) ∈ upperPointsY n := by
        simp only [Fintype.mem_piFinset, Rfin, Finset.mem_filter] at hp hq
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · rw [block1_mkBlocks]
          exact coe_finsetD ▸ Finset.mem_coe.mpr (Finset.mem_product.mp (hp i).1).2
        · rw [block2_mkBlocks]
          exact coe_finsetC ▸ Finset.mem_coe.mpr (Finset.mem_product.mp (hq j).1).1
      s(⟨Fin.snoc (mkBlocks n (fun i ↦ (pq.1 i).1) (fun j ↦ (pq.2 j).2)) 0,
          snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩,
        ⟨Fin.snoc (mkBlocks n (fun i ↦ (pq.1 i).2) (fun j ↦ (pq.2 j).1)) 1,
          snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩))
    ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    simp only [Fintype.mem_piFinset, Rfin, Finset.mem_filter, Finset.mem_product] at hp hq
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      crossLayerGraph_adj_snoc_zero_snoc_one_iff
        ⟨fun i ↦ by rw [block1_mkBlocks]; exact coe_finsetC ▸ Finset.mem_coe.mpr (hp i).1.1,
         fun j ↦ by rw [block2_mkBlocks]; exact coe_finsetD ▸ Finset.mem_coe.mpr (hq j).1.2⟩
        ⟨fun i ↦ by rw [block1_mkBlocks]; exact coe_finsetD ▸ Finset.mem_coe.mpr (hp i).1.2,
         fun j ↦ by rw [block2_mkBlocks]; exact coe_finsetC ▸ Finset.mem_coe.mpr (hq j).1.1⟩]
    exact ⟨fun i ↦ by simpa using (hp i).2, fun j ↦ by simpa using (hq j).2⟩
  · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨huv, _⟩
    · have hx := snoc_zero_inj (congrArg Subtype.val hu)
      have hy := snoc_one_inj (congrArg Subtype.val hv)
      refine Prod.ext (funext fun i ↦ Prod.ext ?_ ?_) (funext fun j ↦ Prod.ext ?_ ?_)
      · simpa using congrArg (fun z ↦ block1 n z i) hx
      · simpa using congrArg (fun z ↦ block1 n z i) hy
      · simpa using congrArg (fun z ↦ block2 n z j) hy
      · simpa using congrArg (fun z ↦ block2 n z j) hx
    · exact False.elim (snoc_zero_ne_snoc_one _ _ (congrArg Subtype.val huv))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x, hx, hu_eq⟩ | ⟨y, hy, hu_eq⟩
      · rcases mem_vertexSet_polytopeP_cases v.2 with ⟨z, _, hv_eq⟩ | ⟨y, hy, hv_eq⟩
        · exfalso; have := he.2; rw [hu_eq, hv_eq] at this; simp at this
        · have hu : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
            Subtype.ext hu_eq
          have hv : v = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
            Subtype.ext hv_eq
          rw [hu, hv, crossLayerGraph_adj_snoc_zero_snoc_one_iff hx hy] at he
          refine ⟨(fun i ↦ (block1 n x i, block1 n y i), fun j ↦ (block2 n y j, block2 n x j)),
            ?_, ?_⟩
          · simp only [dom, Finset.mem_product, Fintype.mem_piFinset, Rfin, Finset.mem_filter]
            exact ⟨fun i ↦ ⟨⟨Finset.mem_coe.mp (coe_finsetC.symm ▸ hx.1 i),
                 Finset.mem_coe.mp (coe_finsetD.symm ▸ hy.1 i)⟩, he.1 i⟩,
              fun j ↦ ⟨⟨Finset.mem_coe.mp (coe_finsetC.symm ▸ hy.2 j),
                 Finset.mem_coe.mp (coe_finsetD.symm ▸ hx.2 j)⟩, he.2 j⟩⟩
          · simp [← hu_eq, ← hv_eq]
      · rcases mem_vertexSet_polytopeP_cases v.2 with ⟨x, hx, hv_eq⟩ | ⟨z, _, hv_eq⟩
        · have hu : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
            Subtype.ext hu_eq
          have hv : v = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
            Subtype.ext hv_eq
          have he' : (crossLayerGraph n).Adj v u := SimpleGraph.Adj.symm he
          rw [hv, hu, crossLayerGraph_adj_snoc_zero_snoc_one_iff hx hy] at he'
          refine ⟨(fun i ↦ (block1 n x i, block1 n y i), fun j ↦ (block2 n y j, block2 n x j)),
            ?_, ?_⟩
          · simp only [dom, Finset.mem_product, Fintype.mem_piFinset, Rfin, Finset.mem_filter]
            exact ⟨fun i ↦ ⟨⟨Finset.mem_coe.mp (coe_finsetC.symm ▸ hx.1 i),
                 Finset.mem_coe.mp (coe_finsetD.symm ▸ hy.1 i)⟩, he'.1 i⟩,
              fun j ↦ ⟨⟨Finset.mem_coe.mp (coe_finsetC.symm ▸ hy.2 j),
                 Finset.mem_coe.mp (coe_finsetD.symm ▸ hx.2 j)⟩, he'.2 j⟩⟩
          · simp [← hu_eq, ← hv_eq, Sym2.eq_swap]
        · exfalso; have := he.2; rw [hu_eq, hv_eq] at this; simp at this

/-- The total edge set `E_n = E_same ∪ E_cross` of `P_n` has cardinality
`25 ^ n + 4 * n * 12 ^ n`. -/
theorem card_edgeFinset_polytopeGraph (n : ℕ) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (polytopeGraph (polytopeP n)).Adj] :
    (polytopeGraph (polytopeP n)).edgeFinset.card = 25 ^ n + 4 * n * 12 ^ n := by
  classical
  have hedge_eq : (polytopeGraph (polytopeP n)).edgeFinset =
      (sameLayerGraph n).edgeFinset ∪ (crossLayerGraph n).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [polytopeGraph_eq_sup_sameLayer_crossLayer]
  have hdisj : Disjoint (sameLayerGraph n).edgeFinset (crossLayerGraph n).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
      have hbot : (sameLayerGraph n ⊓ crossLayerGraph n).Adj u v := ⟨he1, he2⟩
      rw [disjoint_iff.mp (disjoint_sameLayerGraph_crossLayerGraph n)] at hbot
      exact hbot
  rw [hedge_eq, Finset.card_union_of_disjoint hdisj, card_edgeFinset_sameLayerGraph,
    card_edgeFinset_crossLayerGraph, add_comm]

end VertexAndEdgeCounts

/-! ### 2. Active-Block Sets and Cross-Layer Connected Components -/

section CrossLayerComponents

/-- The set `I(u) = {i ∈ Fin n : u_i ≠ 00}` of active first-group blocks of `u ∈ ℝ^{4n + 1}`. -/
noncomputable def activeFirstGroup (n : ℕ) (u : Fin (4 * n + 1) → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ block1 n (Fin.init u) i ≠ vec00

/-- The set `J(u) = {j ∈ Fin n : u_{n + j} ≠ 00}` of active second-group blocks of `u ∈ ℝ^{4n + 1}`.
-/
noncomputable def activeSecondGroup (n : ℕ) (u : Fin (4 * n + 1) → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ block2 n (Fin.init u) j ≠ vec00

@[simp, grind =]
theorem mem_activeFirstGroup_iff {n : ℕ} {u : Fin (4 * n + 1) → ℝ} {i : Fin n} :
    i ∈ activeFirstGroup n u ↔ block1 n (Fin.init u) i ≠ vec00 := by
  classical
  simp [activeFirstGroup]

@[simp, grind =]
theorem mem_activeSecondGroup_iff {n : ℕ} {u : Fin (4 * n + 1) → ℝ} {j : Fin n} :
    j ∈ activeSecondGroup n u ↔ block2 n (Fin.init u) j ≠ vec00 := by
  classical
  simp [activeSecondGroup]

/-- **Lemma (`lem:components`, invariance)**: every cross-layer edge `u ~ v` in
`(V_n, E_cross)` preserves the active-block sets `I(u) = I(v)` and `J(u) = J(v)`. -/
theorem lemma_components_invariant {n : ℕ} {u v : vertexSet (polytopeP n)}
    (h : (crossLayerGraph n).Adj u v) :
    activeFirstGroup n u.1 = activeFirstGroup n v.1 ∧
      activeSecondGroup n u.1 = activeSecondGroup n v.1 := by
  have hlayer : ∀ {x y : Fin (4 * n) → ℝ} (hx : x ∈ lowerPointsX n) (hy : y ∈ upperPointsY n),
      (crossLayerGraph n).Adj
        ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩
        ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ →
      activeFirstGroup n (Fin.snoc x 0) = activeFirstGroup n (Fin.snoc y 1) ∧
        activeSecondGroup n (Fin.snoc x 0) = activeSecondGroup n (Fin.snoc y 1) := by
    intro x y hx hy hadj
    obtain ⟨h1, h2⟩ := (crossLayerGraph_adj_snoc_zero_snoc_one_iff hx hy).mp hadj
    refine ⟨Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
    · simp [compatRelR_eq_vec00_iff (h1 i)]
    · simp [(compatRelR_eq_vec00_iff (h2 j)).symm]
  rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x, hx, hu_eq⟩ | ⟨y, hy, hu_eq⟩
  · rcases mem_vertexSet_polytopeP_cases v.2 with ⟨z, _, hv_eq⟩ | ⟨y, hy, hv_eq⟩
    · exfalso; have := h.2; rw [hu_eq, hv_eq] at this; simp at this
    · have hu : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
        Subtype.ext hu_eq
      have hv : v = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
        Subtype.ext hv_eq
      subst hu; subst hv
      exact hlayer hx hy h
  · rcases mem_vertexSet_polytopeP_cases v.2 with ⟨x, hx, hv_eq⟩ | ⟨z, _, hv_eq⟩
    · have hu : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
        Subtype.ext hu_eq
      have hv : v = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
        Subtype.ext hv_eq
      subst hu; subst hv
      obtain ⟨hI, hJ⟩ := hlayer hx hy (SimpleGraph.Adj.symm h)
      exact ⟨hI.symm, hJ.symm⟩
    · exfalso; have := h.2; rw [hu_eq, hv_eq] at this; simp at this

theorem reachable_crossLayerGraph_invariant {n : ℕ} {u v : vertexSet (polytopeP n)}
    (h : (crossLayerGraph n).Reachable u v) :
    activeFirstGroup n u.1 = activeFirstGroup n v.1 ∧
      activeSecondGroup n u.1 = activeSecondGroup n v.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons hadj _ ih =>
    obtain ⟨hI, hJ⟩ := lemma_components_invariant hadj
    exact ⟨hI.trans ih.1, hJ.trans ih.2⟩

/-- The fiber `V_{K, L} = {u ∈ V_n : I(u) = K ∧ J(u) = L}` of vertices with active-block sets
`K` and `L`. -/
def componentV (n : ℕ) (K L : Finset (Fin n)) : Set (vertexSet (polytopeP n)) :=
  {u | activeFirstGroup n u.1 = K ∧ activeSecondGroup n u.1 = L}

/-- Definitional expansion of `componentV`. -/
theorem componentV_def (n : ℕ) (K L : Finset (Fin n)) :
    componentV n K L = {u | activeFirstGroup n u.1 = K ∧ activeSecondGroup n u.1 = L} := rfl

/-- Membership characterization for `componentV`. -/
@[simp, grind =]
theorem mem_componentV_iff {n : ℕ} {K L : Finset (Fin n)} {u : vertexSet (polytopeP n)} :
    u ∈ componentV n K L ↔ activeFirstGroup n u.1 = K ∧ activeSecondGroup n u.1 = L := Iff.rfl

private noncomputable def anchorLowerX (n : ℕ) (K L : Finset (Fin n)) : Fin (4 * n) → ℝ := by
  classical
  exact mkBlocks n (fun i ↦ if i ∈ K then vec11 else vec00)
    (fun j ↦ if j ∈ L then vec10 else vec00)

private lemma anchorLowerX_mem_lowerPointsX (n : ℕ) (K L : Finset (Fin n)) :
    anchorLowerX n K L ∈ lowerPointsX n := by
  classical
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [anchorLowerX]; rw [block1_mkBlocks]; split_ifs <;> simp
  · dsimp only [anchorLowerX]; rw [block2_mkBlocks]; split_ifs <;> simp

private noncomputable def anchorLowerV (n : ℕ) (K L : Finset (Fin n)) :
    vertexSet (polytopeP n) :=
  ⟨Fin.snoc (anchorLowerX n K L) 0,
    snoc_zero_mem_vertexSet_polytopeP_iff.mpr (anchorLowerX_mem_lowerPointsX n K L)⟩

private lemma anchorLowerV_mem_componentV (n : ℕ) (K L : Finset (Fin n)) :
    anchorLowerV n K L ∈ componentV n K L := by
  classical
  refine ⟨Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · simp [anchorLowerV, anchorLowerX, vec00_ne_vec11.symm]
  · simp [anchorLowerV, anchorLowerX, vec00_ne_vec10.symm]

private lemma reachable_induce_anchorLowerV_of_lower {n : ℕ} {K L : Finset (Fin n)}
    {x : Fin (4 * n) → ℝ} (hx : x ∈ lowerPointsX n)
    (hu : (⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :
      vertexSet (polytopeP n)) ∈ componentV n K L) :
    ((crossLayerGraph n).induce (componentV n K L)).Reachable
      ⟨⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩, hu⟩
      ⟨anchorLowerV n K L, anchorLowerV_mem_componentV n K L⟩ := by
  classical
  have hd_ex : ∀ i : Fin n, ∃ d ∈ simplexVertsD,
      compatRelR (block1 n x i) d ∧ compatRelR (block1 n (anchorLowerX n K L) i) d := by
    intro i
    by_cases hi : i ∈ K
    · have hne : block1 n x i ≠ vec00 := by
        have := (Finset.ext_iff.mp hu.1 i).mpr hi
        simpa using this
      obtain ⟨d, hd, hc1, hc2⟩ := exists_common_partner_C (hx.1 i) hne
      refine ⟨d, hd, hc1, ?_⟩
      dsimp only [anchorLowerX]
      simp [hi, hc2]
    · have heq : block1 n x i = vec00 := by
        have := mt (Finset.ext_iff.mp hu.1 i).mp hi
        simpa using this
      refine ⟨vec00, by simp, ?_, ?_⟩
      · rw [heq]; exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [anchorLowerX]
        simp only [hi, ↓reduceIte, block1_mkBlocks]
        exact Or.inl ⟨rfl, rfl⟩
  have hc_ex : ∀ j : Fin n, ∃ c ∈ squareVertsC,
      compatRelR c (block2 n x j) ∧ compatRelR c (block2 n (anchorLowerX n K L) j) := by
    intro j
    by_cases hj : j ∈ L
    · have hne : block2 n x j ≠ vec00 := by
        have := (Finset.ext_iff.mp hu.2 j).mpr hj
        simpa using this
      obtain ⟨c, hc, hc1, hc2⟩ := exists_common_partner_D (hx.2 j) hne
      refine ⟨c, hc, hc1, ?_⟩
      dsimp only [anchorLowerX]
      simp [hj, hc2]
    · have heq : block2 n x j = vec00 := by
        have := mt (Finset.ext_iff.mp hu.2 j).mp hj
        simpa using this
      refine ⟨vec00, by simp, ?_, ?_⟩
      · rw [heq]; exact Or.inl ⟨rfl, rfl⟩
      · dsimp only [anchorLowerX]
        simp only [hj, ↓reduceIte, block2_mkBlocks]
        exact Or.inl ⟨rfl, rfl⟩
  choose d hd_mem hd_rel using hd_ex
  choose c hc_mem hc_rel using hc_ex
  let y : Fin (4 * n) → ℝ := mkBlocks n d c
  have hy : y ∈ upperPointsY n :=
    ⟨fun i ↦ by simpa [y] using hd_mem i, fun j ↦ by simpa [y] using hc_mem j⟩
  let w : vertexSet (polytopeP n) :=
    ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩
  have hadj1 : (crossLayerGraph n).Adj
      ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ w :=
    (crossLayerGraph_adj_snoc_zero_snoc_one_iff hx hy).mpr
      ⟨fun i ↦ by simpa [y] using (hd_rel i).1, fun j ↦ by simpa [y] using (hc_rel j).1⟩
  have hadj2 : (crossLayerGraph n).Adj (anchorLowerV n K L) w :=
    (crossLayerGraph_adj_snoc_zero_snoc_one_iff (anchorLowerX_mem_lowerPointsX n K L) hy).mpr
      ⟨fun i ↦ by simpa [y] using (hd_rel i).2, fun j ↦ by simpa [y] using (hc_rel j).2⟩
  have hw_mem : w ∈ componentV n K L := by
    obtain ⟨hI, hJ⟩ := lemma_components_invariant hadj1
    exact ⟨hI.symm.trans hu.1, hJ.symm.trans hu.2⟩
  have h1 : ((crossLayerGraph n).induce (componentV n K L)).Adj
      ⟨⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩, hu⟩ ⟨w, hw_mem⟩ := hadj1
  have h2 : ((crossLayerGraph n).induce (componentV n K L)).Adj
      ⟨w, hw_mem⟩ ⟨anchorLowerV n K L, anchorLowerV_mem_componentV n K L⟩ :=
    SimpleGraph.Adj.symm hadj2
  exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable h1) (SimpleGraph.Adj.reachable h2)

/-- **Lemma (`lem:components`, connectedness)**: each fiber `V_{K, L}` induces a connected
subgraph of `(V_n, E_cross)`. -/
theorem connected_induce_componentV (n : ℕ) (K L : Finset (Fin n)) :
    ((crossLayerGraph n).induce (componentV n K L)).Connected where
  nonempty := ⟨⟨anchorLowerV n K L, anchorLowerV_mem_componentV n K L⟩⟩
  preconnected := by
    have hreach_anchor : ∀ u : componentV n K L,
        ((crossLayerGraph n).induce (componentV n K L)).Reachable
          u ⟨anchorLowerV n K L, anchorLowerV_mem_componentV n K L⟩ := by
      rintro ⟨u, hu⟩
      rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x, hx, hu_eq⟩ | ⟨y, hy, hu_eq⟩
      · have hu' : u = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
          Subtype.ext hu_eq
        subst hu'
        exact reachable_induce_anchorLowerV_of_lower hx hu
      · have hu' : u = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
          Subtype.ext hu_eq
        subst hu'
        choose d hd_mem hd_rel using fun i ↦ exists_partner_of_mem_D (hy.1 i)
        choose c hc_mem hc_rel using fun j ↦ exists_partner_of_mem_C (hy.2 j)
        let x : Fin (4 * n) → ℝ := mkBlocks n d c
        have hx : x ∈ lowerPointsX n :=
          ⟨fun i ↦ by simpa [x] using hd_mem i, fun j ↦ by simpa [x] using hc_mem j⟩
        let w : vertexSet (polytopeP n) :=
          ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩
        have hadj : (crossLayerGraph n).Adj w
            ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
          (crossLayerGraph_adj_snoc_zero_snoc_one_iff hx hy).mpr
            ⟨fun i ↦ by simpa [x] using hd_rel i, fun j ↦ by simpa [x] using hc_rel j⟩
        have hw_mem : w ∈ componentV n K L := by
          obtain ⟨hI, hJ⟩ := lemma_components_invariant hadj
          exact ⟨hI.trans hu.1, hJ.trans hu.2⟩
        have hadj_ind : ((crossLayerGraph n).induce (componentV n K L)).Adj
            ⟨⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩, hu⟩ ⟨w, hw_mem⟩ :=
          SimpleGraph.Adj.symm hadj
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable hadj_ind)
          (reachable_induce_anchorLowerV_of_lower hx hw_mem)
    intro u v
    exact (hreach_anchor u).trans (hreach_anchor v).symm

/-- Any two vertices in `componentV n K L` are reachable from one another in `crossLayerGraph n`. -/
theorem reachable_crossLayerGraph_of_mem_componentV {n : ℕ} {K L : Finset (Fin n)}
    {u v : vertexSet (polytopeP n)} (hu : u ∈ componentV n K L) (hv : v ∈ componentV n K L) :
    (crossLayerGraph n).Reachable u v := by
  have h := (connected_induce_componentV n K L).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact h.map (SimpleGraph.Embedding.induce (componentV n K L)).toHom

/-- **Lemma (`lem:components`, connected component)**: each `V_{K, L}` is the support of a
connected component of `(V_n, E_cross)`. -/
theorem exists_connectedComponent_supp_eq_componentV (n : ℕ) (K L : Finset (Fin n)) :
    ∃ C : (crossLayerGraph n).ConnectedComponent, C.supp = componentV n K L := by
  have hu₀ : activeFirstGroup n (anchorLowerV n K L).1 = K ∧
      activeSecondGroup n (anchorLowerV n K L).1 = L := anchorLowerV_mem_componentV n K L
  refine ⟨(crossLayerGraph n).connectedComponentMk (anchorLowerV n K L), Set.ext fun v ↦ ?_⟩
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro hreach
    obtain ⟨hI, hJ⟩ := reachable_crossLayerGraph_invariant hreach
    exact ⟨hI.trans hu₀.1, hJ.trans hu₀.2⟩
  · intro hv
    exact reachable_crossLayerGraph_of_mem_componentV hv hu₀

/-- Finite enumeration of the lower-layer points `x ∈ X_n` whose active-block sets are `(K, L)`. -/
noncomputable def componentLowerFinset (n : ℕ) (K L : Finset (Fin n)) :
    Finset (Fin (4 * n) → ℝ) := by
  classical
  exact ((Fintype.piFinset fun i : Fin n ↦
      if i ∈ K then ({vec10, vec01, vec11} : Finset (Fin 2 → ℝ)) else {vec00}) ×ˢ
    (Fintype.piFinset fun j : Fin n ↦
      if j ∈ L then ({vec10, vec01} : Finset (Fin 2 → ℝ)) else {vec00})).map
    (blocksEquiv n).symm.toEmbedding

/-- Finite enumeration of the upper-layer points `y ∈ Y_n` whose active-block sets are `(K, L)`. -/
noncomputable def componentUpperFinset (n : ℕ) (K L : Finset (Fin n)) :
    Finset (Fin (4 * n) → ℝ) := by
  classical
  exact ((Fintype.piFinset fun i : Fin n ↦
      if i ∈ K then ({vec10, vec01} : Finset (Fin 2 → ℝ)) else {vec00}) ×ˢ
    (Fintype.piFinset fun j : Fin n ↦
      if j ∈ L then ({vec10, vec01, vec11} : Finset (Fin 2 → ℝ)) else {vec00})).map
    (blocksEquiv n).symm.toEmbedding

theorem mem_componentLowerFinset_iff {n : ℕ} {K L : Finset (Fin n)} {x : Fin (4 * n) → ℝ} :
    x ∈ componentLowerFinset n K L ↔
      ∃ hx : x ∈ lowerPointsX n,
        (⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :
          vertexSet (polytopeP n)) ∈ componentV n K L := by
  classical
  rw [componentLowerFinset]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product,
    Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩
    have hx : mkBlocks n f g ∈ lowerPointsX n := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hfi := hf i
        split_ifs at hfi <;> simp_all
      · have hgj := hg j
        split_ifs at hgj <;> simp_all
    refine ⟨hx, Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
    · simp only [mem_activeFirstGroup_iff, Fin.init_snoc, ne_eq]
      have hfi := hf i
      by_cases hi : i ∈ K
      · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hfi
        rcases hfi with h | h | h <;> simp [h, hi, vec00_ne_vec10.symm, vec00_ne_vec01.symm,
          vec00_ne_vec11.symm]
      · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hfi
        simp [hfi, hi]
    · simp only [mem_activeSecondGroup_iff, Fin.init_snoc, ne_eq]
      have hgj := hg j
      by_cases hj : j ∈ L
      · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hgj
        rcases hgj with h | h <;> simp [h, hj, vec00_ne_vec10.symm, vec00_ne_vec01.symm]
      · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hgj
        simp [hgj, hj]
  · rintro ⟨hx, hI, hJ⟩
    refine ⟨block1 n x, block2 n x, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, mkBlocks_block1_block2 n x⟩
    · by_cases hi : i ∈ K
      · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        have hne : block1 n x i ≠ vec00 := by
          simpa using (Finset.ext_iff.mp hI i).mpr hi
        rcases mem_squareVertsC_iff.mp (hx.1 i) with h | h | h | h
        · exact False.elim (hne h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [hi, ↓reduceIte, Finset.mem_singleton]
        have := mt (Finset.ext_iff.mp hI i).mp hi
        simpa using this
    · by_cases hj : j ∈ L
      · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        have hne : block2 n x j ≠ vec00 := by
          simpa using (Finset.ext_iff.mp hJ j).mpr hj
        rcases mem_simplexVertsD_iff.mp (hx.2 j) with h | h | h
        · exact False.elim (hne h)
        · exact Or.inl h
        · exact Or.inr h
      · simp only [hj, ↓reduceIte, Finset.mem_singleton]
        have := mt (Finset.ext_iff.mp hJ j).mp hj
        simpa using this

theorem mem_componentUpperFinset_iff {n : ℕ} {K L : Finset (Fin n)} {y : Fin (4 * n) → ℝ} :
    y ∈ componentUpperFinset n K L ↔
      ∃ hy : y ∈ upperPointsY n,
        (⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :
          vertexSet (polytopeP n)) ∈ componentV n K L := by
  classical
  rw [componentUpperFinset]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product,
    Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩
    have hy : mkBlocks n f g ∈ upperPointsY n := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hfi := hf i
        split_ifs at hfi <;> simp_all
      · have hgj := hg j
        split_ifs at hgj <;> simp_all
    refine ⟨hy, Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
    · simp only [mem_activeFirstGroup_iff, Fin.init_snoc, ne_eq]
      have hfi := hf i
      by_cases hi : i ∈ K
      · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hfi
        rcases hfi with h | h <;> simp [h, hi, vec00_ne_vec10.symm, vec00_ne_vec01.symm]
      · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hfi
        simp [hfi, hi]
    · simp only [mem_activeSecondGroup_iff, Fin.init_snoc, ne_eq]
      have hgj := hg j
      by_cases hj : j ∈ L
      · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hgj
        rcases hgj with h | h | h <;> simp [h, hj, vec00_ne_vec10.symm, vec00_ne_vec01.symm,
          vec00_ne_vec11.symm]
      · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hgj
        simp [hgj, hj]
  · rintro ⟨hy, hI, hJ⟩
    refine ⟨block1 n y, block2 n y, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, mkBlocks_block1_block2 n y⟩
    · by_cases hi : i ∈ K
      · simp only [hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        have hne : block1 n y i ≠ vec00 := by
          simpa using (Finset.ext_iff.mp hI i).mpr hi
        rcases mem_simplexVertsD_iff.mp (hy.1 i) with h | h | h
        · exact False.elim (hne h)
        · exact Or.inl h
        · exact Or.inr h
      · simp only [hi, ↓reduceIte, Finset.mem_singleton]
        have := mt (Finset.ext_iff.mp hI i).mp hi
        simpa using this
    · by_cases hj : j ∈ L
      · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        have hne : block2 n y j ≠ vec00 := by
          simpa using (Finset.ext_iff.mp hJ j).mpr hj
        rcases mem_squareVertsC_iff.mp (hy.2 j) with h | h | h | h
        · exact False.elim (hne h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [hj, ↓reduceIte, Finset.mem_singleton]
        have := mt (Finset.ext_iff.mp hJ j).mp hj
        simpa using this

private lemma card_finset_nonzeroC [DecidableEq (Fin 2 → ℝ)] :
    ({vec10, vec01, vec11} : Finset (Fin 2 → ℝ)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair vec01_ne_vec11]
  simp [vec10_ne_vec01, vec10_ne_vec11]

private lemma card_finset_nonzeroD [DecidableEq (Fin 2 → ℝ)] :
    ({vec10, vec01} : Finset (Fin 2 → ℝ)).card = 2 :=
  Finset.card_pair vec10_ne_vec01

/-- **Lemma (`lem:components`, lower layer count)**: the lower layer of `V_{K, L}` has
cardinality `3 ^ |K| * 2 ^ |L|`. -/
@[simp]
theorem card_componentLowerFinset (n : ℕ) (K L : Finset (Fin n)) :
    (componentLowerFinset n K L).card = 3 ^ K.card * 2 ^ L.card := by
  classical
  simp only [componentLowerFinset, Finset.card_map, Finset.card_product, Fintype.card_piFinset]
  congr 1
  · calc ∏ i : Fin n, (if i ∈ K then ({vec10, vec01, vec11} : Finset (Fin 2 → ℝ)) else {vec00}).card
        = ∏ i : Fin n, if i ∈ K then 3 else 1 := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [card_finset_nonzeroC]
      _ = 3 ^ K.card := by simp
  · calc ∏ j : Fin n, (if j ∈ L then ({vec10, vec01} : Finset (Fin 2 → ℝ)) else {vec00}).card
        = ∏ j : Fin n, if j ∈ L then 2 else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [card_finset_nonzeroD]
      _ = 2 ^ L.card := by simp

/-- **Lemma (`lem:components`, upper layer count)**: the upper layer of `V_{K, L}` has
cardinality `2 ^ |K| * 3 ^ |L|`. -/
@[simp]
theorem card_componentUpperFinset (n : ℕ) (K L : Finset (Fin n)) :
    (componentUpperFinset n K L).card = 2 ^ K.card * 3 ^ L.card := by
  classical
  simp only [componentUpperFinset, Finset.card_map, Finset.card_product, Fintype.card_piFinset]
  congr 1
  · calc ∏ i : Fin n, (if i ∈ K then ({vec10, vec01} : Finset (Fin 2 → ℝ)) else {vec00}).card
        = ∏ i : Fin n, if i ∈ K then 2 else 1 := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [card_finset_nonzeroD]
      _ = 2 ^ K.card := by simp
  · calc ∏ j : Fin n, (if j ∈ L then ({vec10, vec01, vec11} : Finset (Fin 2 → ℝ)) else {vec00}).card
        = ∏ j : Fin n, if j ∈ L then 3 else 1 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [card_finset_nonzeroC]
      _ = 3 ^ L.card := by simp

end CrossLayerComponents

end Papers.arxiv_2608_01870
