module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.SimpleGraph

/-!
# Extremal Spanning Trees and Combinatorial Surgery (`arXiv:2609.26162`)

Deterministic graph-theoretic and combinatorial foundations for maximum-cost spanning trees (MASTs)
and minimum-cost spanning trees (MSTs) on finite graphs with nonnegative symmetric edge costs,
supporting Sections 2, 4, 5, 6, 8, 9, and 10 of Ghurumuruhan Ganesan, *"Extremal Spanning Trees of
Random Marked Graphs with Independent Edge Weights"* (`arXiv:2609.26162`).

## Main declarations

- **Edge costs**: `edgeCost`, `edgeCost_def`, `edgeCost_bot`, `edgeCost_nonneg`, `edgeCost_mono`,
  `edgeCost_le_top`.
- **Extremal spanning tree costs**: `componentCard`, `maxComponentCard`, `compTreeCost`,
  `largestCompTreeCosts`, `maxSpanningTreeCost`, `minSpanningTreeCost`,
  `largestCompTreeCosts_finite`,
  `largestCompTreeCosts_nonempty`, `minSpanningTreeCost_nonneg`, `maxSpanningTreeCost_nonneg`,
  `minSpanningTreeCost_le_maxSpanningTreeCost`, `maxSpanningTreeCost_le_edgeCost`,
  `minSpanningTreeCost_le_edgeCost`, `edgeCost_le_maxSpanningTreeCost_of_isTree`,
  `minSpanningTreeCost_le_edgeCost_of_isTree`, `exists_isTree_edgeCost_eq_maxSpanningTreeCost`,
  `exists_isTree_edgeCost_eq_minSpanningTreeCost`.
- **Symmetry, continuity, measurability**: `maxSpanningTreeCost_map_perm`,
  `minSpanningTreeCost_map_perm`, `continuous_maxSpanningTreeCost`,
  `continuous_minSpanningTreeCost`, `measurable_maxSpanningTreeCost`,
  `measurable_minSpanningTreeCost`, `measurableSet_singleton_simpleGraph`,
  `measurable_simpleGraph_of_measurableSet_eq`, `measurable_maxSpanningTreeCost_comp`,
  `measurable_minSpanningTreeCost_comp`.
- **Matchings**: `IsMatching`, `isAcyclic_fromEdgeSet_of_isMatching`,
  `sum_le_maxSpanningTreeCost_of_isMatching`, `exists_isMatching_card_ge_of_degree_sum_lt`.
- **Edge & vertex surgery**: `maxSpanningTreeCost_deleteEdges_le`,
  `maxSpanningTreeCost_sub_deleteEdges_le`, `minSpanningTreeCost_le_deleteEdges`,
  `minSpanningTreeCost_deleteEdges_sub_le`, `maxSpanningTreeCost_induce_ne_le`,
  `maxSpanningTreeCost_sub_induce_ne_le`, `minSpanningTreeCost_le_induce_ne_add`,
  `minSpanningTreeCost_induce_ne_le_add`.
- **Path extension, stitching, cuts**: `minSpanningTreeCost_le_sum_path_add`,
  `connected_and_minSpanningTreeCost_le_of_partition`, `exists_cut_of_not_connected`,
  `IsBipartiteMatching`, `exists_max_bipartiteMatching`,
  `exists_unmatched_no_edge_of_bipartite_matching`.

## Source correspondence

Deterministic spanning-tree, matching, cut, and surgery lemmas supporting
`mst_cmb_pap16.tex`, Sections 2, 4, 5, 6, 8, 9, and 10.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_26162

open SimpleGraph

/-! ### 1. Edge Cost of a Finite Simple Graph -/

section EdgeCost
variable {V W : Type*} [Fintype V]

/-- Total edge cost of a finite simple graph `G` with respect to symmetric cost `c`. -/
def edgeCost (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, c e

/-- Definitional unfolding of `edgeCost` as a sum over `G.edgeFinset`. -/
theorem edgeCost_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    edgeCost G c = ∑ e ∈ G.edgeFinset, c e := by rfl

/-- The empty graph has zero edge cost. -/
@[simp] theorem edgeCost_bot (c : Sym2 V → ℝ) : edgeCost (⊥ : SimpleGraph V) c = 0 := by
  rw [edgeCost_def]; exact Finset.sum_eq_zero fun e he ↦ by simp at he

/-- `edgeCost` is independent of the `DecidableRel G.Adj` instance. -/
theorem edgeCost_congr_decidable {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) (c : Sym2 V → ℝ) :
    @edgeCost V _ G d₁ c = @edgeCost V _ G d₂ c := by
  simp only [edgeCost]; exact congrArg (fun s ↦ ∑ e ∈ s, c e) (Finset.coe_injective (by simp))

/-- Total edge cost is nonnegative when every edge cost is nonnegative. -/
theorem edgeCost_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : 0 ≤ edgeCost G c := Finset.sum_nonneg fun e _ ↦ hc e

/-- Monotonicity of `edgeCost` with respect to subgraph inclusion under nonnegative edge costs. -/
theorem edgeCost_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hHG : H ≤ G) (hc : ∀ e, 0 ≤ c e) : edgeCost H c ≤ edgeCost G c :=
  Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hHG) fun _ _ _ ↦ hc _

/-- Every graph's edge cost is bounded above by the complete graph's edge cost. -/
theorem edgeCost_le_top [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) : edgeCost G c ≤ edgeCost (⊤ : SimpleGraph V) c :=
  edgeCost_mono le_top hc

/-- Pulling back `edgeCost` along an embedding `f : V ↪ W`. -/
theorem edgeCost_map [Fintype W] (f : V ↪ W) (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.map f).Adj] (c : Sym2 W → ℝ) :
    edgeCost (G.map f) c = edgeCost G (fun e ↦ c (Sym2.map f e)) := by
  classical
  have hmap : (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
    apply Finset.coe_injective; push_cast; exact G.edgeSet_map f
  rw [edgeCost_def, edgeCost_def, hmap, Finset.sum_map]; simp [Function.Embedding.sym2Map_apply]

/-- Deleting an edge `e ∈ G.edgeFinset` subtracts `c e` from `edgeCost G c`. -/
theorem edgeCost_deleteEdges_singleton {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V}
    [DecidableRel (G.deleteEdges {e}).Adj] (he : e ∈ G.edgeFinset) (c : Sym2 V → ℝ) :
    edgeCost (G.deleteEdges {e}) c = edgeCost G c - c e := by
  classical
  have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext x; simp [SimpleGraph.mem_edgeFinset, and_comm]
  rw [edgeCost_def, edgeCost_def, heq, Finset.sum_erase_eq_sub he]

end EdgeCost

/-! ### 2. Extremal Spanning Tree Cost on the Largest Component -/

section ExtremalCost

/-- Number of vertices in a connected component `C` of `G`. -/
def componentCard {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : ℕ :=
  Nat.card C.supp

/-- Definitional unfolding of `componentCard`. -/
theorem componentCard_def {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    componentCard G C = Nat.card C.supp := by rfl

/-- `componentCard` agrees with `Fintype.card C.supp`. -/
theorem componentCard_eq_fintype_card {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype C.supp] : componentCard G C = Fintype.card C.supp :=
  Nat.card_eq_fintype_card

variable {V : Type*} [Fintype V]

/-- Maximum number of vertices among all connected components of `G` (`0` if empty). -/
def maxComponentCard (G : SimpleGraph V) : ℕ :=
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  Finset.univ.sup (componentCard G)

/-- `maxComponentCard` as a `Finset.sup` over `G.ConnectedComponent`. -/
theorem maxComponentCard_def (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    maxComponentCard G = Finset.univ.sup (componentCard G) := by
  unfold maxComponentCard; convert rfl

/-- Every connected component has cardinality at most `maxComponentCard G`. -/
theorem componentCard_le_maxComponentCard (G : SimpleGraph V) (C : G.ConnectedComponent) :
    componentCard G C ≤ maxComponentCard G := by
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [maxComponentCard_def]; exact Finset.le_sup (Finset.mem_univ C)

/-- When `V` is nonempty, `G` has a connected component attaining `maxComponentCard G`. -/
theorem exists_componentCard_eq_maxComponentCard [Nonempty V] (G : SimpleGraph V) :
    ∃ C : G.ConnectedComponent, componentCard G C = maxComponentCard G := by
  have : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [maxComponentCard_def]
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (componentCard G)
  exact ⟨C, hC.symm⟩

/-- Total cost of a spanning tree `T` on component `C` under edge cost `c`. -/
def compTreeCost {G : SimpleGraph V} (C : G.ConnectedComponent)
    (T : SimpleGraph C.supp) (c : Sym2 V → ℝ) : ℝ :=
  have : Fintype C.supp := Fintype.ofFinite C.supp
  have : DecidableRel T.Adj := Classical.decRel T.Adj
  edgeCost T (fun e ↦ c (Sym2.map Subtype.val e))

/-- Explicit sum formula for `compTreeCost`. -/
theorem compTreeCost_eq {G : SimpleGraph V} (C : G.ConnectedComponent)
    (T : SimpleGraph C.supp) (c : Sym2 V → ℝ) [Fintype C.supp] [DecidableRel T.Adj] :
    compTreeCost C T c = ∑ e ∈ T.edgeFinset, c (Sym2.map Subtype.val e) := by
  unfold compTreeCost edgeCost
  exact congrArg (fun s ↦ ∑ e ∈ s, c (Sym2.map Subtype.val e)) (Finset.coe_injective (by simp))

/-- Set of costs of spanning trees of largest connected components of `G`. -/
def largestCompTreeCosts (G : SimpleGraph V) (c : Sym2 V → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
      componentCard G C = maxComponentCard G ∧ T ≤ G.induce C.supp ∧ T.IsTree ∧
      r = compTreeCost C T c }

/-- Membership characterization for `largestCompTreeCosts`. -/
theorem mem_largestCompTreeCosts_iff {G : SimpleGraph V} {c : Sym2 V → ℝ} {r : ℝ} :
    r ∈ largestCompTreeCosts G c ↔
      ∃ (C : G.ConnectedComponent) (T : SimpleGraph C.supp),
        componentCard G C = maxComponentCard G ∧ T ≤ G.induce C.supp ∧ T.IsTree ∧
        ∀ [Fintype C.supp] [DecidableRel T.Adj],
          r = ∑ e ∈ T.edgeFinset, c (Sym2.map Subtype.val e) := by
  refine ⟨fun ⟨C, T, hcard, hle, hT, hr⟩ ↦
    ⟨C, T, hcard, hle, hT, fun {hF dT} ↦ hr ▸ @compTreeCost_eq V _ G C T c hF dT⟩, ?_⟩
  rintro ⟨C, T, hcard, hle, hT, hr⟩
  have hF : Fintype C.supp := Fintype.ofFinite C.supp
  have dT : DecidableRel T.Adj := Classical.decRel T.Adj
  exact ⟨C, T, hcard, hle, hT, by rw [compTreeCost_eq]; exact @hr hF dT⟩

/-- Maximum spanning tree cost over the largest connected components of `G` (`0` if empty). -/
def maxSpanningTreeCost (G : SimpleGraph V) (c : Sym2 V → ℝ) : ℝ :=
  sSup (largestCompTreeCosts G c)

/-- Minimum spanning tree cost over the largest connected components of `G` (`0` if empty). -/
def minSpanningTreeCost (G : SimpleGraph V) (c : Sym2 V → ℝ) : ℝ :=
  sInf (largestCompTreeCosts G c)

/-- Definitional unfolding of `maxSpanningTreeCost`. -/
theorem maxSpanningTreeCost_def (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    maxSpanningTreeCost G c = sSup (largestCompTreeCosts G c) := by rfl

/-- Definitional unfolding of `minSpanningTreeCost`. -/
theorem minSpanningTreeCost_def (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    minSpanningTreeCost G c = sInf (largestCompTreeCosts G c) := by rfl

private instance instFiniteSimpleGraph (α : Type*) [Finite α] : Finite (SimpleGraph α) :=
  Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective

private def validCompTrees (G : SimpleGraph V) :
    Set (Σ C : G.ConnectedComponent, SimpleGraph C.supp) :=
  { p | componentCard G p.1 = maxComponentCard G ∧ p.2 ≤ G.induce p.1.supp ∧ p.2.IsTree }

private theorem largestCompTreeCosts_eq_image (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    largestCompTreeCosts G c =
      (fun p : Σ C : G.ConnectedComponent, SimpleGraph C.supp ↦ compTreeCost p.1 p.2 c) ''
        validCompTrees G := by
  ext r; simp only [largestCompTreeCosts, validCompTrees, Set.mem_image, Set.mem_ofPred_eq,
    Sigma.exists]
  exact ⟨fun ⟨C, T, h1, h2, h3, h4⟩ ↦ ⟨C, T, ⟨h1, h2, h3⟩, h4.symm⟩,
    fun ⟨C, T, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨C, T, h1, h2, h3, h4.symm⟩⟩

/-- `largestCompTreeCosts G c` is always finite. -/
theorem largestCompTreeCosts_finite (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    (largestCompTreeCosts G c).Finite :=
  (largestCompTreeCosts_eq_image G c) ▸ Set.Finite.image _ (Set.toFinite _)

/-- When `V` is nonempty, `largestCompTreeCosts G c` is nonempty. -/
theorem largestCompTreeCosts_nonempty [Nonempty V] (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    (largestCompTreeCosts G c).Nonempty := by
  obtain ⟨C, hC⟩ := exists_componentCard_eq_maxComponentCard G
  obtain ⟨T, hTG, hT⟩ := C.connected_toSimpleGraph.exists_isTree_le
  exact ⟨compTreeCost C T c, C, T, hC, hTG, hT, rfl⟩

/-- When `V` is empty, `largestCompTreeCosts G c` is empty. -/
theorem largestCompTreeCosts_eq_empty_of_isEmpty [IsEmpty V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) : largestCompTreeCosts G c = ∅ := by
  ext r; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨C, -⟩
  exact IsEmpty.elim' inferInstance C

/-- `maxSpanningTreeCost G c` belongs to `largestCompTreeCosts G c` when `V` is nonempty. -/
theorem maxSpanningTreeCost_mem_largestCompTreeCosts [Nonempty V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) : maxSpanningTreeCost G c ∈ largestCompTreeCosts G c :=
  (largestCompTreeCosts_nonempty G c).csSup_mem (largestCompTreeCosts_finite G c)

/-- `minSpanningTreeCost G c` belongs to `largestCompTreeCosts G c` when `V` is nonempty. -/
theorem minSpanningTreeCost_mem_largestCompTreeCosts [Nonempty V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) : minSpanningTreeCost G c ∈ largestCompTreeCosts G c :=
  (largestCompTreeCosts_nonempty G c).csInf_mem (largestCompTreeCosts_finite G c)

private theorem nonneg_of_mem_largestCompTreeCosts {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {r : ℝ} (hr : r ∈ largestCompTreeCosts G c) : 0 ≤ r := by
  classical
  obtain ⟨_, _, _, _, _, hsum⟩ := mem_largestCompTreeCosts_iff.mp hr
  rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ hc _

/-- `minSpanningTreeCost G c` is nonnegative for nonnegative edge costs. -/
theorem minSpanningTreeCost_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : 0 ≤ minSpanningTreeCost G c := by
  by_cases hV : IsEmpty V
  · simp [minSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    exact nonneg_of_mem_largestCompTreeCosts hc (minSpanningTreeCost_mem_largestCompTreeCosts G c)

/-- `maxSpanningTreeCost G c` is nonnegative for nonnegative edge costs. -/
theorem maxSpanningTreeCost_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : 0 ≤ maxSpanningTreeCost G c := by
  by_cases hV : IsEmpty V
  · simp [maxSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    exact nonneg_of_mem_largestCompTreeCosts hc (maxSpanningTreeCost_mem_largestCompTreeCosts G c)

/-- `minSpanningTreeCost G c` never exceeds `maxSpanningTreeCost G c`. -/
theorem minSpanningTreeCost_le_maxSpanningTreeCost (G : SimpleGraph V) (c : Sym2 V → ℝ) :
    minSpanningTreeCost G c ≤ maxSpanningTreeCost G c := by
  by_cases hV : IsEmpty V
  · simp [minSpanningTreeCost_def, maxSpanningTreeCost_def,
      largestCompTreeCosts_eq_empty_of_isEmpty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hfin := largestCompTreeCosts_finite G c
    exact csInf_le_csSup (largestCompTreeCosts_nonempty G c) hfin.bddBelow hfin.bddAbove

/-- Every spanning tree cost of the largest component is at most `edgeCost G c`. -/
theorem maxSpanningTreeCost_le_edgeCost (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : maxSpanningTreeCost G c ≤ edgeCost G c := by
  by_cases hV : IsEmpty V
  · simp only [maxSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty, Real.sSup_empty]
    exact edgeCost_nonneg hc
  · have : Nonempty V := not_isEmpty_iff.mp hV
    refine csSup_le (largestCompTreeCosts_nonempty G c) fun r hr ↦ ?_
    obtain ⟨C, T, _, hle, _, hsum⟩ := mem_largestCompTreeCosts_iff.mp hr
    classical
    rw [hsum]
    have hmap : T.edgeFinset.map (Function.Embedding.subtype (· ∈ C.supp)).sym2Map ⊆
        G.edgeFinset := fun e he ↦ by
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he; rcases e' with ⟨u, v⟩
      exact SimpleGraph.mem_edgeFinset.mpr (hle (SimpleGraph.mem_edgeFinset.mp he'))
    calc
      ∑ e ∈ T.edgeFinset, c (Sym2.map Subtype.val e)
        = ∑ e ∈ T.edgeFinset.map (Function.Embedding.subtype (· ∈ C.supp)).sym2Map, c e := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ e ∈ G.edgeFinset, c e := Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ hc _
      _ = edgeCost G c := (edgeCost_def G c).symm

/-- The minimum spanning tree cost of the largest component is at most `edgeCost G c`. -/
theorem minSpanningTreeCost_le_edgeCost (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : minSpanningTreeCost G c ≤ edgeCost G c :=
  (minSpanningTreeCost_le_maxSpanningTreeCost G c).trans (maxSpanningTreeCost_le_edgeCost G hc)

omit [Fintype V] in
private theorem supp_eq_univ_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (C : G.ConnectedComponent) : C.supp = Set.univ := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  ext w; simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff] at hv ⊢
  exact (ConnectedComponent.sound (hG.preconnected w v)).trans hv

/-- When `G` is connected, `largestCompTreeCosts G c` is the set of spanning tree costs of `G`. -/
theorem mem_largestCompTreeCosts_iff_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {c : Sym2 V → ℝ} {r : ℝ} :
    r ∈ largestCompTreeCosts G c ↔
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ [DecidableRel T.Adj], r = edgeCost T c := by
  classical
  constructor
  · intro hr
    obtain ⟨C, T, _, hle, hT, hsum⟩ := mem_largestCompTreeCosts_iff.mp hr
    let f : C.supp ≃ V := ⟨Subtype.val, fun v ↦ ⟨v, (supp_eq_univ_of_connected hG C).symm ▸
      Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨T.map f.toEmbedding, fun u v huv ↦ ?_, (SimpleGraph.Iso.map f T).isTree_iff.mp hT,
      fun {d} ↦ ?_⟩
    · obtain ⟨u', v', hu'v', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv; exact hle hu'v'
    · rw [hsum, edgeCost_congr_decidable d _, edgeCost_map f.toEmbedding T c, edgeCost_def]; rfl
  · rintro ⟨T, hTG, hT, hr⟩
    have : Nonempty V := hG.nonempty
    obtain ⟨C, hC⟩ := exists_componentCard_eq_maxComponentCard G
    let f : V ≃ C.supp := ⟨fun v ↦ ⟨v, (supp_eq_univ_of_connected hG C).symm ▸ Set.mem_univ v⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let T' : SimpleGraph C.supp := T.map f.toEmbedding
    refine mem_largestCompTreeCosts_iff.mpr
      ⟨C, T', hC, fun u v huv ↦ ?_, (SimpleGraph.Iso.map f T).isTree_iff.mp hT, fun {_ _} ↦ ?_⟩
    · obtain ⟨u', v', hu'v', hu', hv'⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
      change G.Adj u.1 v.1
      rw [congrArg Subtype.val hu'.symm, congrArg Subtype.val hv'.symm]; exact hTG hu'v'
    · rw [hr]
      have hmap : ∑ e ∈ T'.edgeFinset, c (Sym2.map Subtype.val e) =
          edgeCost T (fun e ↦ c (Sym2.map Subtype.val (Sym2.map f.toEmbedding e))) := by
        simpa [T', edgeCost_def] using
          edgeCost_map f.toEmbedding T (fun e ↦ c (Sym2.map Subtype.val e))
      rw [hmap, edgeCost_def, edgeCost_def]; simp [Sym2.map_map, f]

/-- Any spanning tree of a connected graph `G` has cost at most `maxSpanningTreeCost G c`. -/
theorem edgeCost_le_maxSpanningTreeCost_of_isTree {G T : SimpleGraph V} (hG : G.Connected)
    [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) (c : Sym2 V → ℝ) :
    edgeCost T c ≤ maxSpanningTreeCost G c := by
  have : Nonempty V := hG.nonempty
  exact le_csSup (largestCompTreeCosts_finite G c).bddAbove
    ((mem_largestCompTreeCosts_iff_of_connected hG).mpr
      ⟨T, hTG, hT, fun {d} ↦ edgeCost_congr_decidable _ d c⟩)

/-- Any spanning tree of a connected graph `G` has cost at least `minSpanningTreeCost G c`. -/
theorem minSpanningTreeCost_le_edgeCost_of_isTree {G T : SimpleGraph V} (hG : G.Connected)
    [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree) (c : Sym2 V → ℝ) :
    minSpanningTreeCost G c ≤ edgeCost T c := by
  have : Nonempty V := hG.nonempty
  exact csInf_le (largestCompTreeCosts_finite G c).bddBelow
    ((mem_largestCompTreeCosts_iff_of_connected hG).mpr
      ⟨T, hTG, hT, fun {d} ↦ edgeCost_congr_decidable _ d c⟩)

/-- Every connected finite graph admits a spanning tree attaining `maxSpanningTreeCost G c`. -/
theorem exists_isTree_edgeCost_eq_maxSpanningTreeCost {G : SimpleGraph V} (hG : G.Connected)
    (c : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ [DecidableRel T.Adj],
      edgeCost T c = maxSpanningTreeCost G c := by
  have : Nonempty V := hG.nonempty
  obtain ⟨T, hTG, hT, hcost⟩ := (mem_largestCompTreeCosts_iff_of_connected hG).mp
    (maxSpanningTreeCost_mem_largestCompTreeCosts G c)
  exact ⟨T, hTG, hT, fun {_} ↦ hcost.symm⟩

/-- Every connected finite graph admits a spanning tree attaining `minSpanningTreeCost G c`. -/
theorem exists_isTree_edgeCost_eq_minSpanningTreeCost {G : SimpleGraph V} (hG : G.Connected)
    (c : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ [DecidableRel T.Adj],
      edgeCost T c = minSpanningTreeCost G c := by
  have : Nonempty V := hG.nonempty
  obtain ⟨T, hTG, hT, hcost⟩ := (mem_largestCompTreeCosts_iff_of_connected hG).mp
    (minSpanningTreeCost_mem_largestCompTreeCosts G c)
  exact ⟨T, hTG, hT, fun {_} ↦ hcost.symm⟩

end ExtremalCost

/-! ### 3. Permutation Symmetry, Continuity, and Measurability -/

section SymmetryAndMeasurability
variable {V : Type*} [Fintype V]

private theorem largestCompTreeCosts_map_perm_subset (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (σ : Equiv.Perm V) :
    largestCompTreeCosts G c ⊆
      largestCompTreeCosts (G.map σ.toEmbedding) (fun e ↦ c (Sym2.map σ.symm e)) := by
  classical
  rintro r ⟨C, T, hC, hTG, hT, rfl⟩
  let φ : G ≃g G.map σ.toEmbedding := SimpleGraph.Iso.map σ G
  let C' : (G.map σ.toEmbedding).ConnectedComponent := φ.connectedComponentEquiv C
  let eC : C.supp ≃ C'.supp := ConnectedComponent.isoEquivSupp φ C
  have hcard_eq : ∀ D : G.ConnectedComponent,
      componentCard (G.map σ.toEmbedding) (φ.connectedComponentEquiv D) = componentCard G D := by
    intro D; rw [componentCard_eq_fintype_card, componentCard_eq_fintype_card]
    exact (Fintype.card_congr (ConnectedComponent.isoEquivSupp φ D)).symm
  have hmax : maxComponentCard (G.map σ.toEmbedding) = maxComponentCard G := by
    have : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have : Fintype (G.map σ.toEmbedding).ConnectedComponent := Fintype.ofFinite _
    refine le_antisymm ?_ ?_ <;> rw [maxComponentCard_def, Finset.sup_le_iff]
    · intro D' _; rw [← φ.connectedComponentEquiv.apply_symm_apply D', hcard_eq]
      exact componentCard_le_maxComponentCard G _
    · intro D _; rw [← hcard_eq D]; exact componentCard_le_maxComponentCard _ _
  refine ⟨C', T.map eC.toEmbedding, by rw [hcard_eq, hC, hmax],
    fun u' v' huv' ↦ ?_, (SimpleGraph.Iso.map eC T).isTree_iff.mp hT, ?_⟩
  · obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv'
    exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨u.1, v.1, hTG huv, rfl, rfl⟩
  · rw [compTreeCost_eq, compTreeCost_eq]
    have hmap :=
      edgeCost_map eC.toEmbedding T (fun e ↦ c (Sym2.map σ.symm (Sym2.map Subtype.val e)))
    rw [edgeCost_def, edgeCost_def] at hmap; rw [hmap]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨u, v⟩
    have h1 : (eC u).1 = σ u.1 := rfl
    have h2 : (eC v).1 = σ v.1 := rfl
    simp only [Sym2.map_mk, Equiv.toEmbedding_apply, h1, h2, Equiv.symm_apply_apply]

/-- Permutation invariance of `largestCompTreeCosts`. -/
theorem largestCompTreeCosts_map_perm (G : SimpleGraph V) (c : Sym2 V → ℝ) (σ : Equiv.Perm V) :
    largestCompTreeCosts (G.map σ.toEmbedding) (fun e ↦ c (Sym2.map σ.symm e)) =
      largestCompTreeCosts G c := by
  refine le_antisymm ?_ (largestCompTreeCosts_map_perm_subset G c σ)
  have hsub := largestCompTreeCosts_map_perm_subset (G.map σ.toEmbedding)
    (fun e ↦ c (Sym2.map σ.symm e)) σ.symm
  have hG : (G.map σ.toEmbedding).map σ.symm.toEmbedding = G := by
    rw [SimpleGraph.map_map]; ext u v; simp
  have hc : (fun e : Sym2 V ↦ c (Sym2.map σ.symm (Sym2.map σ.symm.symm e))) = c := by
    ext e; simp [Sym2.map_map]
  rwa [hG, hc] at hsub

/-- Permutation invariance of `maxSpanningTreeCost`. -/
theorem maxSpanningTreeCost_map_perm (G : SimpleGraph V) (c : Sym2 V → ℝ) (σ : Equiv.Perm V) :
    maxSpanningTreeCost (G.map σ.toEmbedding) (fun e ↦ c (Sym2.map σ.symm e)) =
      maxSpanningTreeCost G c := by
  simp only [maxSpanningTreeCost_def, largestCompTreeCosts_map_perm]

/-- Permutation invariance of `minSpanningTreeCost`. -/
theorem minSpanningTreeCost_map_perm (G : SimpleGraph V) (c : Sym2 V → ℝ) (σ : Equiv.Perm V) :
    minSpanningTreeCost (G.map σ.toEmbedding) (fun e ↦ c (Sym2.map σ.symm e)) =
      minSpanningTreeCost G c := by
  simp only [minSpanningTreeCost_def, largestCompTreeCosts_map_perm]

private theorem continuous_compTreeCost {G : SimpleGraph V} (C : G.ConnectedComponent)
    (T : SimpleGraph C.supp) : Continuous (fun c : Sym2 V → ℝ ↦ compTreeCost C T c) := by
  have : Fintype C.supp := Fintype.ofFinite C.supp
  have : DecidableRel T.Adj := Classical.decRel T.Adj
  simp_rw [compTreeCost_eq]
  exact continuous_finsetSum _ fun e _ ↦ continuous_apply (Sym2.map Subtype.val e)

/-- Continuity of `maxSpanningTreeCost G` as a function of the edge cost vector `c`. -/
theorem continuous_maxSpanningTreeCost (G : SimpleGraph V) :
    Continuous (maxSpanningTreeCost G) := by
  by_cases hV : IsEmpty V
  · exact (by ext c; simp [maxSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty] :
      maxSpanningTreeCost G = 0) ▸ continuous_const
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hfin : (validCompTrees G).Finite := Set.toFinite _
    have hne : hfin.toFinset.Nonempty := by
      obtain ⟨_, C, T, h1, h2, h3, _⟩ := largestCompTreeCosts_nonempty G 0
      exact ⟨⟨C, T⟩, hfin.mem_toFinset.mpr ⟨h1, h2, h3⟩⟩
    have heq : maxSpanningTreeCost G =
        fun c ↦ hfin.toFinset.sup' hne fun p ↦ compTreeCost p.1 p.2 c := by
      ext c; rw [maxSpanningTreeCost_def, largestCompTreeCosts_eq_image, Finset.sup'_eq_csSup_image]
      congr 1; ext r; simp
    exact heq ▸ Continuous.finset_sup'_apply hne fun p _ ↦ continuous_compTreeCost p.1 p.2

/-- Continuity of `minSpanningTreeCost G` as a function of the edge cost vector `c`. -/
theorem continuous_minSpanningTreeCost (G : SimpleGraph V) :
    Continuous (minSpanningTreeCost G) := by
  by_cases hV : IsEmpty V
  · exact (by ext c; simp [minSpanningTreeCost_def, largestCompTreeCosts_eq_empty_of_isEmpty] :
      minSpanningTreeCost G = 0) ▸ continuous_const
  · have : Nonempty V := not_isEmpty_iff.mp hV
    have hfin : (validCompTrees G).Finite := Set.toFinite _
    have hne : hfin.toFinset.Nonempty := by
      obtain ⟨_, C, T, h1, h2, h3, _⟩ := largestCompTreeCosts_nonempty G 0
      exact ⟨⟨C, T⟩, hfin.mem_toFinset.mpr ⟨h1, h2, h3⟩⟩
    have heq : minSpanningTreeCost G =
        fun c ↦ hfin.toFinset.inf' hne fun p ↦ compTreeCost p.1 p.2 c := by
      ext c; rw [minSpanningTreeCost_def, largestCompTreeCosts_eq_image, Finset.inf'_eq_csInf_image]
      congr 1; ext r; simp
    exact heq ▸ Continuous.finset_inf'_apply hne fun p _ ↦ continuous_compTreeCost p.1 p.2

/-- Measurability of `maxSpanningTreeCost G` as a function of `c : Sym2 V → ℝ`. -/
theorem measurable_maxSpanningTreeCost (G : SimpleGraph V) :
    Measurable (maxSpanningTreeCost G) := (continuous_maxSpanningTreeCost G).measurable

/-- Measurability of `minSpanningTreeCost G` as a function of `c : Sym2 V → ℝ`. -/
theorem measurable_minSpanningTreeCost (G : SimpleGraph V) :
    Measurable (minSpanningTreeCost G) := (continuous_minSpanningTreeCost G).measurable

end SymmetryAndMeasurability

section RandomMeasurability

/-- Singletons in `SimpleGraph V` are measurable when `V` is finite. -/
theorem measurableSet_singleton_simpleGraph {V : Type*} [Finite V] (G₀ : SimpleGraph V) :
    MeasurableSet ({G₀} : Set (SimpleGraph V)) := by
  have heq : ({G₀} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V, {G : SimpleGraph V | G.Adj u v ↔ G₀.Adj u v} := by
    ext G; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h u v ↦ h ▸ Iff.rfl, fun h ↦ by ext u v; exact h u v⟩
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hadj : Measurable (fun G : SimpleGraph V ↦ G.Adj u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
  by_cases h0 : G₀.Adj u v
  · simpa [h0] using hadj (MeasurableSet.of_discrete (s := {True}))
  · simpa [h0] using hadj (MeasurableSet.of_discrete (s := {False}))

/-- Any `SimpleGraph V`-valued map with measurable singleton preimages is `Measurable`. -/
theorem measurable_simpleGraph_of_measurableSet_eq {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    {G : Ω → SimpleGraph V} (hG : ∀ G₀ : SimpleGraph V, MeasurableSet {ω | G ω = G₀}) :
    Measurable G := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v; refine measurable_to_prop ?_
  have hunion : (fun ω ↦ (G ω).Adj u v) ⁻¹' {True} =
      ⋃ G₀ ∈ {H : SimpleGraph V | H.Adj u v}, {ω | G ω = G₀} := by ext ω; simp [Set.mem_ofPred_eq]
  exact hunion ▸ MeasurableSet.biUnion (Set.to_countable _) fun G₀ _ ↦ hG G₀

private theorem measurable_graphCost_comp {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    {f : SimpleGraph V → (Sym2 V → ℝ) → ℝ} (hf : ∀ G₀, Measurable (f G₀))
    {G : Ω → SimpleGraph V} {c : Ω → Sym2 V → ℝ}
    (hG : Measurable G) (hc : ∀ e, Measurable fun ω ↦ c ω e) :
    Measurable fun ω ↦ f (G ω) (c ω) := by
  classical
  have hc' : Measurable c := measurable_pi_iff.mpr hc
  have : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  have heq : (fun ω ↦ f (G ω) (c ω)) =
      fun ω ↦ ∑ G₀ : SimpleGraph V, if G ω = G₀ then f G₀ (c ω) else 0 := by
    ext ω; exact (Fintype.sum_ite_eq (G ω) fun G₀ ↦ f G₀ (c ω)).symm
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun G₀ _ ↦
    Measurable.ite (hG (measurableSet_singleton_simpleGraph G₀)) ((hf G₀).comp hc') measurable_const

/-- Measurability of `ω ↦ maxSpanningTreeCost (G ω) (c ω)` for random finite graphs and edge costs.
-/
theorem measurable_maxSpanningTreeCost_comp {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : Ω → SimpleGraph V} {c : Ω → Sym2 V → ℝ}
    (hG : Measurable G) (hc : ∀ e, Measurable fun ω ↦ c ω e) :
    Measurable fun ω ↦ maxSpanningTreeCost (G ω) (c ω) :=
  measurable_graphCost_comp measurable_maxSpanningTreeCost hG hc

/-- Measurability of `ω ↦ minSpanningTreeCost (G ω) (c ω)` for random finite graphs and edge costs.
-/
theorem measurable_minSpanningTreeCost_comp {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : Ω → SimpleGraph V} {c : Ω → Sym2 V → ℝ}
    (hG : Measurable G) (hc : ∀ e, Measurable fun ω ↦ c ω e) :
    Measurable fun ω ↦ minSpanningTreeCost (G ω) (c ω) :=
  measurable_graphCost_comp measurable_minSpanningTreeCost hG hc

end RandomMeasurability

/-! ### 4. Matchings and Greedy Matching Lower Bound -/

section Matchings

/-- A finite set `M` of unordered pairs is a matching in `G` if every element of `M` is an edge
of `G` and distinct edges in `M` are vertex-disjoint. -/
def IsMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ (M : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂)

/-- Definitional unfolding of `IsMatching`. -/
theorem isMatching_def {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatching G M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧ (M : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ ∀ v, v ∈ e₁ → v ∉ e₂) :=
  Iff.rfl

/-- Every matching in `G` spans an acyclic subgraph of `G` with `edgeFinset = M`. -/
theorem isAcyclic_fromEdgeSet_of_isMatching {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).IsAcyclic ∧
      SimpleGraph.fromEdgeSet (M : Set (Sym2 V)) ≤ G ∧
      ∀ [Fintype (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).edgeSet],
        (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).edgeFinset = M := by
  have hle : SimpleGraph.fromEdgeSet (M : Set (Sym2 V)) ≤ G := by
    rw [SimpleGraph.fromEdgeSet_le]; exact fun e he ↦ hM.1 e he.1
  have hsub : ∀ v : V,
      ((SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).neighborSet v).Subsingleton := by
    intro v w₁ hw₁ w₂ hw₂
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj] at hw₁ hw₂
    by_cases heq : s(v, w₁) = s(v, w₂)
    · rw [Sym2.eq_iff] at heq; exact heq.elim (fun h ↦ h.2) (fun h ↦ (hw₁.2 h.2.symm).elim)
    · exact ((hM.2 hw₁.1 hw₂.1 heq) v (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)).elim
  have hacyc : (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).IsAcyclic := fun v c hc ↦
    hc.snd_ne_penultimate (hsub v (c.adj_snd hc.not_nil) (c.adj_penultimate hc.not_nil).symm)
  refine ⟨hacyc, hle, fun {_} ↦ Finset.coe_injective ?_⟩
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
  exact Set.disjoint_left.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hM.1 e he)

/-- In a connected graph with nonnegative edge costs, any matching's edge cost sum is bounded above
by `maxSpanningTreeCost G c`. -/
theorem sum_le_maxSpanningTreeCost_of_isMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {M : Finset (Sym2 V)} (hM : IsMatching G M) {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) : ∑ e ∈ M, c e ≤ maxSpanningTreeCost G c := by
  classical
  obtain ⟨hacyc, hle, hfin⟩ := isAcyclic_fromEdgeSet_of_isMatching hM
  obtain ⟨T, hFT, hTG, hT⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hle hacyc
  have hMT : M ⊆ T.edgeFinset := by rw [← hfin]; exact SimpleGraph.edgeFinset_mono hFT
  exact (Finset.sum_le_sum_of_subset_of_nonneg hMT fun _ _ _ ↦ hc _).trans
    ((edgeCost_def T c).symm ▸ edgeCost_le_maxSpanningTreeCost_of_isTree hG hTG hT c)

/-- **Greedy maximal matching lower bound**: if `2 * k ≤ Fintype.card V` and every vertex subset of
size `2 * k` has degree sum strictly less than `H.edgeFinset.card`, then `H` has a matching of size
at least `k`. -/
theorem exists_isMatching_card_ge_of_degree_sum_lt {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hdeg : ∀ S : Finset V, S.card = 2 * k → ∑ v ∈ S, H.degree v < H.edgeFinset.card) :
    ∃ M : Finset (Sym2 V), IsMatching H M ∧ k ≤ M.card := by
  classical
  let matchings : Finset (Finset (Sym2 V)) := H.edgeFinset.powerset.filter (IsMatching H)
  have hmem0 : (∅ : Finset (Sym2 V)) ∈ matchings := by
    simp only [matchings, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      isMatching_def, Finset.coe_empty]
    exact ⟨fun _ h ↦ by simp at h, Set.pairwise_empty _⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hmem0⟩
  dsimp only [matchings] at hM_mem
  have hM_sub : M ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM : IsMatching H M := (Finset.mem_filter.mp hM_mem).2
  let VM : Finset V := M.biUnion Sym2.toFinset
  have hVM_card : VM.card = 2 * M.card := by
    have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := fun e₁ he₁ e₂ he₂ hne ↦
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hM.2 he₁ he₂ hne v (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ e ∈ M, e.toFinset.card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he ↦
        Sym2.card_toFinset_of_not_isDiag e (H.not_isDiag_of_mem_edgeSet (hM.1 e he))
      _ = 2 * M.card := by simp [mul_comm]
  by_contra! hlt
  have hMk : M.card < k := hlt M hM
  have hVM_le : VM.card ≤ 2 * k := by rw [hVM_card]; omega
  have hinter : ∀ e ∈ H.edgeFinset, ∃ v ∈ VM, v ∈ e := fun e he ↦ by
    by_contra! hno
    have heM : e ∉ M := fun hem ↦ by
      rcases e with ⟨u, v⟩
      exact hno u (Finset.mem_biUnion.mpr ⟨s(u, v), hem, Sym2.mem_toFinset.mpr
        (Sym2.mem_mk_left u v)⟩) (Sym2.mem_mk_left u v)
    have hM' : IsMatching H (insert e M) := by
      refine ⟨fun e' he' ↦ (Finset.mem_insert.mp he').elim
        (fun h ↦ h ▸ SimpleGraph.mem_edgeFinset.mp he) (hM.1 e'), ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hM.2, fun e' he' _ ↦ ⟨fun v hv hv' ↦ hno v ?_ hv, fun v hv' hv ↦ hno v ?_ hv⟩⟩ <;>
        exact Finset.mem_biUnion.mpr ⟨e', he', Sym2.mem_toFinset.mpr hv'⟩
    have hcard := hM_max (insert e M) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨he, hM_sub⟩), hM'⟩)
    rw [Finset.card_insert_of_notMem heM] at hcard; omega
  have hcover : H.edgeFinset ⊆ VM.biUnion (fun v ↦ H.incidenceFinset v) := fun e he ↦ by
    obtain ⟨v, hvVM, hve⟩ := hinter e he
    exact Finset.mem_biUnion.mpr ⟨v, hvVM, SimpleGraph.mem_incidenceFinset.mpr
      ⟨SimpleGraph.mem_edgeFinset.mp he, hve⟩⟩
  obtain ⟨S, hVMS, -, hS_card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ VM) hVM_le (by simpa using h2k)
  have hle : H.edgeFinset.card ≤ ∑ v ∈ S, H.degree v :=
    ((Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans_eq
      (by simp [SimpleGraph.card_incidenceFinset_eq_degree]))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hVMS fun _ _ _ ↦ Nat.zero_le _)
  exact (hdeg S hS_card).not_ge hle

end Matchings

/-! ### 5. Edge and Vertex Deletion Surgery -/

section Surgery
variable {V : Type*} [Fintype V]

private theorem exists_isTree_between_sup {α : Type*} [Fintype α] [DecidableEq α]
    {A H G : SimpleGraph α} [DecidableRel A.Adj] [DecidableRel H.Adj]
    (hAG : A ≤ G) (hA : A.IsAcyclic) (hHG : H ≤ G) (hH : H.Connected) :
    ∃ T : SimpleGraph α, A ≤ T ∧ T ≤ G ∧ T.IsTree ∧
      ∀ [DecidableRel T.Adj],
        A.edgeFinset ⊆ T.edgeFinset ∧ T.edgeFinset \ A.edgeFinset ⊆ H.edgeFinset := by
  let F := A ⊔ H
  have hFc : F.Connected := hH.mono le_sup_right
  obtain ⟨T, hAT, hTF, hT⟩ := hFc.exists_isTree_le_of_le_of_isAcyclic le_sup_left hA
  refine ⟨T, hAT, hTF.trans (sup_le hAG hHG), hT, fun {_} ↦
    ⟨SimpleGraph.edgeFinset_mono hAT, fun e he ↦ ?_⟩⟩
  have heq : F.edgeFinset = A.edgeFinset ∪ H.edgeFinset := by
    apply Finset.coe_injective; push_cast; exact SimpleGraph.edgeSet_sup A H
  exact (Finset.mem_union.mp ((heq ▸ SimpleGraph.edgeFinset_mono hTF)
    (Finset.sdiff_subset he))).resolve_left (Finset.mem_sdiff.mp he).2

/-- Deleting an edge while preserving connectivity cannot increase `maxSpanningTreeCost`. -/
theorem maxSpanningTreeCost_deleteEdges_le {G : SimpleGraph V} {e : Sym2 V}
    (hGe : (G.deleteEdges {e}).Connected) (c : Sym2 V → ℝ) :
    maxSpanningTreeCost (G.deleteEdges {e}) c ≤ maxSpanningTreeCost G c := by
  obtain ⟨T, hTGe, hT, hcost⟩ := exists_isTree_edgeCost_eq_maxSpanningTreeCost hGe c
  classical
  exact hcost ▸ edgeCost_le_maxSpanningTreeCost_of_isTree (hGe.mono (SimpleGraph.deleteEdges_le _))
    (hTGe.trans (SimpleGraph.deleteEdges_le _)) hT c

/-- Upper bound on the drop of `maxSpanningTreeCost` under single-edge deletion. -/
theorem maxSpanningTreeCost_sub_deleteEdges_le [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {c : Sym2 V → ℝ} {e : Sym2 V} (hGe : (G.deleteEdges {e}).Connected)
    (hTG : T ≤ G) (hT : T.IsTree) (hT_max : edgeCost T c = maxSpanningTreeCost G c)
    (hc : ∀ e', 0 ≤ c e') :
    maxSpanningTreeCost G c - maxSpanningTreeCost (G.deleteEdges {e}) c ≤
      if e ∈ T.edgeFinset then c e else 0 := by
  classical
  by_cases he : e ∈ T.edgeFinset
  · simp only [he, ↓reduceIte]
    obtain ⟨T', hTeT', hT'Ge, hT'⟩ := hGe.exists_isTree_le_of_le_of_isAcyclic
      (SimpleGraph.deleteEdges_mono hTG) (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _))
    have hsub :=
      ((edgeCost_deleteEdges_singleton he c).symm.trans_le (edgeCost_mono hTeT' hc)).trans
        (edgeCost_le_maxSpanningTreeCost_of_isTree hGe hT'Ge hT' c)
    linarith
  · simp only [he, ↓reduceIte]
    have hTGe : T ≤ G.deleteEdges {e} := fun u v huv ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨hTG huv, fun hm ↦
        he (SimpleGraph.mem_edgeFinset.mpr (by rw [← Set.mem_singleton_iff.mp hm]; exact huv))⟩
    linarith [hT_max ▸ edgeCost_le_maxSpanningTreeCost_of_isTree hGe hTGe hT c]

/-- Deleting an edge while preserving connectivity cannot decrease `minSpanningTreeCost`. -/
theorem minSpanningTreeCost_le_deleteEdges {G : SimpleGraph V} {e : Sym2 V}
    (hGe : (G.deleteEdges {e}).Connected) (c : Sym2 V → ℝ) :
    minSpanningTreeCost G c ≤ minSpanningTreeCost (G.deleteEdges {e}) c := by
  obtain ⟨T, hTGe, hT, hcost⟩ := exists_isTree_edgeCost_eq_minSpanningTreeCost hGe c
  classical
  exact hcost ▸ minSpanningTreeCost_le_edgeCost_of_isTree (hGe.mono (SimpleGraph.deleteEdges_le _))
    (hTGe.trans (SimpleGraph.deleteEdges_le _)) hT c

/-- Upper bound on the increase of `minSpanningTreeCost` under single-edge deletion when a bounded
connected subgraph `H ≤ G.deleteEdges {e}` reconnects `T.deleteEdges {e}`. -/
theorem minSpanningTreeCost_deleteEdges_sub_le [DecidableEq V] {G T H : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel H.Adj] {c : Sym2 V → ℝ} {e : Sym2 V}
    (hTG : T ≤ G) (hT : T.IsTree) (hT_min : edgeCost T c = minSpanningTreeCost G c)
    (hHG : H ≤ G.deleteEdges {e}) (hH : H.Connected) (hc : ∀ e', 0 ≤ c e')
    {M : ℝ} (hHM : ∀ e' ∈ H.edgeFinset, c e' ≤ M) :
    minSpanningTreeCost (G.deleteEdges {e}) c - minSpanningTreeCost G c ≤
      if e ∈ T.edgeFinset then M else 0 := by
  have hGe : (G.deleteEdges {e}).Connected := hH.mono hHG
  by_cases he : e ∈ T.edgeFinset
  · simp only [he, ↓reduceIte]
    let Te := T.deleteEdges {e}
    obtain ⟨T', hTeT', hT'Ge, hT', hT'edges⟩ := exists_isTree_between_sup (A := Te)
      (SimpleGraph.deleteEdges_mono hTG) (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)) hHG hH
    have dT' : DecidableRel T'.Adj := Classical.decRel T'.Adj
    obtain ⟨hsub, hsdiff_sub⟩ := hT'edges
    have hTe_card : Te.edgeFinset.card + 1 = T.edgeFinset.card := by
      have hTe_fin : Te.edgeFinset = T.edgeFinset.erase e := by
        ext x; simp [Te, SimpleGraph.mem_edgeFinset, and_comm]
      rw [hTe_fin, Finset.card_erase_add_one he]
    have hsdiff_card : (T'.edgeFinset \ Te.edgeFinset).card = 1 := by
      have h1 := hT.card_edgeFinset; have h2 := hT'.card_edgeFinset
      have h3 := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hcost_T' : edgeCost T' c = edgeCost Te c + c e' := by
      rw [edgeCost_def, edgeCost_def, ← Finset.sum_sdiff hsub, he'_eq, Finset.sum_singleton,
        add_comm]
    have hmin_le := minSpanningTreeCost_le_edgeCost_of_isTree hGe hT'Ge hT' c
    have hTe_cost : edgeCost Te c = edgeCost T c - c e := edgeCost_deleteEdges_singleton he c
    linarith [hc e, hHM e' (hsdiff_sub (he'_eq ▸ Finset.mem_singleton_self e'))]
  · simp only [he, ↓reduceIte]
    have hTGe : T ≤ G.deleteEdges {e} := fun u v huv ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨hTG huv, fun hm ↦
        he (SimpleGraph.mem_edgeFinset.mpr (by rw [← Set.mem_singleton_iff.mp hm]; exact huv))⟩
    linarith [hT_min ▸ minSpanningTreeCost_le_edgeCost_of_isTree hGe hTGe hT c]

private theorem isAcyclic_map {α β : Type*} {G : SimpleGraph α} (hG : G.IsAcyclic) (f : α ↪ β) :
    (G.map f).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]; intro a b hab
  obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hab
  rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  have hwalk : ∀ {a b : β} (q : ((G.map f).deleteEdges {s(f u, f v)}).Walk a b)
      {x : α}, f x = a → ∃ y : α, f y = b ∧ (G.deleteEdges {s(u, v)}).Reachable x y := by
    intro a b q; induction q with
    | nil => intro x hx; exact ⟨x, hx, .rfl⟩
    | @cons a b c hab _ ih =>
      intro x hx
      obtain ⟨⟨x', y', hxy', hx', rfl⟩, hne⟩ :=
        (SimpleGraph.deleteEdges_adj.trans (and_congr_left' (SimpleGraph.map_adj _ _ _ _))).mp hab
      obtain rfl : x' = x := f.injective (hx'.trans hx.symm)
      obtain ⟨z, hz, hreach⟩ := ih rfl
      refine ⟨z, hz, Reachable.trans (Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
        ⟨hxy', fun h ↦ hne ?_⟩)) hreach⟩
      rw [Set.mem_singleton_iff] at h ⊢; rw [← hx']
      simpa only [Sym2.map_mk] using congrArg (Sym2.map f) h
  obtain ⟨y, hy, hreach⟩ := hwalk p rfl
  obtain rfl : y = v := f.injective hy
  exact SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG huv) hreach

private theorem extend_tree_induce_ne {G : SimpleGraph V} (c : Sym2 V → ℝ) {v : V}
    [Fintype {u : V | u ≠ v}] {Tv : SimpleGraph {u : V | u ≠ v}} (hTv : Tv.IsTree)
    (hTvG : Tv ≤ G.induce {u : V | u ≠ v}) {u : V} (huv : u ≠ v) (hadj : G.Adj v u) :
    let T' : SimpleGraph V := Tv.spanningCoe ⊔ SimpleGraph.edge v u
    T' ≤ G ∧ T'.IsTree ∧
      ∀ [DecidableRel T'.Adj] [DecidableRel Tv.Adj],
        edgeCost T' c =
          edgeCost Tv (fun e ↦ c (Sym2.map Subtype.val e)) + c s(v, u) := by
  classical
  have : Nonempty V := ⟨v⟩
  let T' : SimpleGraph V := Tv.spanningCoe ⊔ SimpleGraph.edge v u
  have hle : T' ≤ G := sup_le (SimpleGraph.map_le_of_le_comap hTvG)
    (Iff.mpr (@SimpleGraph.edge_le _ G v u) (by simpa [hadj.ne] using hadj))
  have hv_not : v ∉ Tv.spanningCoe.support := by
    rw [SimpleGraph.support_spanningCoe]; rintro ⟨x, _, hx⟩; exact x.2 hx
  have hnreach : ¬ Tv.spanningCoe.Reachable v u := fun hr ↦
    hv_not (SimpleGraph.mem_support_of_reachable huv.symm hr)
  have hacyc : T'.IsAcyclic :=
    (isAcyclic_map hTv.isAcyclic (.subtype _)).sup_edge_of_not_reachable hnreach
  have hconn : T'.Connected := ⟨fun x y ↦ by
    have hreach_u : ∀ w : V, T'.Reachable u w := fun w ↦ by
      by_cases hwv : w = v
      · subst hwv; exact (Adj.reachable (by simp [T', SimpleGraph.edge_adj, huv.symm])).symm
      · exact ((hTv.connected ⟨u, huv⟩ ⟨w, hwv⟩).map
          (SimpleGraph.Embedding.spanningCoe Tv).toHom).mono le_sup_left
    exact (hreach_u x).symm.trans (hreach_u y)⟩
  refine ⟨hle, ⟨hconn, hacyc⟩, fun {dT' dTv} ↦ ?_⟩
  have hnot_adj : ¬ Tv.spanningCoe.Adj v u := fun h ↦ hv_not h.left_mem_support
  have heq : (T'.edgeSet : Set (Sym2 V)) = insert s(v, u) Tv.spanningCoe.edgeSet := by
    ext e; rcases e with ⟨a, b⟩
    simp only [T', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne huv.symm,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, or_comm]
  have hfin : @SimpleGraph.edgeFinset V T' (@SimpleGraph.fintypeEdgeSet V T' _ dT') =
      Tv.spanningCoe.edgeFinset.cons s(v, u) (fun hm ↦ by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hm; exact hnot_adj hm) := by
    apply Finset.coe_injective; rw [SimpleGraph.coe_edgeFinset, Finset.coe_cons,
      SimpleGraph.coe_edgeFinset]; exact heq
  rw [edgeCost_def, hfin, Finset.sum_cons, add_comm]
  congr 1; rw [← edgeCost_def, edgeCost_map (.subtype _) Tv c]; exact edgeCost_congr_decidable _ _ _

private theorem edgeCost_split_vertex {T : SimpleGraph V} [DecidableRel T.Adj] (v : V)
    (c : Sym2 V → ℝ) [Fintype {u : V | u ≠ v}] [DecidableRel (T.induce {u : V | u ≠ v}).Adj] :
    edgeCost T c =
      edgeCost (T.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) +
        ∑ u ∈ T.neighborFinset v, c s(v, u) := by
  classical
  rw [edgeCost_def, ← Finset.sum_filter_not_add_sum_filter T.edgeFinset (fun e ↦ v ∈ e)]
  congr 1
  · have hmap : (T.induce {u : V | u ≠ v}).edgeFinset.map
        (Function.Embedding.subtype (· ∈ {u : V | u ≠ v})).sym2Map =
        T.edgeFinset.filter (fun e ↦ v ∉ e) := by
      ext e
      simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, Function.Embedding.sym2Map_apply,
        Finset.mem_filter]
      exact ⟨fun ⟨e', he', h⟩ ↦ by
        rcases e' with ⟨a, b⟩; subst h
        exact ⟨he', fun hv ↦ (Sym2.mem_iff.mp hv).elim (fun h ↦ a.2 h.symm) (fun h ↦ b.2 h.symm)⟩,
        fun ⟨he, hv⟩ ↦ by
          rcases e with ⟨a, b⟩
          exact ⟨s(⟨a, fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)⟩,
            ⟨b, fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)⟩), he, rfl⟩⟩
    rw [← hmap, Finset.sum_map, edgeCost_def]
    simp only [Function.Embedding.sym2Map_apply, Function.Embedding.coe_subtype]
  · refine (Finset.sum_bij (fun u _ ↦ s(v, u)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨(SimpleGraph.mem_neighborFinset T v u).mp hu, Sym2.mem_mk_left v u⟩
    · rw [SimpleGraph.mem_neighborFinset] at hu₁; rw [Sym2.eq_iff] at heq
      exact heq.elim (fun h ↦ h.2) (fun h ↦ (hu₁.ne h.2.symm).elim)
    · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he; rcases e with ⟨a, b⟩
      exact (Sym2.mem_iff.mp he.2).elim
        (fun h ↦ ⟨b, (SimpleGraph.mem_neighborFinset T v b).mpr (h ▸ he.1), by rw [h]⟩)
        (fun h ↦ ⟨a, (SimpleGraph.mem_neighborFinset T v a).mpr (h ▸ he.1).symm,
          by rw [h, Sym2.eq_swap]⟩)

/-- Deleting a vertex while preserving connectivity cannot increase `maxSpanningTreeCost`. -/
theorem maxSpanningTreeCost_induce_ne_le [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hG : G.Connected) (hGv : (G.induce {u : V | u ≠ v}).Connected) {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) :
    maxSpanningTreeCost (G.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) ≤
      maxSpanningTreeCost G c := by
  classical
  obtain ⟨w⟩ := hGv.nonempty
  obtain ⟨u, hu⟩ := (hG.preconnected v w.1).nonempty_neighborSet_left w.2.symm
  obtain ⟨Tv, hTvG, hTv, hcost⟩ :=
    exists_isTree_edgeCost_eq_maxSpanningTreeCost hGv (fun e ↦ c (Sym2.map Subtype.val e))
  obtain ⟨hT'G, hT', hT'_cost⟩ := extend_tree_induce_ne c hTv hTvG hu.ne.symm hu
  have hle := edgeCost_le_maxSpanningTreeCost_of_isTree hG hT'G hT' c
  linarith [hcost, hT'_cost, hc s(v, u)]

/-- Upper bound on `maxSpanningTreeCost G c - maxSpanningTreeCost G_v c_v` in terms of edges
incident to `v` in a maximum spanning tree `T`. -/
theorem maxSpanningTreeCost_sub_induce_ne_le [DecidableEq V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} (hGv : (G.induce {u : V | u ≠ v}).Connected)
    {c : Sym2 V → ℝ} (hTG : T ≤ G) (hT : T.IsTree)
    (hT_max : edgeCost T c = maxSpanningTreeCost G c) (hc : ∀ e, 0 ≤ c e) :
    maxSpanningTreeCost G c -
        maxSpanningTreeCost (G.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) ≤
      ∑ u ∈ T.neighborFinset v, c s(v, u) := by
  obtain ⟨T', hTremT', hT'Gv, hT'⟩ := hGv.exists_isTree_le_of_le_of_isAcyclic
    (fun _ _ h ↦ hTG h) (hT.isAcyclic.induce _)
  have dT' : DecidableRel T'.Adj := Classical.decRel T'.Adj
  have hcost_le :=
    (edgeCost_mono (c := fun e ↦ c (Sym2.map Subtype.val e)) hTremT'
      fun e ↦ hc (Sym2.map Subtype.val e)).trans
      (edgeCost_le_maxSpanningTreeCost_of_isTree hGv hT'Gv hT' (fun e ↦ c (Sym2.map Subtype.val e)))
  have hsplit := edgeCost_split_vertex v c (T := T)
  linarith

/-- Extending an MST on `G_v` by an edge from `v` of cost at most `M` bounds `minSpanningTreeCost`.
-/
theorem minSpanningTreeCost_le_induce_ne_add [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hGv : (G.induce {u : V | u ≠ v}).Connected) {c : Sym2 V → ℝ} {M : ℝ}
    (hM : ∃ u ≠ v, G.Adj v u ∧ c s(v, u) ≤ M) :
    minSpanningTreeCost G c ≤
      minSpanningTreeCost (G.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) + M := by
  classical
  obtain ⟨u, huv, hadj, hcu⟩ := hM
  obtain ⟨Tv, hTvG, hTv, hcost⟩ :=
    exists_isTree_edgeCost_eq_minSpanningTreeCost hGv (fun e ↦ c (Sym2.map Subtype.val e))
  obtain ⟨hT'G, hT', hT'_cost⟩ := extend_tree_induce_ne c hTv hTvG huv hadj
  have hle := minSpanningTreeCost_le_edgeCost_of_isTree (hT'.connected.mono hT'G) hT'G hT' c
  linarith [hT'_cost, hcost]

/-- Deleting `v` from an MST `T` and reconnecting its `T.degree v` branches in `H_v` increases the
minimum spanning tree cost by at most `(T.degree v : ℝ) * M`. -/
theorem minSpanningTreeCost_induce_ne_le_add [DecidableEq V] {G T H : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel H.Adj] {c : Sym2 V → ℝ} {v : V}
    (hTG : T ≤ G) (hT : T.IsTree) (hT_min : edgeCost T c = minSpanningTreeCost G c)
    (hHG : H ≤ G) (hHv : (H.induce {u : V | u ≠ v}).Connected) (hc : ∀ e, 0 ≤ c e)
    {M : ℝ} (hM0 : 0 ≤ M) (hHM : ∀ e' ∈ H.edgeFinset, c e' ≤ M) :
    minSpanningTreeCost (G.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) ≤
      minSpanningTreeCost G c + (T.degree v : ℝ) * M := by
  let s : Set V := {u : V | u ≠ v}
  let Gv : SimpleGraph s := G.induce s
  let Hv : SimpleGraph s := H.induce s
  let Trem : SimpleGraph s := T.induce s
  have hGv : Gv.Connected := hHv.mono (fun _ _ h ↦ hHG h)
  obtain ⟨T', hTremT', hT'Gv, hT', hT'edges⟩ := exists_isTree_between_sup (α := s) (A := Trem)
    (G := Gv) (H := Hv) (fun _ _ h ↦ hTG h) (hT.isAcyclic.induce s) (fun _ _ h ↦ hHG h) hHv
  have dT' : DecidableRel T'.Adj := Classical.decRel T'.Adj
  obtain ⟨hsub, hsdiff_sub⟩ := hT'edges
  have hcard_V : Fintype.card s + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (· = v)
    have h2 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hs_eq : Fintype.card s = Fintype.card {x : V // ¬ x = v} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have hcard_Trem : Trem.edgeFinset.card + T.degree v = T.edgeFinset.card := by
    have hsplit1 := edgeCost_split_vertex v (fun _ ↦ (1 : ℝ)) (T := T)
    simp only [edgeCost_def, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree] at hsplit1
    exact_mod_cast hsplit1.symm
  have hsdiff_card : (T'.edgeFinset \ Trem.edgeFinset).card ≤ T.degree v := by
    have h1 := hT'.card_edgeFinset; have h2 := hT.card_edgeFinset
    have h3 := Finset.card_sdiff_add_card_eq_card hsub; omega
  have hsum_diff : ∑ e ∈ T'.edgeFinset \ Trem.edgeFinset, c (Sym2.map Subtype.val e) ≤
      (T.degree v : ℝ) * M := by
    refine (Finset.sum_le_sum fun e he ↦ show c (Sym2.map Subtype.val e) ≤ M from ?_).trans ?_
    · have heH := hsdiff_sub he; rcases e with ⟨a, b⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
      exact hHM s(a.1, b.1) (SimpleGraph.mem_edgeFinset.mpr heH)
    · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsdiff_card) hM0
  have hmin_le :
      minSpanningTreeCost (G.induce {u : V | u ≠ v}) (fun e ↦ c (Sym2.map Subtype.val e)) ≤
        edgeCost T' (fun e ↦ c (Sym2.map Subtype.val e)) :=
    minSpanningTreeCost_le_edgeCost_of_isTree hGv hT'Gv hT' (fun e ↦ c (Sym2.map Subtype.val e))
  have hcost_T' : edgeCost T' (fun e ↦ c (Sym2.map Subtype.val e)) =
      edgeCost Trem (fun e ↦ c (Sym2.map Subtype.val e)) +
        ∑ e ∈ T'.edgeFinset \ Trem.edgeFinset, c (Sym2.map Subtype.val e) := by
    rw [edgeCost_def, edgeCost_def, ← Finset.sum_sdiff hsub, add_comm]
  have hsplit : edgeCost T c =
      edgeCost Trem (fun e ↦ c (Sym2.map Subtype.val e)) +
        ∑ u ∈ T.neighborFinset v, c s(v, u) := edgeCost_split_vertex v c (T := T)
  have hnn : 0 ≤ ∑ u ∈ T.neighborFinset v, c s(v, u) := Finset.sum_nonneg fun u _ ↦ hc s(v, u)
  linarith

end Surgery

/-! ### 6. Path Extension, Partition Stitching, and Cuts -/

section ExtensionAndCuts
variable {V : Type*}

private theorem edgeFinset_pathGraph (k : ℕ) :
    (SimpleGraph.pathGraph (k + 1)).edgeFinset =
      Finset.univ.image (fun i : Fin k ↦ s(i.castSucc, i.succ)) := by
  ext e; rcases e with ⟨a, b⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
    Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨⟨a.1, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext h⟩⟩)
    (fun h ↦ ⟨⟨b.1, by omega⟩, Or.inr ⟨Fin.ext rfl, Fin.ext h⟩⟩),
    by rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩

/-- **Path extension to spanning tree**: extending a simple path of `k` edges in `G` via a bounded
connected subgraph `H ≤ G` bounds `minSpanningTreeCost G c`. -/
theorem minSpanningTreeCost_le_sum_path_add [Fintype V] {G H : SimpleGraph V} [DecidableRel H.Adj]
    {c : Sym2 V → ℝ} {k : ℕ} {vs : Fin (k + 1) → V} (hvs_inj : Function.Injective vs)
    (hvs_adj : ∀ i : Fin k, G.Adj (vs i.castSucc) (vs i.succ))
    (hHG : H ≤ G) (hH : H.Connected) {M : ℝ} (hHM : ∀ e ∈ H.edgeFinset, c e ≤ M) :
    minSpanningTreeCost G c ≤
      (∑ i : Fin k, c s(vs i.castSucc, vs i.succ)) +
        ((Fintype.card V - 1 - k : ℕ) : ℝ) * M := by
  classical
  let f : Fin (k + 1) ↪ V := ⟨vs, hvs_inj⟩
  let P : SimpleGraph V := (SimpleGraph.pathGraph (k + 1)).map f
  have hPG : P ≤ G := fun u v huv ↦ by
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
    rcases SimpleGraph.pathGraph_adj.mp hab with h | h
    · exact (Fin.ext h : (⟨a.1, by omega⟩ : Fin k).succ = b) ▸ hvs_adj ⟨a.1, by omega⟩
    · exact ((Fin.ext h : (⟨b.1, by omega⟩ : Fin k).succ = a) ▸ hvs_adj ⟨b.1, by omega⟩).symm
  obtain ⟨T, _, hTG, hT, hTedges⟩ := exists_isTree_between_sup hPG
    (isAcyclic_map (SimpleGraph.isAcyclic_pathGraph (k + 1)) f) hHG hH
  obtain ⟨hsub, hsdiff_sub⟩ := hTedges
  have hP_card : P.edgeFinset.card = k := by
    have heq : P.edgeFinset = (SimpleGraph.pathGraph (k + 1)).edgeFinset.map f.sym2Map := by
      apply Finset.coe_injective; push_cast; exact (SimpleGraph.pathGraph (k + 1)).edgeSet_map f
    have htree := (SimpleGraph.isTree_pathGraph_add_one k).card_edgeFinset
    rw [heq, Finset.card_map]; rw [Fintype.card_fin] at htree; omega
  have hP_cost : edgeCost P c = ∑ i : Fin k, c s(vs i.castSucc, vs i.succ) := by
    rw [edgeCost_congr_decidable _ _, edgeCost_map f (SimpleGraph.pathGraph (k + 1)) c,
      edgeCost_def, edgeFinset_pathGraph, Finset.sum_image]
    · simp [f]
    · intro i _ j _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have hi : i.1 = j.1 + 1 := by simpa using congrArg Fin.val h1
        have hj : i.1 + 1 = j.1 := by simpa using congrArg Fin.val h2
        omega
  have hsdiff_card : (T.edgeFinset \ P.edgeFinset).card = Fintype.card V - 1 - k := by
    have hTc := hT.card_edgeFinset; rw [Finset.card_sdiff_of_subset hsub, hP_card]; omega
  have hsum_diff : ∑ e ∈ T.edgeFinset \ P.edgeFinset, c e ≤
      ((Fintype.card V - 1 - k : ℕ) : ℝ) * M :=
    (Finset.sum_le_sum fun e he ↦ hHM e (hsdiff_sub he)).trans_eq (by simp [hsdiff_card])
  have hmin := minSpanningTreeCost_le_edgeCost_of_isTree (hH.mono hHG) hTG hT c
  have hT_cost : edgeCost T c = edgeCost P c + ∑ e ∈ T.edgeFinset \ P.edgeFinset, c e := by
    rw [edgeCost_def, edgeCost_def, ← Finset.sum_sdiff hsub, add_comm]
  linarith

/-- **Partition subtree stitching**: if a vertex partition into `N ≥ 1` cells has connected
induced cell subgraphs and adjacent-cell cross edges, and every intra-cell or consecutive-cell
edge has cost `≤ M`, then `G` is connected and `minSpanningTreeCost G c ≤ (|V| - 1) * M`. -/
theorem connected_and_minSpanningTreeCost_le_of_partition [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {N : ℕ} (hN : 1 ≤ N) (cell : V → Fin N)
    (hcell : ∀ i : Fin N, (G.induce {v : V | cell v = i}).Connected)
    (hcross : ∀ (i : Fin N) (hi : i.1 + 1 < N),
      ∃ u w : V, cell u = i ∧ cell w = ⟨i.1 + 1, hi⟩ ∧ G.Adj u w)
    {M : ℝ} (hcost : ∀ u w : V, G.Adj u w →
      (cell u = cell w ∨ (cell u).1 + 1 = (cell w).1 ∨ (cell w).1 + 1 = (cell u).1) →
      c s(u, w) ≤ M) :
    G.Connected ∧ minSpanningTreeCost G c ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * M := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun u w ↦ G.Adj u w ∧
        (cell u = cell w ∨ (cell u).1 + 1 = (cell w).1 ∨ (cell w).1 + 1 = (cell u).1)
      symm := ⟨fun u w h ↦ ⟨h.1.symm, h.2.elim (fun e ↦ Or.inl e.symm)
        (fun e ↦ e.elim (fun h1 ↦ Or.inr (Or.inr h1)) (fun h2 ↦ Or.inr (Or.inl h2)))⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hcell_H : ∀ (i : Fin N) {x y : V}, cell x = i → cell y = i → H.Reachable x y :=
    fun i x y hx hy ↦ by
      let hom : G.induce {v : V | cell v = i} →g H :=
        ⟨Subtype.val, fun {a b} hab ↦ ⟨hab, Or.inl (a.2.trans b.2.symm)⟩⟩
      exact ((hcell i) ⟨x, hx⟩ ⟨y, hy⟩).map hom
  obtain ⟨⟨v₀, hv₀⟩⟩ := (hcell ⟨0, hN⟩).nonempty
  have hreach_k : ∀ k : ℕ, k < N → ∀ v : V, (cell v).1 = k → H.Reachable v₀ v := by
    intro k; induction k with
    | zero => intro hkN v hv; exact hcell_H ⟨0, hkN⟩ hv₀ (Fin.ext hv)
    | succ k ih =>
      intro hkN v hv; obtain ⟨u, w, hu, hw, huw⟩ := hcross ⟨k, by omega⟩ hkN
      have hstep : H.Adj u w := ⟨huw, Or.inr (Or.inl (by simp [hu, hw]))⟩
      exact (ih (by omega) u (congrArg Fin.val hu)).trans
        (hstep.reachable.trans (hcell_H ⟨k + 1, hkN⟩ hw (Fin.ext hv)))
  have hH_conn : H.Connected := (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
    ⟨v₀, fun v ↦ hreach_k (cell v).1 (cell v).2 v rfl⟩
  have hG_conn : G.Connected := hH_conn.mono hHG
  obtain ⟨T, hTH, hT⟩ := hH_conn.exists_isTree_le
  have hcard : T.edgeFinset.card = Fintype.card V - 1 := by have := hT.card_edgeFinset; omega
  have hcost_T : edgeCost T c ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * M := by
    rw [edgeCost_def]
    refine (Finset.sum_le_sum fun e he ↦ show c e ≤ M from ?_).trans_eq (by simp [hcard])
    rcases e with ⟨u, w⟩; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact hcost u w (hTH he).1 (hTH he).2
  exact ⟨hG_conn,
    (minSpanningTreeCost_le_edgeCost_of_isTree hG_conn (hTH.trans hHG) hT c).trans hcost_T⟩

/-- **Cut characterization of disconnectedness**: a disconnected nonempty finite graph has a
nonempty vertex cut of size at most `Fintype.card V / 2`. -/
theorem exists_cut_of_not_connected [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hnot : ¬ G.Connected) :
    ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
      ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  classical
  have hnot_sub : ¬ Subsingleton G.ConnectedComponent := by
    rw [SimpleGraph.subsingleton_connectedComponent_iff]; exact fun hp ↦ hnot ⟨hp⟩
  obtain ⟨C₁, C₂, hne⟩ := not_subsingleton_iff_nontrivial.mp hnot_sub
  let S₁ : Finset V := C₁.supp.toFinset
  let S₂ : Finset V := C₂.supp.toFinset
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (C₁.eq_of_common_vertex (Set.mem_toFinset.mp hv₁) (Set.mem_toFinset.mp hv₂))
  have hsum : S₁.card + S₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hcut : ∀ C : G.ConnectedComponent,
      C.supp.toFinset.Nonempty ∧ ∀ u ∈ C.supp.toFinset, ∀ v ∉ C.supp.toFinset, ¬ G.Adj u v :=
    fun C ↦ ⟨let ⟨u, hu⟩ := C.nonempty_supp; ⟨u, Set.mem_toFinset.mpr hu⟩,
      fun u hu _ hv hadj ↦ hv (Set.mem_toFinset.mpr
        (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hu) hadj))⟩
  rcases le_total S₁.card S₂.card with hle | hle
  · exact ⟨S₁, (hcut C₁).1, by omega, (hcut C₁).2⟩
  · exact ⟨S₂, (hcut C₂).1, by omega, (hcut C₂).2⟩

/-- A matching in `G` whose edges each connect a vertex in `L` to a vertex in `P`. -/
def IsBipartiteMatching (G : SimpleGraph V) (L P : Finset V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ ∀ e ∈ M, ∃ u ∈ L, ∃ v ∈ P, e = s(u, v)

/-- Definitional unfolding of `IsBipartiteMatching`. -/
theorem isBipartiteMatching_def (G : SimpleGraph V) (L P : Finset V) (M : Finset (Sym2 V)) :
    IsBipartiteMatching G L P M ↔
      IsMatching G M ∧ ∀ e ∈ M, ∃ u ∈ L, ∃ v ∈ P, e = s(u, v) := Iff.rfl

/-- Every pair of finite vertex subsets `L, P` admits a maximum-cardinality `(L, P)`-matching. -/
theorem exists_max_bipartiteMatching (G : SimpleGraph V) (L P : Finset V) :
    ∃ M : Finset (Sym2 V), IsBipartiteMatching G L P M ∧
      ∀ M', IsBipartiteMatching G L P M' → M'.card ≤ M.card := by
  classical
  let matchings : Finset (Finset (Sym2 V)) :=
    ((L ∪ P).sym2).powerset.filter (IsBipartiteMatching G L P)
  have hmem0 : (∅ : Finset (Sym2 V)) ∈ matchings := by
    simp only [matchings, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      isBipartiteMatching_def, isMatching_def, Finset.coe_empty]
    exact ⟨⟨fun _ h ↦ by simp at h, Set.pairwise_empty _⟩, fun _ h ↦ by simp at h⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hmem0⟩
  dsimp only [matchings] at hM_mem
  refine ⟨M, (Finset.mem_filter.mp hM_mem).2, fun M' hM' ↦ hM_max M' ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, hM'⟩
  obtain ⟨u, huL, v, hvP, rfl⟩ := hM'.2 e he
  exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_union_left P huL, Finset.mem_union_right L hvP⟩

private theorem card_inter_matched_le [DecidableEq V] {L P : Finset V} {M : Finset (Sym2 V)}
    (hdisj : Disjoint L P) (hM : ∀ e ∈ M, ∃ u ∈ L, ∃ v ∈ P, e = s(u, v)) :
    (M.biUnion Sym2.toFinset ∩ L).card ≤ M.card := by
  have hsub : M.biUnion Sym2.toFinset ∩ L ⊆ M.biUnion (fun e ↦ e.toFinset ∩ L) := fun x hx ↦ by
    obtain ⟨hxM, hxL⟩ := Finset.mem_inter.mp hx
    obtain ⟨e, heM, hxe⟩ := Finset.mem_biUnion.mp hxM
    exact Finset.mem_biUnion.mpr ⟨e, heM, Finset.mem_inter.mpr ⟨hxe, hxL⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun e he ↦ show (e.toFinset ∩ L).card ≤ 1 from ?_).trans_eq (by simp)
  obtain ⟨u, _, v, hvP, rfl⟩ := hM e he
  have hvL : v ∉ L := Finset.disjoint_right.mp hdisj hvP
  have hsub_u : s(u, v).toFinset ∩ L ⊆ {u} := fun z hz ↦ by
    rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    exact hz.1.elim (fun h ↦ h ▸ Finset.mem_singleton_self z) (fun h ↦ (hvL (h ▸ hz.2)).elim)
  exact (Finset.card_le_card hsub_u).trans (by simp)

/-- **Bipartite maximal matching cut**: if a maximum `(L, P)`-matching has size at most `t`,
the unmatched vertices `A ⊆ L` and `B ⊆ P` satisfy `|A| ≥ |L| - t`, `|B| ≥ |P| - t`, and have no
edges of `G` between them. -/
theorem exists_unmatched_no_edge_of_bipartite_matching {G : SimpleGraph V} {L P : Finset V}
    {M : Finset (Sym2 V)} (hdisj : Disjoint L P) (hM : IsBipartiteMatching G L P M)
    (hmax : ∀ M', IsBipartiteMatching G L P M' → M'.card ≤ M.card)
    {t : ℕ} (hcard : M.card ≤ t) :
    ∃ A ⊆ L, ∃ B ⊆ P, L.card - t ≤ A.card ∧ P.card - t ≤ B.card ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  let matched : Finset V := M.biUnion Sym2.toFinset
  let A : Finset V := L \ matched
  let B : Finset V := P \ matched
  have hL_le : (matched ∩ L).card ≤ M.card := card_inter_matched_le hdisj hM.2
  have hP_le : (matched ∩ P).card ≤ M.card := card_inter_matched_le hdisj.symm fun e he ↦ by
    obtain ⟨u, huL, v, hvP, rfl⟩ := hM.2 e he; exact ⟨v, hvP, u, huL, Sym2.eq_swap⟩
  have hA_card : L.card - t ≤ A.card := by
    have hs : A.card = L.card - (matched ∩ L).card := Finset.card_sdiff; omega
  have hB_card : P.card - t ≤ B.card := by
    have hs : B.card = P.card - (matched ∩ P).card := Finset.card_sdiff; omega
  refine ⟨A, Finset.sdiff_subset, B, Finset.sdiff_subset, hA_card, hB_card,
    fun u hu v hv hadj ↦ ?_⟩
  obtain ⟨huL, huM⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvP, hvM⟩ := Finset.mem_sdiff.mp hv
  have hu_not : ∀ e ∈ M, u ∉ e := fun e heM hue ↦
    huM (Finset.mem_biUnion.mpr ⟨e, heM, Sym2.mem_toFinset.mpr hue⟩)
  have hv_not : ∀ e ∈ M, v ∉ e := fun e heM hve ↦
    hvM (Finset.mem_biUnion.mpr ⟨e, heM, Sym2.mem_toFinset.mpr hve⟩)
  have heM : s(u, v) ∉ M := fun hmem ↦ hu_not s(u, v) hmem (Sym2.mem_mk_left u v)
  have hM' : IsBipartiteMatching G L P (insert s(u, v) M) := by
    refine ⟨⟨fun e' he' ↦ (Finset.mem_insert.mp he').elim (fun h ↦ h ▸ hadj) (hM.1.1 e'), ?_⟩,
      fun e' he' ↦ (Finset.mem_insert.mp he').elim (fun h ↦ ⟨u, huL, v, hvP, h⟩) (hM.2 e')⟩
    rw [Finset.coe_insert s(u, v) M, Set.pairwise_insert]
    refine ⟨hM.1.2, fun e' he' _ ↦ ⟨fun x hxs hxe' ↦ ?_, fun x hxe' hxs ↦ ?_⟩⟩ <;>
      exact (Sym2.mem_iff.mp hxs).elim (fun hx ↦ hu_not e' he' (hx ▸ hxe'))
        (fun hx ↦ hv_not e' he' (hx ▸ hxe'))
  have hle := hmax (insert s(u, v) M) hM'
  rw [Finset.card_insert_of_notMem heM] at hle; omega

end ExtensionAndCuts

end Papers.arxiv_2609_26162
