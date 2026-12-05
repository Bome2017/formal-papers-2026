module

public import PaperLib.Combinatorics.EdgeColoring.CycleSquare
public import PaperLib.Combinatorics.EdgeColoring.ListTotalColoring
public import Papers.arxiv_2609_38417.Construction

/-!
# Refutation of the List Total Colouring Conjecture

This module completes the formalization of Jonathan A. Noel's disproof of the List Total Colouring
Conjecture on the `20`-vertex simple cubic graph `SimpleGraph.noelGraph`.

First, combining the induced `9`-cycle `noelNineCycleEmb : cycleGraph 9 ↪g noelGraph` with
`3`-total-choosability of `(cycleGraph 9).totalGraph` and the induced-cycle reduction for connected
cubic graphs establishes `noelGraph.totalGraph.IsChoosable 5` and
`noelGraph.totalGraph.listChromaticNumber ≤ 5`.

Second, we specialize four-total-coloring rigidity of `K_{2,3}` to `completeBipartiteGraph (Fin 2)
(Fin 3)` (`SimpleGraph.k23_totalGraph_private_eq_of_coloring_four`) and pull it back along the
block embeddings `noelBlockEmb i` (`SimpleGraph.noelGraph_privA_color_eq_privB_color_of_subset`).

Third, we construct Noel's explicit `4`-uniform list assignment `SimpleGraph.noelListAssignment`
omitting `i + 1` on block `i`, `5` on opposite cross edges `{0, 2}` and `{1, 3}`, and
`((i + 2 : Fin 4).val + 1)` on consecutive cross edges `{i, i + 1}` (`3, 4, 1, 2`), and follow
Noel's four-step structural argument (`SimpleGraph.noel_privA_color_eq_privB_color`,
`SimpleGraph.noel_crossEdge_color_mem_inter`,
`SimpleGraph.exists_common_mem_of_pairwise_inter_two`,
`SimpleGraph.not_isListColorable_noelListAssignment`) to prove
`noelGraph.totalGraph.listChromaticNumber = 5`.

Finally, we deduce the main `20`-vertex cubic counterexample theorems
(`SimpleGraph.noelGraph_counterexample`,
`SimpleGraph.exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
`SimpleGraph.exists_type_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`),
refute the List Total Colouring Conjecture for both simple graphs and loopless multigraphs together
with the List Square Colouring Conjecture (`SimpleGraph.not_listTotalColoringConjecture`,
`SimpleGraph.not_multigraph_listTotalColoringConjecture`,
`SimpleGraph.not_listSquareColoringConjecture`), and establish the multigraph gap-three obstruction
for the List Edge Colouring Conjecture (`Graph.not_listEdgeColoringConjecture_of_exists_gap_three`).

## Main declarations

- `SimpleGraph.noelGraph_isChoosable_five_totalGraph`,
  `SimpleGraph.noelGraph_listChromaticNumber_totalGraph_le_five`: `5`-total-choosability of
  `noelGraph`.
- `SimpleGraph.k23_totalGraph_private_eq_of_coloring_four`,
  `SimpleGraph.isNoelInternalEdge_of_noelBlockEmb`,
  `SimpleGraph.noelGraph_privA_color_eq_privB_color_of_subset`: four-color rigidity on `K_{2,3}`
  and block pullback to private vertices of `noelGraph`.
- `SimpleGraph.noelCrossOmittedColor`, `SimpleGraph.noelPairOmittedColor`,
  `SimpleGraph.noelEdgeOmittedColor`, `SimpleGraph.noelOmittedColor`,
  `SimpleGraph.noelListAssignment`, `SimpleGraph.card_noelListAssignment`: the explicit `4`-uniform
  list assignment on `noelGraph.totalGraph`.
- `SimpleGraph.noel_privA_color_eq_privB_color`, `SimpleGraph.noel_crossEdge_color_mem_pair`,
  `SimpleGraph.noel_crossEdge_color_mem_inter`,
  `SimpleGraph.exists_common_mem_of_pairwise_inter_two`,
  `SimpleGraph.not_isListColorable_noelListAssignment`,
  `SimpleGraph.not_isChoosable_four_noelGraph_totalGraph`,
  `SimpleGraph.noelGraph_listChromaticNumber_totalGraph`: structural impossibility proof and exact
  evaluation `χ''_ℓ(noelGraph) = 5`.
- `SimpleGraph.noelGraph_counterexample`,
  `SimpleGraph.exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
  `SimpleGraph.exists_type_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
  `SimpleGraph.not_listTotalColoringConjecture`,
  `SimpleGraph.not_multigraph_listTotalColoringConjecture`,
  `SimpleGraph.not_listSquareColoringConjecture`: main theorem and conjecture refutations.
- `Graph.chromaticNumber_lineGraph_le_chromaticNumber_totalGraph`,
  `Graph.chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three`,
  `Graph.not_listEdgeColoringConjecture_of_exists_gap_three`,
  `Graph.ListEdgeColoringConjecture.listChromaticNumber_totalGraph_le_add_two`: multigraph
  gap-three obstruction to the List Edge Colouring Conjecture.

## Source correspondence

- `th:main` (`LTCC.tex`):
  `SimpleGraph.noelGraph_counterexample`,
  `SimpleGraph.exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
  `SimpleGraph.exists_type_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
  `SimpleGraph.not_listTotalColoringConjecture`,
  `SimpleGraph.not_multigraph_listTotalColoringConjecture`,
  `SimpleGraph.not_listSquareColoringConjecture`.
- `lem:sameColour` (`LTCC.tex`):
  `SimpleGraph.k23_totalGraph_private_eq_of_coloring_four`,
  `SimpleGraph.noelGraph_privA_color_eq_privB_color_of_subset`.
- `fig:list-assignment` (`LTCC.tex`):
  `SimpleGraph.noelOmittedColor`, `SimpleGraph.noelListAssignment`,
  `SimpleGraph.card_noelListAssignment`, `SimpleGraph.not_isListColorable_noelListAssignment`,
  `SimpleGraph.noelGraph_listChromaticNumber_totalGraph`.
-/

@[expose] public section

open scoped Graph

namespace Papers.arxiv_2609_38417

section

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### 1. Five-total-choosability of `noelGraph` -/

/-- The total graph of `noelGraph` is `5`-choosable, obtained by applying the induced-cycle
reduction for connected cubic graphs to the induced `9`-cycle `noelNineCycleEmb`. -/
theorem noelGraph_isChoosable_five_totalGraph : noelGraph.totalGraph.IsChoosable 5 :=
  isChoosable_five_totalGraph_of_inducedCycle (by decide) noelGraph_connected
    noelGraph_isRegularOfDegree_three noelNineCycleEmb
    (isChoosable_three_totalGraph_cycleGraph_three_mul (k := 3) (by decide))

/-- The list total chromatic number of `noelGraph` is at most `5`. -/
theorem noelGraph_listChromaticNumber_totalGraph_le_five :
    noelGraph.totalGraph.listChromaticNumber ≤ 5 :=
  (noelGraph.totalGraph.listChromaticNumber_le_iff 5).mpr noelGraph_isChoosable_five_totalGraph

/-! ### 2. Four-total-coloring rigidity on `K_{2,3}` and block pullback -/

/-- In every proper coloring of the total graph of `completeBipartiteGraph (Fin 2) (Fin 3)` with a
palette `C` of cardinality at most `4`, the two vertices `Sum.inl 0` and `Sum.inl 1` in the part of
cardinality `2` receive the same color. -/
theorem k23_totalGraph_private_eq_of_coloring_four {C : Type*} [Fintype C]
    (hC : Fintype.card C ≤ 4)
    (c : (completeBipartiteGraph (Fin 2) (Fin 3)).totalGraph.Coloring C) :
    c (Sum.inl (Sum.inl 0)) = c (Sum.inl (Sum.inl 1)) :=
  completeBipartiteGraph_totalGraph_inl_eq_of_card_le_four (Fintype.card_fin 2)
    (Fintype.card_fin 3) hC c 0 1

/-- Every edge in the image of `(noelBlockEmb i).totalGraph` is an internal edge of block `i`. -/
theorem isNoelInternalEdge_of_noelBlockEmb (i : Fin 4)
    (e : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet) :
    IsNoelInternalEdge i
      ⟨e.1.map (noelBlockEmb i),
        Sym2.ind (fun _ _ huv ↦ (noelBlockEmb i).map_adj_iff.mpr huv) e.1 e.2⟩ := by
  rw [isNoelInternalEdge_def]
  intro v hv
  obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp hv
  exact block_noelBlockEmb i x

/-- In any proper `L`-list coloring `c` of `noelGraph.totalGraph`, if every vertex and internal edge
of block `i` has its list contained in a common palette `S` with `S.card ≤ 4`, then the two private
vertices `privA i` and `privB i` receive the same color. -/
theorem noelGraph_privA_color_eq_privB_color_of_subset {i : Fin 4} {S : Finset ℕ}
    (hS : S.card ≤ 4) {L : NoelVertex ⊕ noelGraph.edgeSet → Finset ℕ}
    {c : NoelVertex ⊕ noelGraph.edgeSet → ℕ}
    (hLV : ∀ v : NoelVertex, v.block = i → L (Sum.inl v) ⊆ S)
    (hLE : ∀ e : noelGraph.edgeSet, IsNoelInternalEdge i e → L (Sum.inr e) ⊆ S)
    (hc : noelGraph.totalGraph.IsListColoring L c) :
    c (Sum.inl (.privA i)) = c (Sum.inl (.privB i)) := by
  let φ := (noelBlockEmb i).totalGraph
  have hcL := (isListColoring_iff.mp hc).1
  have hcA := (isListColoring_iff.mp hc).2
  have hc' : (completeBipartiteGraph (Fin 2) (Fin 3)).totalGraph.IsListColoring
      (fun y ↦ L (φ y)) (fun y ↦ c (φ y)) :=
    isListColoring_iff.mpr ⟨fun y ↦ hcL (φ y), fun _ _ hadj ↦ hcA (φ.map_adj_iff.mpr hadj)⟩
  have hLS : ∀ y, L (φ y) ⊆ S := by
    rintro (x | e)
    · rw [Embedding.totalGraph_apply_inl]
      exact hLV (noelBlockEmb i x) (block_noelBlockEmb i x)
    · rw [Embedding.totalGraph_apply_inr_coe]
      exact hLE _ (isNoelInternalEdge_of_noelBlockEmb i e)
  simpa only [φ, Embedding.totalGraph_apply_inl, noelBlockEmb_inl_zero, noelBlockEmb_inl_one] using
    completeBipartiteGraph_totalGraph_inl_eq_of_isListColoring (Fintype.card_fin 2)
      (Fintype.card_fin 3) hS hLS hc' 0 1

/-! ### 3. Explicit `4`-uniform list assignment `noelListAssignment` -/

/-- Omitted color in `{1, 2, 3, 4, 5}` for a cross edge between blocks `i` and `j`: consecutive
cyclic blocks `{i, i + 1}` omit `(i + 2).val + 1` (`{0, 1} ↦ 3`, `{1, 2} ↦ 4`, `{2, 3} ↦ 1`,
`{3, 0} ↦ 2`), while opposite pairs `{0, 2}` and `{1, 3}` omit `5`. -/
def noelCrossOmittedColor (i j : Fin 4) : ℕ :=
  if j = i + 1 then (i + 2).val + 1
  else if i = j + 1 then (j + 2).val + 1
  else 5

/-- Definitional expansion of `SimpleGraph.noelCrossOmittedColor`. -/
lemma noelCrossOmittedColor_def (i j : Fin 4) :
    noelCrossOmittedColor i j =
      if j = i + 1 then (i + 2).val + 1
      else if i = j + 1 then (j + 2).val + 1
      else 5 := rfl

/-- Symmetry of `SimpleGraph.noelCrossOmittedColor` in its two block indices. -/
theorem noelCrossOmittedColor_symm (i j : Fin 4) :
    noelCrossOmittedColor i j = noelCrossOmittedColor j i := by
  revert i j; decide

/-- Every omitted cross-edge color lies in `{1, 2, 3, 4, 5}`. -/
theorem noelCrossOmittedColor_mem (i j : Fin 4) :
    noelCrossOmittedColor i j ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
  revert i j; decide

@[simp, grind =] theorem noelCrossOmittedColor_zero_one : noelCrossOmittedColor 0 1 = 3 := rfl
@[simp, grind =] theorem noelCrossOmittedColor_one_two : noelCrossOmittedColor 1 2 = 4 := rfl
@[simp, grind =] theorem noelCrossOmittedColor_two_three : noelCrossOmittedColor 2 3 = 1 := rfl
@[simp, grind =] theorem noelCrossOmittedColor_three_zero : noelCrossOmittedColor 3 0 = 2 := rfl
@[simp, grind =] theorem noelCrossOmittedColor_zero_two : noelCrossOmittedColor 0 2 = 5 := rfl
@[simp, grind =] theorem noelCrossOmittedColor_one_three : noelCrossOmittedColor 1 3 = 5 := rfl

/-- Symmetric pair function assigning the omitted color of each edge of `noelGraph`: internal edges
of block `i` omit `i.val + 1`, and cross edges between blocks `i` and `j` omit
`noelCrossOmittedColor i j`. -/
def noelPairOmittedColor : NoelVertex → NoelVertex → ℕ
  | .privA i, .term _ _ _ | .term _ _ _, .privA i => i.val + 1
  | .privB i, .term _ _ _ | .term _ _ _, .privB i => i.val + 1
  | .term i _ _, .term j _ _ => noelCrossOmittedColor i j
  | _, _ => 5

/-- Definitional expansion of `SimpleGraph.noelPairOmittedColor`. -/
lemma noelPairOmittedColor_def (u v : NoelVertex) :
    noelPairOmittedColor u v = match u, v with
      | .privA i, .term _ _ _ | .term _ _ _, .privA i => i.val + 1
      | .privB i, .term _ _ _ | .term _ _ _, .privB i => i.val + 1
      | .term i _ _, .term j _ _ => noelCrossOmittedColor i j
      | _, _ => 5 := rfl

/-- Symmetry of `SimpleGraph.noelPairOmittedColor`. -/
lemma noelPairOmittedColor_symm (u v : NoelVertex) :
    noelPairOmittedColor u v = noelPairOmittedColor v u := by
  cases u <;> cases v <;> first | rfl | exact noelCrossOmittedColor_symm _ _

/-- Omitted color in `{1, 2, 3, 4, 5}` for an edge `e : noelGraph.edgeSet`. -/
def noelEdgeOmittedColor (e : noelGraph.edgeSet) : ℕ :=
  Sym2.lift ⟨noelPairOmittedColor, noelPairOmittedColor_symm⟩ e.1

/-- Definitional characterization of `SimpleGraph.noelEdgeOmittedColor` on unordered pairs. -/
lemma noelEdgeOmittedColor_mk (u v : NoelVertex) (h : s(u, v) ∈ noelGraph.edgeSet) :
    noelEdgeOmittedColor ⟨s(u, v), h⟩ = noelPairOmittedColor u v := rfl

@[simp, grind =] theorem noelEdgeOmittedColor_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeOmittedColor (noelInternalEdgeA i j hne) = i.val + 1 := rfl
@[simp, grind =] theorem noelEdgeOmittedColor_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeOmittedColor (noelInternalEdgeB i j hne) = i.val + 1 := rfl
@[simp, grind =] theorem noelEdgeOmittedColor_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeOmittedColor (noelCrossEdge i j hne) = noelCrossOmittedColor i j := rfl

/-- Omitted color in `{1, 2, 3, 4, 5}` for every vertex and edge of `noelGraph`: vertices and
internal edges of block `i` omit `i.val + 1`, while cross edges omit
`noelCrossOmittedColor i j`. -/
def noelOmittedColor : NoelVertex ⊕ noelGraph.edgeSet → ℕ
  | Sum.inl v => v.block.val + 1
  | Sum.inr e => noelEdgeOmittedColor e

/-- Definitional expansion of `SimpleGraph.noelOmittedColor`. -/
lemma noelOmittedColor_def (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelOmittedColor x = match x with
      | Sum.inl v => v.block.val + 1
      | Sum.inr e => noelEdgeOmittedColor e := rfl

/-- On any vertex `v : NoelVertex`, `noelOmittedColor (Sum.inl v)` equals `v.block.val + 1`. -/
theorem noelOmittedColor_inl (v : NoelVertex) :
    noelOmittedColor (Sum.inl v) = v.block.val + 1 := rfl

/-- On any edge `e : noelGraph.edgeSet`, `noelOmittedColor (Sum.inr e)` equals
`noelEdgeOmittedColor e`. -/
theorem noelOmittedColor_inr (e : noelGraph.edgeSet) :
    noelOmittedColor (Sum.inr e) = noelEdgeOmittedColor e := rfl

@[simp, grind =] theorem noelOmittedColor_inl_privA (i : Fin 4) :
    noelOmittedColor (Sum.inl (.privA i)) = i.val + 1 := rfl
@[simp, grind =] theorem noelOmittedColor_inl_privB (i : Fin 4) :
    noelOmittedColor (Sum.inl (.privB i)) = i.val + 1 := rfl
@[simp, grind =] theorem noelOmittedColor_inl_term (i j : Fin 4) (hne : j ≠ i) :
    noelOmittedColor (Sum.inl (.term i j hne)) = i.val + 1 := rfl
@[simp, grind =] theorem noelOmittedColor_inr_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    noelOmittedColor (Sum.inr (noelInternalEdgeA i j hne)) = i.val + 1 := rfl
@[simp, grind =] theorem noelOmittedColor_inr_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    noelOmittedColor (Sum.inr (noelInternalEdgeB i j hne)) = i.val + 1 := rfl
@[simp, grind =] theorem noelOmittedColor_inr_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    noelOmittedColor (Sum.inr (noelCrossEdge i j hne)) = noelCrossOmittedColor i j := rfl

/-- Every internal edge of block `i` has omitted color `i.val + 1`. -/
theorem noelOmittedColor_inr_of_isNoelInternalEdge {i : Fin 4} {e : noelGraph.edgeSet}
    (he : IsNoelInternalEdge i e) : noelOmittedColor (Sum.inr e) = i.val + 1 := by
  rcases noelGraph_edge_cases e with ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩
  · obtain rfl := (isNoelInternalEdge_noelInternalEdgeA i i' j hne).mp he; rfl
  · obtain rfl := (isNoelInternalEdge_noelInternalEdgeB i i' j hne).mp he; rfl
  · exact (not_isNoelInternalEdge_noelCrossEdge i i' j hne he).elim

/-- Every omitted color `noelOmittedColor x` belongs to the `5`-color palette `{1, 2, 3, 4, 5}`. -/
theorem noelOmittedColor_mem (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelOmittedColor x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
  have hfin : ∀ k : Fin 4, k.val + 1 ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  rcases x with v | e
  · exact hfin v.block
  · rcases noelGraph_edge_cases e with ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩
    · exact hfin i
    · exact hfin i
    · exact noelCrossOmittedColor_mem i j

/-- Noel's `4`-uniform list assignment on `noelGraph.totalGraph`, assigning
`{1, 2, 3, 4, 5} \ {noelOmittedColor x}` to each vertex or edge `x`. -/
def noelListAssignment (x : NoelVertex ⊕ noelGraph.edgeSet) : Finset ℕ :=
  ({1, 2, 3, 4, 5} : Finset ℕ).erase (noelOmittedColor x)

/-- Definitional expansion of `SimpleGraph.noelListAssignment`. -/
lemma noelListAssignment_def (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelListAssignment x = ({1, 2, 3, 4, 5} : Finset ℕ).erase (noelOmittedColor x) := rfl

/-- On any vertex `v`, `noelListAssignment (Sum.inl v)` omits `v.block.val + 1` from
`{1, 2, 3, 4, 5}`. -/
theorem noelListAssignment_inl (v : NoelVertex) :
    noelListAssignment (Sum.inl v) = ({1, 2, 3, 4, 5} : Finset ℕ).erase (v.block.val + 1) := rfl

/-- On any internal edge `e` of block `i`, `noelListAssignment (Sum.inr e)` omits `i.val + 1` from
`{1, 2, 3, 4, 5}`. -/
theorem noelListAssignment_inr_of_isNoelInternalEdge {i : Fin 4} {e : noelGraph.edgeSet}
    (he : IsNoelInternalEdge i e) :
    noelListAssignment (Sum.inr e) = ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := by
  rw [noelListAssignment_def, noelOmittedColor_inr_of_isNoelInternalEdge he]

@[simp, grind =] theorem noelListAssignment_inl_privA (i : Fin 4) :
    noelListAssignment (Sum.inl (.privA i)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := rfl
@[simp, grind =] theorem noelListAssignment_inl_privB (i : Fin 4) :
    noelListAssignment (Sum.inl (.privB i)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := rfl
@[simp, grind =] theorem noelListAssignment_inl_term (i j : Fin 4) (hne : j ≠ i) :
    noelListAssignment (Sum.inl (.term i j hne)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := rfl
@[simp, grind =] theorem noelListAssignment_inr_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    noelListAssignment (Sum.inr (noelInternalEdgeA i j hne)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := rfl
@[simp, grind =] theorem noelListAssignment_inr_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    noelListAssignment (Sum.inr (noelInternalEdgeB i j hne)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1) := rfl
@[simp, grind =] theorem noelListAssignment_inr_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    noelListAssignment (Sum.inr (noelCrossEdge i j hne)) =
      ({1, 2, 3, 4, 5} : Finset ℕ).erase (noelCrossOmittedColor i j) := rfl

/-- Every list in `noelListAssignment` is contained in `{1, 2, 3, 4, 5}`. -/
theorem noelListAssignment_subset (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelListAssignment x ⊆ ({1, 2, 3, 4, 5} : Finset ℕ) :=
  Finset.erase_subset _ _

/-- For every element `x`, its omitted color `noelOmittedColor x` is absent from
`noelListAssignment x`. -/
theorem notMem_noelListAssignment_noelOmittedColor (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelOmittedColor x ∉ noelListAssignment x :=
  Finset.notMem_erase _ _

/-- Every vertex and edge of `noelGraph` receives a list of cardinality `4` under
`noelListAssignment`. -/
@[simp]
theorem card_noelListAssignment (x : NoelVertex ⊕ noelGraph.edgeSet) :
    (noelListAssignment x).card = 4 := by
  rw [noelListAssignment_def, Finset.card_erase_of_mem (noelOmittedColor_mem x)]
  decide

/-! ### 4. Structural impossibility of coloring from `noelListAssignment` -/

/-- In any proper `noelListAssignment`-coloring `c` of `noelGraph.totalGraph`, the two private
vertices `privA i` and `privB i` of each block `i` receive the same color. -/
theorem noel_privA_color_eq_privB_color {c : NoelVertex ⊕ noelGraph.edgeSet → ℕ}
    (hc : noelGraph.totalGraph.IsListColoring noelListAssignment c) (i : Fin 4) :
    c (Sum.inl (.privA i)) = c (Sum.inl (.privB i)) := by
  have hmem : i.val + 1 ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by revert i; decide
  have hcard : (({1, 2, 3, 4, 5} : Finset ℕ).erase (i.val + 1)).card ≤ 4 := by
    rw [Finset.card_erase_of_mem hmem]; decide
  exact noelGraph_privA_color_eq_privB_color_of_subset hcard
    (fun v hv ↦ by rw [noelListAssignment_inl, hv])
    (fun e he ↦ by rw [noelListAssignment_inr_of_isNoelInternalEdge he]) hc

/-- In any proper `noelListAssignment`-coloring `c` of `noelGraph.totalGraph`, the color of
`noelCrossEdge i j hne` belongs to `{i.val + 1, c (Sum.inl (.privA i))}`. -/
theorem noel_crossEdge_color_mem_pair {c : NoelVertex ⊕ noelGraph.edgeSet → ℕ}
    (hc : noelGraph.totalGraph.IsListColoring noelListAssignment c)
    {i j : Fin 4} (hne : j ≠ i) :
    c (Sum.inr (noelCrossEdge i j hne)) ∈
      ({i.val + 1, c (Sum.inl (.privA i))} : Finset ℕ) := by
  obtain ⟨hcL, hcA⟩ := isListColoring_iff.mp hc
  let P : Finset ℕ := {1, 2, 3, 4, 5}
  let S : Finset ℕ := {i.val + 1, c (Sum.inl (.privA i))}
  let z₁ : NoelVertex ⊕ noelGraph.edgeSet := Sum.inl (.term i j hne)
  let z₂ : NoelVertex ⊕ noelGraph.edgeSet := Sum.inr (noelInternalEdgeA i j hne)
  let z₃ : NoelVertex ⊕ noelGraph.edgeSet := Sum.inr (noelInternalEdgeB i j hne)
  let zc : NoelVertex ⊕ noelGraph.edgeSet := Sum.inr (noelCrossEdge i j hne)
  have hne12 : c z₁ ≠ c z₂ :=
    hcA (totalGraph_adj_inl_inr.mpr (by rw [val_noelInternalEdgeA]; exact Sym2.mem_mk_right _ _))
  have hne13 : c z₁ ≠ c z₃ :=
    hcA (totalGraph_adj_inl_inr.mpr (by rw [val_noelInternalEdgeB]; exact Sym2.mem_mk_right _ _))
  have hne23 : c z₂ ≠ c z₃ := hcA (totalGraph_adj_inr_inr.mpr
    ⟨noelInternalEdgeA_ne_noelInternalEdgeB i j hne i j hne, .term i j hne,
      by rw [val_noelInternalEdgeA]; exact Sym2.mem_mk_right _ _,
      by rw [val_noelInternalEdgeB]; exact Sym2.mem_mk_right _ _⟩)
  let T : Finset ℕ := {c z₁, c z₂, c z₃}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have hz1_mem := Finset.mem_erase.mp (by simpa only [z₁, noelListAssignment_inl_term] using hcL z₁)
  have hz2_mem := Finset.mem_erase.mp
    (by simpa only [z₂, noelListAssignment_inr_noelInternalEdgeA] using hcL z₂)
  have hz3_mem := Finset.mem_erase.mp
    (by simpa only [z₃, noelListAssignment_inr_noelInternalEdgeB] using hcL z₃)
  have hz1_s : c z₁ ≠ c (Sum.inl (.privA i)) :=
    (hcA (totalGraph_adj_inl_inl.mpr (noelGraph_adj_privA_term_self i j hne))).symm
  have hz2_s : c z₂ ≠ c (Sum.inl (.privA i)) := (hcA (totalGraph_adj_inl_inr.mpr
    (by rw [val_noelInternalEdgeA]; exact Sym2.mem_mk_left _ _))).symm
  have hz3_s : c z₃ ≠ c (Sum.inl (.privA i)) := by
    rw [noel_privA_color_eq_privB_color hc i]
    exact (hcA (totalGraph_adj_inl_inr.mpr
      (by rw [val_noelInternalEdgeB]; exact Sym2.mem_mk_left _ _))).symm
  have hT_sub : T ⊆ P \ S := by
    intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hz1_mem.2, by simp [S, z₁, hz1_mem.1, hz1_s]⟩
    · exact Finset.mem_sdiff.mpr ⟨hz2_mem.2, by simp [S, z₂, hz2_mem.1, hz2_s]⟩
    · exact Finset.mem_sdiff.mpr ⟨hz3_mem.2, by simp [S, z₃, hz3_mem.1, hz3_s]⟩
  have ha_mem := Finset.mem_erase.mp
    (by simpa only [noelListAssignment_inl_privA] using hcL (Sum.inl (.privA i)))
  have hiP : i.val + 1 ∈ P :=
    (by decide : ∀ k : Fin 4, k.val + 1 ∈ ({1, 2, 3, 4, 5} : Finset ℕ)) i
  have hS_sub : S ⊆ P := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hiP
    · exact (Finset.mem_singleton.mp hw) ▸ ha_mem.2
  have hPS_card : (P \ S).card = 3 := by
    have hadd := Finset.card_sdiff_add_card_inter P S
    rw [Finset.inter_eq_right.mpr hS_sub, Finset.card_pair ha_mem.1.symm] at hadd
    have hP5 : P.card = 5 := by decide
    omega
  have hT_eq : T = P \ S := Finset.eq_of_subset_of_card_le hT_sub (by omega)
  have hzc_z1 : c zc ≠ c z₁ := (hcA (totalGraph_adj_inl_inr.mpr
    (by rw [val_noelCrossEdge]; exact Sym2.mem_mk_left _ _))).symm
  have hzc_z2 : c zc ≠ c z₂ := (hcA (totalGraph_adj_inr_inr.mpr
    ⟨noelInternalEdgeA_ne_noelCrossEdge i j hne i j hne, .term i j hne,
      by rw [val_noelInternalEdgeA]; exact Sym2.mem_mk_right _ _,
      by rw [val_noelCrossEdge]; exact Sym2.mem_mk_left _ _⟩)).symm
  have hzc_z3 : c zc ≠ c z₃ := (hcA (totalGraph_adj_inr_inr.mpr
    ⟨noelInternalEdgeB_ne_noelCrossEdge i j hne i j hne, .term i j hne,
      by rw [val_noelInternalEdgeB]; exact Sym2.mem_mk_right _ _,
      by rw [val_noelCrossEdge]; exact Sym2.mem_mk_left _ _⟩)).symm
  have hzc_not_PS : c zc ∉ P \ S := by
    rw [← hT_eq]
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hzc_z1, hzc_z2, hzc_z3⟩
  have hzc_P : c zc ∈ P := noelListAssignment_subset zc (hcL zc)
  by_contra hzc_not_S
  exact hzc_not_PS (Finset.mem_sdiff.mpr ⟨hzc_P, hzc_not_S⟩)

/-- For any distinct blocks `i` and `j`, every proper `noelListAssignment`-coloring `c` of
`noelGraph.totalGraph` assigns `noelCrossEdge i j hne` a color in
`{i.val + 1, c (Sum.inl (.privA i))} ∩ {j.val + 1, c (Sum.inl (.privA j))}`. -/
theorem noel_crossEdge_color_mem_inter {c : NoelVertex ⊕ noelGraph.edgeSet → ℕ}
    (hc : noelGraph.totalGraph.IsListColoring noelListAssignment c)
    {i j : Fin 4} (hne : j ≠ i) :
    c (Sum.inr (noelCrossEdge i j hne)) ∈
      ({i.val + 1, c (Sum.inl (.privA i))} : Finset ℕ) ∩
        {j.val + 1, c (Sum.inl (.privA j))} := by
  refine Finset.mem_inter.mpr ⟨noel_crossEdge_color_mem_pair hc hne, ?_⟩
  rw [← noelCrossEdge_symm i j hne]
  exact noel_crossEdge_color_mem_pair hc hne.symm

private lemma eq_pair_of_card_two_of_mem {A : Finset ℕ} {a : ℕ}
    (hc : A.card = 2) (ha : a ∈ A) : ∃ b ≠ a, A = {a, b} := by
  have hc1 : (A.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hc]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
  have hbm : b ∈ A.erase a := hb ▸ Finset.mem_singleton_self b
  refine ⟨b, (Finset.mem_erase.mp hbm).1, ?_⟩
  rw [← Finset.insert_erase ha, hb]

private lemma mem_snd_of_inter_nonempty {B U : Finset ℕ} {a z : ℕ}
    (haU : a ∉ U) (hBU : B ⊆ U) (hinter : (({a, z} : Finset ℕ) ∩ B).Nonempty) : z ∈ B := by
  obtain ⟨w, hw⟩ := hinter
  obtain ⟨hw1, hwB⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_insert.mp hw1 with rfl | hwz
  · exact (haU (hBU hwB)).elim
  · exact (Finset.mem_singleton.mp hwz) ▸ hwB

/-- If four `2`-element sets `S : Fin 4 → Finset ℕ` satisfy `i.val + 1 ∈ S i` for every `i` and
`(S i ∩ S j).Nonempty` for all `i, j`, then all four sets share a common element `t`. -/
theorem exists_common_mem_of_pairwise_inter_two {S : Fin 4 → Finset ℕ}
    (hmem : ∀ i : Fin 4, i.val + 1 ∈ S i)
    (hcard : ∀ i : Fin 4, (S i).card = 2)
    (hinter : ∀ i j : Fin 4, (S i ∩ S j).Nonempty) :
    ∃ t : ℕ, ∀ i : Fin 4, t ∈ S i := by
  have hex_ne : ∃ j : Fin 4, S 0 ≠ S j := by
    by_contra! hall
    have hsub : ({1, 2, 3} : Finset ℕ) ⊆ S 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hmem 0
      · rw [hall 1]; exact hmem 1
      · rw [hall 2]; exact hmem 2
    have hle := Finset.card_le_card hsub
    rw [hcard 0] at hle
    exact absurd hle (by decide)
  obtain ⟨j, h0j⟩ := hex_ne
  obtain ⟨t, ht0j⟩ := hinter 0 j
  obtain ⟨ht0, htj⟩ := Finset.mem_inter.mp ht0j
  obtain ⟨x, hxt, hS0⟩ := eq_pair_of_card_two_of_mem (hcard 0) ht0
  obtain ⟨y, hyt, hSj⟩ := eq_pair_of_card_two_of_mem (hcard j) htj
  have hxy : x ≠ y := fun h ↦ h0j (by rw [hS0, hSj, h])
  refine ⟨t, fun l ↦ ?_⟩
  by_contra htl
  have hxl : x ∈ S l := by
    obtain ⟨u, hu⟩ := hinter l 0
    obtain ⟨hul, hu0⟩ := Finset.mem_inter.mp hu
    rw [hS0, Finset.mem_insert, Finset.mem_singleton] at hu0
    exact (hu0.resolve_left fun hut ↦ htl (hut ▸ hul)) ▸ hul
  have hyl : y ∈ S l := by
    obtain ⟨v, hv⟩ := hinter l j
    obtain ⟨hvl, hvj⟩ := Finset.mem_inter.mp hv
    rw [hSj, Finset.mem_insert, Finset.mem_singleton] at hvj
    exact (hvj.resolve_left fun hvt ↦ htl (hvt ▸ hvl)) ▸ hvl
  have hSl : S l = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hxl
      · exact (Finset.mem_singleton.mp hw) ▸ hyl
    · rw [hcard l, Finset.card_pair hxy]
  have hj0 : j ≠ 0 := fun h ↦ h0j (h ▸ rfl)
  have hl0 : l ≠ 0 := fun h ↦ htl (h ▸ ht0)
  have hlj : l ≠ j := fun h ↦ htl (h ▸ htj)
  have hcard_idx : ({0, j, l} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have hle3 : ({0, j, l} : Finset (Fin 4)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, -, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_idx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  obtain ⟨hk0, hkj, hkl⟩ := hk_not
  let U : Finset ℕ := {t, x, y}
  let I : Finset ℕ := {1, j.val + 1, l.val + 1}
  have hS0U : S 0 ⊆ U := fun w hw ↦ by
    rw [hS0] at hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have hSjU : S j ⊆ U := fun w hw ↦ by
    rw [hSj] at hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have hSlU : S l ⊆ U := fun w hw ↦ by
    rw [hSl] at hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have hIU : I ⊆ U := fun m hm ↦ by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hS0U (hmem 0)
    · exact hSjU (hmem j)
    · exact hSlU (hmem l)
  have hI_card : I.card = 3 := by
    have h1j : 1 ≠ j.val + 1 := fun h ↦ hj0 (Fin.ext (by omega))
    have h1l : 1 ≠ l.val + 1 := fun h ↦ hl0 (Fin.ext (by omega))
    have hjl_val : j.val + 1 ≠ l.val + 1 := fun h ↦ hlj.symm (Fin.ext (by omega))
    have h1_not : 1 ∉ ({j.val + 1, l.val + 1} : Finset ℕ) := fun h ↦ by
      rcases Finset.mem_insert.mp h with h | h
      · exact h1j h
      · exact h1l (Finset.mem_singleton.mp h)
    rw [Finset.card_insert_of_notMem h1_not, Finset.card_pair hjl_val]
  have hU_card : U.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp))))
  have hk_not_U : k.val + 1 ∉ U := by
    rw [← Finset.eq_of_subset_of_card_le hIU (by omega)]
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hk0 (Fin.ext (by omega)), fun h ↦ hkj (Fin.ext (by omega)),
      fun h ↦ hkl (Fin.ext (by omega))⟩
  obtain ⟨z, -, hSk⟩ := eq_pair_of_card_two_of_mem (hcard k) (hmem k)
  have hz0 : z ∈ S 0 := mem_snd_of_inter_nonempty hk_not_U hS0U (hSk ▸ hinter k 0)
  have hzj : z ∈ S j := mem_snd_of_inter_nonempty hk_not_U hSjU (hSk ▸ hinter k j)
  have hzl : z ∈ S l := mem_snd_of_inter_nonempty hk_not_U hSlU (hSk ▸ hinter k l)
  rw [hS0, Finset.mem_insert, Finset.mem_singleton] at hz0
  rw [hSj, Finset.mem_insert, Finset.mem_singleton] at hzj
  rw [hSl, Finset.mem_insert, Finset.mem_singleton] at hzl
  rcases hz0 with rfl | rfl
  · exact hzl.elim (fun h ↦ hxt h.symm) (fun h ↦ hyt h.symm)
  · exact hzj.elim hxt hxy

private lemma crossEdge_omitted_contradiction {c : NoelVertex ⊕ noelGraph.edgeSet → ℕ}
    (hc : noelGraph.totalGraph.IsListColoring noelListAssignment c)
    {t : ℕ} (ht : ∀ k : Fin 4, t ∈ ({k.val + 1, c (Sum.inl (.privA k))} : Finset ℕ))
    (i j : Fin 4) (hne : j ≠ i) (hti : t ≠ i.val + 1) (htj : t ≠ j.val + 1)
    (homit : noelCrossOmittedColor i j = t) : False := by
  have hci : c (Sum.inl (.privA i)) = t := by
    have hmi := ht i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmi
    exact (hmi.resolve_left hti).symm
  have hcj : c (Sum.inl (.privA j)) = t := by
    have hmj := ht j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmj
    exact (hmj.resolve_left htj).symm
  have hinter := noel_crossEdge_color_mem_inter hc hne
  rw [hci, hcj, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_singleton] at hinter
  have hij_val : i.val + 1 ≠ j.val + 1 := fun h ↦ hne (Fin.ext (by omega))
  have hcol_eq : c (Sum.inr (noelCrossEdge i j hne)) = t := by
    rcases hinter with ⟨hi | h, hj | h⟩
    · exact (hij_val (hi.symm.trans hj)).elim
    · exact h
    · exact h
    · exact h
  have hmemL := (isListColoring_iff.mp hc).1 (Sum.inr (noelCrossEdge i j hne))
  rw [noelListAssignment_inr_noelCrossEdge, homit, hcol_eq] at hmemL
  exact Finset.notMem_erase t _ hmemL

/-- The total graph `noelGraph.totalGraph` admits no proper list coloring from
`noelListAssignment`. -/
theorem not_isListColorable_noelListAssignment :
    ¬ noelGraph.totalGraph.IsListColorable noelListAssignment := by
  rw [isListColorable_iff]
  rintro ⟨c, hc⟩
  obtain ⟨hcL, -⟩ := isListColoring_iff.mp hc
  let S : Fin 4 → Finset ℕ := fun i ↦ {i.val + 1, c (Sum.inl (.privA i))}
  have hmem : ∀ i : Fin 4, i.val + 1 ∈ S i := fun i ↦ Finset.mem_insert_self _ _
  have hcard : ∀ i : Fin 4, (S i).card = 2 := fun i ↦ by
    have ha := Finset.mem_erase.mp
      (by simpa only [noelListAssignment_inl_privA] using hcL (Sum.inl (.privA i)))
    exact Finset.card_pair ha.1.symm
  have hinter : ∀ i j : Fin 4, (S i ∩ S j).Nonempty := fun i j ↦ by
    by_cases hij : j = i
    · subst hij; exact ⟨j.val + 1, by simp [S]⟩
    · exact ⟨c (Sum.inr (noelCrossEdge i j hij)), noel_crossEdge_color_mem_inter hc hij⟩
  obtain ⟨t, ht⟩ := exists_common_mem_of_pairwise_inter_two hmem hcard hinter
  have htP : t ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    rcases Finset.mem_insert.mp (ht 0) with rfl | ht0
    · decide
    · rw [Finset.mem_singleton.mp ht0]
      exact noelListAssignment_subset _ (hcL (Sum.inl (.privA 0)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at htP
  rcases htP with rfl | rfl | rfl | rfl | rfl
  · exact crossEdge_omitted_contradiction hc ht 2 3 (by decide) (by decide) (by decide) rfl
  · exact crossEdge_omitted_contradiction hc ht 3 0 (by decide) (by decide) (by decide) rfl
  · exact crossEdge_omitted_contradiction hc ht 0 1 (by decide) (by decide) (by decide) rfl
  · exact crossEdge_omitted_contradiction hc ht 1 2 (by decide) (by decide) (by decide) rfl
  · exact crossEdge_omitted_contradiction hc ht 0 2 (by decide) (by decide) (by decide) rfl

/-- The total graph of `noelGraph` is not `4`-choosable. -/
theorem not_isChoosable_four_noelGraph_totalGraph : ¬ noelGraph.totalGraph.IsChoosable 4 :=
  fun h ↦ not_isListColorable_noelListAssignment
    (isChoosable_iff.mp h noelListAssignment fun x ↦ (card_noelListAssignment x).ge)

/-- The list total chromatic number of `noelGraph` equals `5`. -/
@[simp]
theorem noelGraph_listChromaticNumber_totalGraph :
    noelGraph.totalGraph.listChromaticNumber = 5 := by
  have hle := noelGraph_listChromaticNumber_totalGraph_le_five
  have hnot4 : ¬ noelGraph.totalGraph.listChromaticNumber ≤ 4 := fun h4 ↦
    not_isChoosable_four_noelGraph_totalGraph
      ((noelGraph.totalGraph.listChromaticNumber_le_iff 4).mp h4)
  omega

/-! ### 5. Main theorem and refutation of the List Total Colouring Conjecture -/

/-- Concrete counterexample theorem: `noelGraph` is a `3`-regular simple graph on `20` vertices with
total chromatic number `4` and list total chromatic number `5`. -/
theorem noelGraph_counterexample :
    Fintype.card NoelVertex = 20 ∧
      noelGraph.IsRegularOfDegree 3 ∧
      noelGraph.totalGraph.chromaticNumber = 4 ∧
      noelGraph.totalGraph.listChromaticNumber = 5 :=
  ⟨card_noelVertex, noelGraph_isRegularOfDegree_three,
    noelGraph_chromaticNumber_totalGraph, noelGraph_listChromaticNumber_totalGraph⟩

/-- There exists a simple `3`-regular graph `G` on `Fin 20` with total chromatic number `4` and
list total chromatic number `5`. -/
theorem exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five :
    ∃ (G : SimpleGraph (Fin 20)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧
      G.totalGraph.chromaticNumber = 4 ∧
      G.totalGraph.listChromaticNumber = 5 := by
  classical
  let e : Fin 20 ≃ NoelVertex := (Fintype.equivFinOfCardEq card_noelVertex).symm
  let f : noelGraph.comap e ≃g noelGraph := { e with map_rel_iff' := Iff.rfl }
  refine ⟨noelGraph.comap e, inferInstance, fun i ↦ ?_, ?_, ?_⟩
  · have hsub : noelGraph.neighborSet (f i) ⊆ Set.range f := fun x _ ↦
      ⟨f.symm x, f.apply_symm_apply x⟩
    rw [← f.toEmbedding.degree_eq_of_neighborSet_subset_range hsub]
    exact noelGraph_degree (f i)
  · rw [f.chromaticNumber_totalGraph_eq, noelGraph_chromaticNumber_totalGraph]
  · rw [f.totalGraph.listChromaticNumber_eq, noelGraph_listChromaticNumber_totalGraph]

/-- There exists a `20`-element finite type `V` and a simple `3`-regular graph `G` on `V` with
total chromatic number `4` and list total chromatic number `5`. -/
theorem exists_type_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 20 ∧
      G.IsRegularOfDegree 3 ∧
      G.totalGraph.chromaticNumber = 4 ∧
      G.totalGraph.listChromaticNumber = 5 :=
  ⟨NoelVertex, inferInstance, noelGraph, inferInstance, noelGraph_counterexample⟩

/-- **Refutation of the List Total Colouring Conjecture (simple graphs)**: not every finite simple
graph `G` satisfies `G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat`. -/
theorem not_listTotalColoringConjecture : ¬ ListTotalColoringConjecture := fun h ↦ by
  have heq := listTotalColoringConjecture_iff_finite.mp h NoelVertex noelGraph
  rw [noelGraph_listChromaticNumber_totalGraph,
    noelGraph_toNat_chromaticNumber_totalGraph] at heq
  omega

/-- **Refutation of the List Total Colouring Conjecture (loopless multigraphs)**: not every finite
loopless multigraph `G` satisfies
`G.totalGraph.listChromaticNumber = G.totalGraph.chromaticNumber.toNat`. -/
theorem not_multigraph_listTotalColoringConjecture : ¬ Graph.ListTotalColoringConjecture :=
  fun h ↦ not_listTotalColoringConjecture h.simpleGraph

/-- **Refutation of the List Square Colouring Conjecture**: not every finite simple graph `G`
satisfies `G.square.listChromaticNumber = G.square.chromaticNumber.toNat`, deduced directly from the
failure of `SimpleGraph.ListTotalColoringConjecture` via subdivision squares. -/
theorem not_listSquareColoringConjecture : ¬ ListSquareColoringConjecture :=
  fun h ↦ not_listTotalColoringConjecture h.listTotalColoringConjecture

end SimpleGraph

end

section

open _root_.Graph

namespace Graph

/-! ### 6. Multigraph gap-three obstruction to the List Edge Colouring Conjecture -/

/-- For any multigraph `G`, the chromatic index `G.lineGraph.chromaticNumber` is at most the total
chromatic number `G.totalGraph.chromaticNumber`. -/
theorem chromaticNumber_lineGraph_le_chromaticNumber_totalGraph {α β : Type*} (G : Graph α β) :
    G.lineGraph.chromaticNumber ≤ G.totalGraph.chromaticNumber :=
  _root_.SimpleGraph.chromaticNumber_mono_of_hom G.totalGraphInrEmb.toHom

/-- **Multigraph gap-three obstruction**: if a finite multigraph `G` satisfies
`G.totalGraph.chromaticNumber.toNat + 3 ≤ G.totalGraph.listChromaticNumber`, then
`G.lineGraph.chromaticNumber.toNat < G.lineGraph.listChromaticNumber`. -/
theorem chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three {α β : Type*}
    {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hgap : G.totalGraph.chromaticNumber.toNat + 3 ≤ G.totalGraph.listChromaticNumber) :
    G.lineGraph.chromaticNumber.toNat < G.lineGraph.listChromaticNumber := by
  have htuza := G.listChromaticNumber_totalGraph_le_lineGraph_add_two
  have hfin : G.totalGraph.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    G.totalGraph.isChoosable_listChromaticNumber.colorable.chromaticNumber_le
  have hle := ENat.toNat_le_toNat (chromaticNumber_lineGraph_le_chromaticNumber_totalGraph G) hfin
  omega

/-- Any finite loopless multigraph `G` with `G.totalGraph.chromaticNumber.toNat + 3 ≤
G.totalGraph.listChromaticNumber` refutes `Graph.ListEdgeColoringConjecture`. -/
theorem not_listEdgeColoringConjecture_of_exists_gap_three {α β : Type*}
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (hL : G.Loopless)
    (hgap : G.totalGraph.chromaticNumber.toNat + 3 ≤ G.totalGraph.listChromaticNumber) :
    ¬ ListEdgeColoringConjecture := fun h ↦
  (chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three hgap).ne'
    (listEdgeColoringConjecture_iff_finite.mp h α β G hL)

/-- Conditional on `Graph.ListEdgeColoringConjecture`, every finite loopless multigraph `G`
satisfies `G.totalGraph.listChromaticNumber ≤ G.totalGraph.chromaticNumber.toNat + 2`. -/
theorem ListEdgeColoringConjecture.listChromaticNumber_totalGraph_le_add_two
    (h : ListEdgeColoringConjecture) {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hL : G.Loopless) :
    G.totalGraph.listChromaticNumber ≤ G.totalGraph.chromaticNumber.toNat + 2 := by
  by_contra hlt
  exact not_listEdgeColoringConjecture_of_exists_gap_three hL (by omega) h

end Graph

end

end Papers.arxiv_2609_38417
