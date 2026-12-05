module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_09965.Defs

/-!
# Structural Decomposition of Efficient Total Colorings (Section 6)

Formalizes Section 6 (`\label{prelim}`, lines 290–326) of Italo J. Dejter, *"List and total
colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`):

1. **Theorem 14 (`\label{chi}`) — true structural decomposition**: for an efficient total coloring
   `c : G.totalGraph.Coloring (Fin (h - 1))` with `3 < h`:
   - Each vertex color class `W_i = colorClass G c i` is a perfect code (`IsPerfectCode`), and
     the classes `{W_i}` partition `V`.
   - Deleting `W_i` yields an `(h - 3)`-regular graph `G.induce W_iᶜ` whose inherited
     `(h - 1)`-total coloring `restrictTotalColoring G W_iᶜ c` is not efficient (when `W_iᶜ` is
     nonempty).
   - Every edge `e ∈ E_i = edgeColorClass G c i` is disjoint from `W_i`, and `E_i` defines a
     perfect matching (`Subgraph.IsPerfectMatching`) on `G.induce W_iᶜ`.
   - Deleting `E_i` yields an `(h - 2, h - 3)`-biregular graph `G.deleteEdges E_i` (`degreeSet =
     {h - 2, h - 3}` when `V` is nonempty), and `(G.deleteEdges E_i).induce W_iᶜ` is
     `(h - 4)`-regular.
2. **Example 15 (`K_5`, `\label{joder!}`) and counterexamples to Theorem 14's false extra claims**:
   - `kFiveGraph` (`K_5`, `h = 6 > 4`, `4`-regular) has an efficient `5`-total coloring whose
     deletion `(K_5 \ E_0)[W_0ᶜ]` is connected and isomorphic to `cycleGraph 4` (which admits no
     efficient total coloring on any palette).
   - `kFiveFiveMinusMatching` (`K_{5,5} \ M`, `h = 6 > 4`, connected, `4`-regular, bipartite,
     extended girth `> 3`) admits an efficient `5`-total coloring such that `G \ E_0` remains
     bipartite (refuting item 2) and `(G \ E_0)[W_0ᶜ] ≃g cycleGraph 4 ⊕g cycleGraph 4` has two
     non-efficiently-colorable components each containing all four remaining colors `{1, 2, 3, 4}`
     (refuting item 1).
   - `twentyVertexSplitGraph` (`Q_3 ⊔ Q_3 + {w_0..w_3}` on `Fin 20`, `h = 6 > 4`, connected,
     `4`-regular, triangle-free) admits an efficient `5`-total coloring whose deletion `G[W_4ᶜ]` is
     disconnected (refuting connectedness of `G \ W_i`).
3. **Example 16 (`K_{2n+1}`)**: explicit efficient `(2n + 1)`-total coloring
   `oddCompleteTotalColoring n` of `completeGraph (ZMod (2 * n + 1))` with singleton color classes
   and exact parameter `h = 2 * n + 2`.

## Main declarations

- **Color classes & Theorem 14**: `colorClass`, `colorClass_def`, `mem_colorClass_iff`,
  `edgeColorClass`, `edgeColorClass_def`, `mem_edgeColorClass_iff`, `induceTotalGraphEmb`,
  `restrictTotalColoring`, `edgeColorClassSubgraph`, `isPerfectCode_colorClass`,
  `pairwiseDisjoint_colorClass`, `iUnion_colorClass`,
  `isRegularOfDegree_induce_compl_colorClass`, `colorable_totalGraph_induce_compl_colorClass`,
  `not_isEfficientTotalColoring_restrict_colorClass`, `disjoint_edgeColorClass_colorClass`,
  `isPerfectMatching_edgeColorClass`, `degree_deleteEdges_edgeColorClass`,
  `degreeSet_deleteEdges_edgeColorClass`, `isBiregular_deleteEdges_edgeColorClass`,
  `isRegularOfDegree_deleteEdges_induce_compl`.
- **Example 15 ($K_5$)**: `kFiveGraph`, `kFiveEfficientColoring`,
  `isEfficientTotalColoring_kFiveEfficientColoring`, `kFive_delete_iso_cycleFour`,
  `connected_kFive_delete`, `not_isEfficientTotalColoring_cycleGraph_four`.
- **Counterexamples**: `kFiveFiveMinusMatching`, `kFiveFiveEfficientColoring`,
  `isEfficientTotalColoring_kFiveFiveEfficientColoring`, `isBipartite_kFiveFive_deleteEdges`,
  `kFiveFive_delete_iso_sum_cycleFour`, `twentyVertexSplitGraph`, `twentyVertexEfficientColoring`,
  `isEfficientTotalColoring_twentyVertexEfficientColoring`,
  `not_connected_twentyVertex_induce_compl`.
- **Example 16 ($K_{2n+1}$)**: `oddCompleteTotalColoring`,
  `isEfficientTotalColoring_oddCompleteTotalColoring`, `colorClass_oddCompleteTotalColoring`,
  `isRegularOfDegree_completeGraph_zmod`, `oddComplete_erratum_h_ne`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 6 (`\label{prelim}`, lines 290–326): Theorem 14 (`\label{chi}`), Example 15
  (`\label{joder!}`), Example 16, and formal refutations of Theorem 14's three false claims.

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Color Classes, Induced Subgraphs, and Theorem 14 -/

section ColorClasses

variable {V α : Type*}

/-- The vertex color class `W_i = {v ∈ V | c (Sum.inl v) = i}` of a total coloring `c`. -/
def colorClass (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) : Set V :=
  {v : V | c (Sum.inl v) = i}

/-- Definitional unfolding of `colorClass`. -/
theorem colorClass_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) :
    colorClass G c i = {v : V | c (Sum.inl v) = i} := (rfl)

@[simp, grind =]
theorem mem_colorClass_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α} {i : α} {v : V} :
    v ∈ colorClass G c i ↔ c (Sum.inl v) = i := Iff.rfl

/-- Computable membership decidability for `colorClass`. -/
instance instDecidableMemColorClass [DecidableEq α] (G : SimpleGraph V)
    (c : G.totalGraph.Coloring α) (i : α) : DecidablePred (· ∈ colorClass G c i) :=
  fun v ↦ decidable_of_iff (c (Sum.inl v) = i) mem_colorClass_iff.symm

/-- The edge color class `E_i` of edges of `G` receiving color `i` under a total coloring `c`. -/
def edgeColorClass (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ he : e ∈ G.edgeSet, c (Sum.inr ⟨e, he⟩) = i}

/-- Definitional unfolding of `edgeColorClass`. -/
theorem edgeColorClass_def (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) :
    edgeColorClass G c i = {e : Sym2 V | ∃ he : e ∈ G.edgeSet, c (Sum.inr ⟨e, he⟩) = i} := (rfl)

@[simp, grind =]
theorem mem_edgeColorClass_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α} {i : α}
    {e : Sym2 V} :
    e ∈ edgeColorClass G c i ↔ ∃ he : e ∈ G.edgeSet, c (Sum.inr ⟨e, he⟩) = i := Iff.rfl

/-- Membership of an adjacent pair `s(u, v)` in `edgeColorClass G c i`. -/
theorem mk'_mem_edgeColorClass_iff {G : SimpleGraph V} {c : G.totalGraph.Coloring α} {i : α}
    {u v : V} (hadj : G.Adj u v) :
    s(u, v) ∈ edgeColorClass G c i ↔ c (Sum.inr ⟨s(u, v), (G.mem_edgeSet).mpr hadj⟩) = i := by
  simp [hadj]

/-- Every element of `edgeColorClass G c i` is an edge of `G`. -/
theorem edgeColorClass_subset_edgeSet (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) :
    edgeColorClass G c i ⊆ G.edgeSet :=
  fun _ ⟨he, _⟩ ↦ he

/-- Computable membership decidability for `edgeColorClass`. -/
instance instDecidableMemEdgeColorClass [DecidableEq α] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (c : G.totalGraph.Coloring α) (i : α) :
    DecidablePred (· ∈ edgeColorClass G c i) :=
  fun e ↦
    if he : e ∈ G.edgeSet then
      decidable_of_iff (c (Sum.inr ⟨e, he⟩) = i)
        ⟨fun h ↦ mem_edgeColorClass_iff.mpr ⟨he, h⟩,
          fun h ↦ let ⟨_, hc⟩ := mem_edgeColorClass_iff.mp h; hc⟩
    else
      isFalse fun h ↦ let ⟨he', _⟩ := mem_edgeColorClass_iff.mp h; he he'

private lemma sym2_map_subtype_val_injective {s : Set V} :
    Function.Injective (Sym2.map (Subtype.val : s → V)) := by
  intro e₁ e₂ hmap
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.coe_inj] at hmap ⊢
  exact hmap

private def induceEdgeMap (G : SimpleGraph V) (s : Set V)
    (e : (G.induce s).edgeSet) : G.edgeSet :=
  ⟨e.1.map Subtype.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    exact (G.mem_edgeSet).mpr ((G.mem_edgeSet).mp he)⟩

/-- Canonical induced graph embedding `(G.induce s).totalGraph ↪g G.totalGraph`. -/
def induceTotalGraphEmb (G : SimpleGraph V) (s : Set V) :
    (G.induce s).totalGraph ↪g G.totalGraph where
  toFun
    | Sum.inl v => Sum.inl v.1
    | Sum.inr e => Sum.inr (induceEdgeMap G s e)
  inj' := by
    rintro (v₁ | e₁) (v₂ | e₂) heq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · exact congrArg Sum.inr (Subtype.ext (sym2_map_subtype_val_injective
        (congrArg Subtype.val (Sum.inr.inj heq))))
  map_rel_iff' := by
    rintro (v₁ | e₁) (v₂ | e₂)
    · rfl
    · simp only [totalGraph_adj_inl_inr]
      change v₁.1 ∈ e₂.1.map Subtype.val ↔ v₁ ∈ e₂.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ Subtype.ext heq ▸ hu, fun hv ↦ ⟨v₁, hv, rfl⟩⟩
    · simp only [totalGraph_adj_inr_inl]
      change v₂.1 ∈ e₁.1.map Subtype.val ↔ v₂ ∈ e₁.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ Subtype.ext heq ▸ hu, fun hv ↦ ⟨v₂, hv, rfl⟩⟩
    · simp only [totalGraph_adj_inr_inr, ne_eq]
      change (induceEdgeMap G s e₁ ≠ induceEdgeMap G s e₂ ∧
          ∃ w : V, w ∈ e₁.1.map Subtype.val ∧ w ∈ e₂.1.map Subtype.val) ↔
        (e₁ ≠ e₂ ∧ ∃ v : s, v ∈ e₁.1 ∧ v ∈ e₂.1)
      refine and_congr ?_ ?_
      · exact ⟨fun hne heq ↦ hne (heq ▸ rfl), fun hne heq ↦
          hne (Subtype.ext (sym2_map_subtype_val_injective (congrArg Subtype.val heq)))⟩
      · simp only [Sym2.mem_map]
        refine ⟨?_, fun ⟨v, hv₁, hv₂⟩ ↦ ⟨v.1, ⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩⟩
        rintro ⟨_, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
        exact ⟨u₁, hu₁, Subtype.ext heq ▸ hu₂⟩

/-- Definitional expansion of `induceTotalGraphEmb` on vertices. -/
@[simp, grind =]
theorem induceTotalGraphEmb_inl (G : SimpleGraph V) (s : Set V) (v : s) :
    induceTotalGraphEmb G s (Sum.inl v) = Sum.inl v.1 := (rfl)

/-- Definitional expansion of `induceTotalGraphEmb` on edges. -/
@[simp, grind =]
theorem induceTotalGraphEmb_inr (G : SimpleGraph V) (s : Set V)
    (e : (G.induce s).edgeSet) :
    induceTotalGraphEmb G s (Sum.inr e) =
      Sum.inr ⟨e.1.map Subtype.val, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        exact (G.mem_edgeSet).mpr ((G.mem_edgeSet).mp he)⟩ := (rfl)

/-- Restriction of a total coloring `c : G.totalGraph.Coloring α` to an induced subgraph
`G.induce s`. -/
def restrictTotalColoring (G : SimpleGraph V) (s : Set V) (c : G.totalGraph.Coloring α) :
    (G.induce s).totalGraph.Coloring α :=
  c.comp (induceTotalGraphEmb G s).toHom

/-- Definitional unfolding of `restrictTotalColoring`. -/
theorem restrictTotalColoring_def (G : SimpleGraph V) (s : Set V)
    (c : G.totalGraph.Coloring α) :
    restrictTotalColoring G s c = c.comp (induceTotalGraphEmb G s).toHom := (rfl)

@[simp, grind =]
theorem restrictTotalColoring_inl (G : SimpleGraph V) (s : Set V)
    (c : G.totalGraph.Coloring α) (v : s) :
    restrictTotalColoring G s c (Sum.inl v) = c (Sum.inl v.1) := (rfl)

@[simp, grind =]
theorem restrictTotalColoring_inr (G : SimpleGraph V) (s : Set V)
    (c : G.totalGraph.Coloring α) (e : (G.induce s).edgeSet) :
    restrictTotalColoring G s c (Sum.inr e) =
      c (induceTotalGraphEmb G s (Sum.inr e)) := (rfl)

/-- The subgraph of `G.induce (colorClass G c i)ᶜ` spanned by the edges of `edgeColorClass G c i`.
-/
def edgeColorClassSubgraph (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) :
    (G.induce (colorClass G c i)ᶜ).Subgraph where
  verts := Set.univ
  Adj u v := G.Adj u.1 v.1 ∧ s(u.1, v.1) ∈ edgeColorClass G c i
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun {u v} h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩

/-- Definitional unfolding of `edgeColorClassSubgraph` vertices. -/
@[simp, grind =]
theorem edgeColorClassSubgraph_verts (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α) :
    (edgeColorClassSubgraph G c i).verts = Set.univ := (rfl)

/-- Definitional characterization of adjacency in `edgeColorClassSubgraph`. -/
@[simp, grind =]
theorem edgeColorClassSubgraph_adj (G : SimpleGraph V) (c : G.totalGraph.Coloring α) (i : α)
    {u v : ↑(colorClass G c i)ᶜ} :
    (edgeColorClassSubgraph G c i).Adj u v ↔
      G.Adj u.1 v.1 ∧ s(u.1, v.1) ∈ edgeColorClass G c i := Iff.rfl

end ColorClasses

section Theorem14

/-- Every vertex color class `colorClass G c i` of an efficient total coloring is a perfect code
(`SimpleGraph.IsPerfectCode`) of `G`. -/
theorem isPerfectCode_colorClass {V α : Type*} (G : SimpleGraph V) (c : G.totalGraph.Coloring α)
    (hc : IsEfficientTotalColoring G c) (i : α) : G.IsPerfectCode (colorClass G c i) := by
  rw [colorClass_def]
  exact hc.isPerfectCode_preimage i

/-- Distinct vertex color classes `colorClass G c i` are pairwise disjoint. -/
theorem pairwiseDisjoint_colorClass {V α : Type*} (G : SimpleGraph V)
    (c : G.totalGraph.Coloring α) :
    (Set.univ : Set α).PairwiseDisjoint (colorClass G c) := by
  intro i _ j _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hvi hvj
  exact hne ((mem_colorClass_iff.mp hvi).symm.trans (mem_colorClass_iff.mp hvj))

/-- The vertex color classes `colorClass G c i` cover `V`. -/
theorem iUnion_colorClass {V α : Type*} (G : SimpleGraph V) (c : G.totalGraph.Coloring α) :
    (⋃ i : α, colorClass G c i) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, mem_colorClass_iff, Set.mem_univ, iff_true]
  exact ⟨c (Sum.inl v), rfl⟩

/-- On a nonempty graph, every color class `colorClass G c i` of an efficient total coloring is
nonempty. -/
theorem colorClass_nonempty {V α : Type*} [Nonempty V] (G : SimpleGraph V)
    (c : G.totalGraph.Coloring α) (hc : IsEfficientTotalColoring G c) (i : α) :
    (colorClass G c i).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨u, _, hu⟩ := (hc v₀).surjOn (Set.mem_univ i)
  exact ⟨u, mem_colorClass_iff.mpr hu⟩

/-- On a nonempty graph with a nontrivial color palette, `(colorClass G c i)ᶜ` is nonempty. -/
theorem compl_colorClass_nonempty {V α : Type*} [Nonempty V] [Nontrivial α] (G : SimpleGraph V)
    (c : G.totalGraph.Coloring α) (hc : IsEfficientTotalColoring G c) (i : α) :
    (colorClass G c i)ᶜ.Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨w, hw⟩ := colorClass_nonempty G c hc j
  exact ⟨w, fun hwi ↦ hj ((mem_colorClass_iff.mp hw).symm.trans (mem_colorClass_iff.mp hwi))⟩

private lemma isRegularOfDegree_pred_fin {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {h : ℕ} (hh : 1 < h) {c : G.totalGraph.Coloring (Fin (h - 1))}
    (hc : IsEfficientTotalColoring G c) : G.IsRegularOfDegree (h - 2) := by
  have hreg := hc.isRegularOfDegree
  rw [Fintype.card_fin] at hreg
  have hsub : h - 1 - 1 = h - 2 := by omega
  simpa [hsub] using hreg

/-- In an efficient total coloring on `Fin (h - 1)` (`3 < h`), deleting `W_i = colorClass G c i`
yields an `(h - 3)`-regular induced subgraph `G.induce W_iᶜ`. -/
theorem isRegularOfDegree_induce_compl_colorClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {h : ℕ} (hh : 3 < h) {c : G.totalGraph.Coloring (Fin (h - 1))}
    (hc : IsEfficientTotalColoring G c) (i : Fin (h - 1)) :
    (G.induce (colorClass G c i)ᶜ).IsRegularOfDegree (h - 3) := by
  classical
  have hreg : G.IsRegularOfDegree (h - 2) := isRegularOfDegree_pred_fin (by omega) hc
  intro v
  obtain ⟨w₀, ⟨hw₀W, hadj₀⟩, hw₀uniq⟩ := (isPerfectCode_colorClass G c hc i).existsUnique_adj v.2
  have himg_eq :
      ((G.induce (colorClass G c i)ᶜ).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (G.neighborFinset v.1).erase w₀ := by
    ext u
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
      comap_adj, Function.Embedding.coe_subtype, Subtype.exists, Set.mem_compl_iff,
      exists_and_right, exists_eq_right, Finset.mem_erase]
    exact ⟨fun ⟨hu_not, hadj⟩ ↦ ⟨fun heq ↦ hu_not (heq ▸ hw₀W), hadj⟩,
      fun ⟨hne, hadj⟩ ↦ ⟨fun huW ↦ hne (hw₀uniq u ⟨huW, hadj⟩), hadj⟩⟩
  have hcard :
      ((G.induce (colorClass G c i)ᶜ).neighborFinset v).card =
        (G.neighborFinset v.1).card - 1 := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg_eq,
      Finset.card_erase_of_mem ((mem_neighborFinset G v.1 w₀).mpr hadj₀)]
  rw [← card_neighborFinset_eq_degree, hcard, card_neighborFinset_eq_degree, hreg v.1]
  omega

/-- The induced graph `G.induce (colorClass G c i)ᶜ` inherits an `(h - 1)`-total coloring from
`c`. -/
theorem colorable_totalGraph_induce_compl_colorClass {V : Type*} {G : SimpleGraph V} {h : ℕ}
    (c : G.totalGraph.Coloring (Fin (h - 1))) (i : Fin (h - 1)) :
    (G.induce (colorClass G c i)ᶜ).totalGraph.Colorable (h - 1) :=
  ⟨restrictTotalColoring G (colorClass G c i)ᶜ c⟩

/-- On a nonempty graph with `3 < h`, the restricted coloring `restrictTotalColoring` on
`G.induce (colorClass G c i)ᶜ` is never efficient (color `i` never appears on vertices of `W_iᶜ`).
-/
theorem not_isEfficientTotalColoring_restrict_colorClass {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {h : ℕ} (hh : 3 < h) {c : G.totalGraph.Coloring (Fin (h - 1))}
    (hc : IsEfficientTotalColoring G c) (i : Fin (h - 1)) :
    ¬ IsEfficientTotalColoring (G.induce (colorClass G c i)ᶜ)
        (restrictTotalColoring G (colorClass G c i)ᶜ c) := by
  have _ : Nontrivial (Fin (h - 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v₀, hv₀⟩ := compl_colorClass_nonempty G c hc i
  intro hceff
  obtain ⟨w, _, hw⟩ := (hceff ⟨v₀, hv₀⟩).surjOn (Set.mem_univ i)
  dsimp only at hw
  rw [restrictTotalColoring_inl, ← mem_colorClass_iff] at hw
  exact w.2 hw

/-- No `(h - 1)`-total coloring of `G.induce (colorClass G c i)ᶜ` can be efficient when `V` is
nonempty and `3 < h` (by regularity `h - 3 ≠ h - 2`). -/
theorem not_isEfficientTotalColoring_induce_compl_colorClass {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {h : ℕ} (hh : 3 < h)
    {c : G.totalGraph.Coloring (Fin (h - 1))} (hc : IsEfficientTotalColoring G c)
    (i : Fin (h - 1)) (c' : (G.induce (colorClass G c i)ᶜ).totalGraph.Coloring (Fin (h - 1))) :
    ¬ IsEfficientTotalColoring (G.induce (colorClass G c i)ᶜ) c' := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Nontrivial (Fin (h - 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v₀, hv₀⟩ := compl_colorClass_nonempty G c hc i
  intro hc'
  have hdeg1 := hc'.card_eq_degree_add_one ⟨v₀, hv₀⟩
  have hdeg2 := isRegularOfDegree_induce_compl_colorClass hh hc i ⟨v₀, hv₀⟩
  rw [Fintype.card_fin] at hdeg1
  omega

/-- Every color-`i` edge `e ∈ edgeColorClass G c i` is disjoint from `colorClass G c i`. -/
theorem disjoint_edgeColorClass_colorClass {V α : Type*} {G : SimpleGraph V}
    {c : G.totalGraph.Coloring α} {i : α} {e : Sym2 V} {v : V}
    (he : e ∈ edgeColorClass G c i) (hv : v ∈ colorClass G c i) : v ∉ e := by
  obtain ⟨hedge, hcol⟩ := mem_edgeColorClass_iff.mp he
  intro hmem
  exact c.valid ((totalGraph_adj_inl_inr).mpr hmem :
    G.totalGraph.Adj (Sum.inl v) (Sum.inr ⟨e, hedge⟩))
    ((mem_colorClass_iff.mp hv).trans hcol.symm)

/-- Every vertex `v ∉ colorClass G c i` has a unique incident edge in `edgeColorClass G c i`. -/
theorem existsUnique_adj_edgeColorClass {V : Type*} [Finite V] {G : SimpleGraph V}
    {h : ℕ} (hh : 1 < h) {c : G.totalGraph.Coloring (Fin (h - 1))}
    (hc : IsEfficientTotalColoring G c) {i : Fin (h - 1)} {v : V}
    (hv : v ∉ colorClass G c i) :
    ∃! w : V, G.Adj v w ∧ s(v, w) ∈ edgeColorClass G c i := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hreg : G.IsRegularOfDegree (h - 2) := isRegularOfDegree_pred_fin hh hc
  have hne_i : i ≠ c (Sum.inl v) := fun heq ↦ hv (mem_colorClass_iff.mpr heq.symm)
  let φ : G.neighborSet v → {j : Fin (h - 1) // j ≠ c (Sum.inl v)} := fun w ↦
    ⟨c (Sum.inr ⟨s(v, w.1), (G.mem_edgeSet).mpr w.2⟩), fun heq ↦
      c.valid ((totalGraph_adj_inl_inr).mpr (Sym2.mem_mk_left v w.1)) heq.symm⟩
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_contra hne
    have hne_edge :
        (⟨s(v, w₁.1), (G.mem_edgeSet).mpr w₁.2⟩ : G.edgeSet) ≠
          ⟨s(v, w₂.1), (G.mem_edgeSet).mpr w₂.2⟩ := by
      intro hedge
      have hsym : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val hedge
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hne (Subtype.ext hw)
      · exact G.ne_of_adj w₁.2 hw.symm
    exact c.valid ((totalGraph_adj_inr_inr).mpr
      ⟨hne_edge, v, Sym2.mem_mk_left v w₁.1, Sym2.mem_mk_left v w₂.1⟩) (congrArg Subtype.val heq)
  have hcard : Fintype.card (G.neighborSet v) =
      Fintype.card {j : Fin (h - 1) // j ≠ c (Sum.inl v)} := by
    rw [card_neighborSet_eq_degree, hreg v, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
    omega
  obtain ⟨w, hw⟩ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩).surjective ⟨i, hne_i⟩
  refine ⟨w.1, ⟨w.2, (mk'_mem_edgeColorClass_iff w.2).mpr (congrArg Subtype.val hw)⟩,
    fun w' ⟨hadj', he'⟩ ↦ ?_⟩
  have hφw' : φ ⟨w', hadj'⟩ = ⟨i, hne_i⟩ :=
    Subtype.ext ((mk'_mem_edgeColorClass_iff hadj').mp he')
  exact congrArg Subtype.val (hφ_inj (hφw'.trans hw.symm))

/-- In an efficient total coloring on `Fin (h - 1)` (`3 < h`), `edgeColorClass G c i` forms a
perfect matching (`SimpleGraph.Subgraph.IsPerfectMatching`) on `G.induce (colorClass G c i)ᶜ`. -/
theorem isPerfectMatching_edgeColorClass {V : Type*} [Finite V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 < h) {c : G.totalGraph.Coloring (Fin (h - 1))}
    (hc : IsEfficientTotalColoring G c) (i : Fin (h - 1)) :
    (edgeColorClassSubgraph G c i).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  obtain ⟨w, ⟨hadj, he⟩, hwuniq⟩ := existsUnique_adj_edgeColorClass (by omega) hc v.2
  have hw_not : w ∉ colorClass G c i := fun hwW ↦
    disjoint_edgeColorClass_colorClass he hwW (Sym2.mem_mk_right v.1 w)
  exact ⟨⟨w, hw_not⟩, ⟨hadj, he⟩, fun w' ⟨hadj', he'⟩ ↦ Subtype.ext (hwuniq w'.1 ⟨hadj', he'⟩)⟩

/-- In `G.deleteEdges (edgeColorClass G c i)`, every vertex `v ∈ colorClass G c i` retains degree
`h - 2`, while every vertex `v ∉ colorClass G c i` has degree `h - 3`. -/
theorem degree_deleteEdges_edgeColorClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 3 < h)
    {c : G.totalGraph.Coloring (Fin (h - 1))} (hc : IsEfficientTotalColoring G c)
    (i : Fin (h - 1)) (v : V) :
    (G.deleteEdges (edgeColorClass G c i)).degree v =
      if v ∈ colorClass G c i then h - 2 else h - 3 := by
  have hreg : G.IsRegularOfDegree (h - 2) := isRegularOfDegree_pred_fin (by omega) hc
  by_cases hv : v ∈ colorClass G c i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, ← hreg v]
    refine congrArg Finset.card ?_
    ext w
    simp only [mem_neighborFinset, deleteEdges_adj, and_iff_left_iff_imp]
    exact fun _ he ↦ disjoint_edgeColorClass_colorClass he hv (Sym2.mem_mk_left v w)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    obtain ⟨w₀, ⟨hadj₀, he₀⟩, hw₀uniq⟩ := existsUnique_adj_edgeColorClass (by omega) hc hv
    have hnf :
        (G.deleteEdges (edgeColorClass G c i)).neighborFinset v =
          (G.neighborFinset v).erase w₀ := by
      ext w
      simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_erase]
      exact ⟨fun ⟨hadj, hnot⟩ ↦ ⟨fun heq ↦ hnot (heq ▸ he₀), hadj⟩,
        fun ⟨hne, hadj⟩ ↦ ⟨hadj, fun he ↦ hne (hw₀uniq w ⟨hadj, he⟩)⟩⟩
    rw [← card_neighborFinset_eq_degree, hnf,
      Finset.card_erase_of_mem ((mem_neighborFinset G v w₀).mpr hadj₀),
      card_neighborFinset_eq_degree, hreg v]
    omega

/-- On a nonempty finite graph (`3 < h`), the degree set of `G.deleteEdges (edgeColorClass G c i)`
is `{h - 2, h - 3}`. -/
theorem degreeSet_deleteEdges_edgeColorClass {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 3 < h)
    {c : G.totalGraph.Coloring (Fin (h - 1))} (hc : IsEfficientTotalColoring G c)
    (i : Fin (h - 1)) :
    (G.deleteEdges (edgeColorClass G c i)).degreeSet = {h - 2, h - 3} := by
  have _ : Nontrivial (Fin (h - 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨v₁, hv₁⟩ := colorClass_nonempty G c hc i
  obtain ⟨v₂, hv₂⟩ := compl_colorClass_nonempty G c hc i
  ext d
  simp only [mem_degreeSet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    rw [degree_deleteEdges_edgeColorClass hh hc i v]
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨v₁, by rw [degree_deleteEdges_edgeColorClass hh hc i v₁,
        ite_eq_left_iff.mpr fun h ↦ absurd hv₁ h]⟩
    · exact ⟨v₂, by rw [degree_deleteEdges_edgeColorClass hh hc i v₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h hv₂]⟩

/-- On a nonempty finite graph (`3 < h`), `G.deleteEdges (edgeColorClass G c i)` is biregular
(`SimpleGraph.IsBiregular`) with degrees `h - 2` and `h - 3`. -/
theorem isBiregular_deleteEdges_edgeColorClass {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 3 < h)
    {c : G.totalGraph.Coloring (Fin (h - 1))} (hc : IsEfficientTotalColoring G c)
    (i : Fin (h - 1)) :
    (G.deleteEdges (edgeColorClass G c i)).IsBiregular := by
  rw [isBiregular_iff, degreeSet_deleteEdges_edgeColorClass hh hc i, Finset.card_pair (by omega)]

/-- Deleting both `W_i = colorClass G c i` and `E_i = edgeColorClass G c i` leaves an
`(h - 4)`-regular graph `((G.deleteEdges E_i).induce W_iᶜ)`. -/
theorem isRegularOfDegree_deleteEdges_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ} (hh : 3 < h)
    {c : G.totalGraph.Coloring (Fin (h - 1))} (hc : IsEfficientTotalColoring G c)
    (i : Fin (h - 1)) :
    ((G.deleteEdges (edgeColorClass G c i)).induce (colorClass G c i)ᶜ).IsRegularOfDegree
      (h - 4) := by
  have hind := isRegularOfDegree_induce_compl_colorClass hh hc i
  intro v
  obtain ⟨w₀, hw₀, hw₀uniq⟩ :=
    (Subgraph.isPerfectMatching_iff.mp (isPerfectMatching_edgeColorClass hh hc i)) v
  have hnf :
      ((G.deleteEdges (edgeColorClass G c i)).induce (colorClass G c i)ᶜ).neighborFinset v =
        ((G.induce (colorClass G c i)ᶜ).neighborFinset v).erase w₀ := by
    ext u
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj,
      Finset.mem_erase]
    exact ⟨fun ⟨hadj, hnot⟩ ↦ ⟨fun heq ↦ hnot (heq ▸ hw₀.2), hadj⟩,
      fun ⟨hne, hadj⟩ ↦ ⟨hadj, fun he ↦ hne (hw₀uniq u ⟨hadj, he⟩)⟩⟩
  rw [← card_neighborFinset_eq_degree, hnf,
    Finset.card_erase_of_mem ((mem_neighborFinset _ v w₀).mpr hw₀.1),
    card_neighborFinset_eq_degree, hind v]
  omega

end Theorem14

/-! ### 2. Example 15 ($K_5$) -/

section Example15

/-- The complete graph $K_5$ on `Fin 5` (Example 15, `\label{joder!}`). -/
@[expose] def kFiveGraph : SimpleGraph (Fin 5) := completeGraph (Fin 5)

/-- Definitional unfolding of `kFiveGraph`. -/
theorem kFiveGraph_def : kFiveGraph = completeGraph (Fin 5) := (rfl)

@[simp, grind =]
theorem kFiveGraph_adj {u v : Fin 5} : kFiveGraph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Computable decidability of adjacency in `kFiveGraph`. -/
instance instDecidableRelKFiveGraphAdj : DecidableRel kFiveGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) kFiveGraph_adj.symm

/-- `kFiveGraph` is `4`-regular (`h = 6 > 4`). -/
theorem isRegularOfDegree_kFiveGraph : kFiveGraph.IsRegularOfDegree 4 := by
  intro v; revert v; decide

/-- `kFiveGraph` is connected. -/
theorem connected_kFiveGraph : kFiveGraph.Connected := by
  rw [kFiveGraph_def]; exact connected_top

/-- Explicit `5`-color efficient total coloring of `K_5` from Example 15 (`\label{joder!}`):
vertex `v` has color `v`, and edge `s(u, v)` has color `3 * (u + v)` in `Fin 5`, assigning
`3, 4, 0, 1, 2, 1, 2, 3, 4, 0` to `01, 12, 23, 34, 40, 02, 13, 24, 30, 41`. -/
@[expose] def kFiveEfficientColoring : kFiveGraph.totalGraph.Coloring (Fin 5) :=
  let cV : kFiveGraph.Coloring (Fin 5) := Coloring.mk id (fun h ↦ h)
  let cE : kFiveGraph.EdgeLabeling (Fin 5) :=
    EdgeLabeling.mk (fun u v _ ↦ 3 * (u + v)) (fun u v _ ↦ by rw [add_comm])
  have hcE : kFiveGraph.IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change 3 * (v + w₁) = 3 * (v + w₂) at hcol
    revert v w₁ w₂ h₁ h₂ hcol; decide
  have hVE : ∀ v (e : kFiveGraph.edgeSet), v ∈ (e : Sym2 (Fin 5)) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    have he' : kFiveGraph.Adj a b := (kFiveGraph.mem_edgeSet).mp he
    change v ≠ 3 * (a + b)
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · revert v b he'; decide
    · revert a v he'; decide
  totalColoringOfVertexAndEdge kFiveGraph cV cE hcE hVE

@[simp, grind =]
theorem kFiveEfficientColoring_inl (v : Fin 5) :
    kFiveEfficientColoring (Sum.inl v) = v := (rfl)

/-- Value of `kFiveEfficientColoring` on edges of `kFiveGraph`. -/
theorem kFiveEfficientColoring_inr {u v : Fin 5} (h : kFiveGraph.Adj u v) :
    kFiveEfficientColoring (Sum.inr ⟨s(u, v), (kFiveGraph.mem_edgeSet).mpr h⟩) =
      3 * (u + v) := (rfl)

/-- `kFiveEfficientColoring` is an efficient total coloring of `K_5`. -/
theorem isEfficientTotalColoring_kFiveEfficientColoring :
    IsEfficientTotalColoring kFiveGraph kFiveEfficientColoring := by
  intro v
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · simpa [kFiveEfficientColoring_inl] using heq
  · refine ⟨a, ?_, rfl⟩
    rw [mem_closedNeighborSet, kFiveGraph_adj]
    exact (eq_or_ne a v).imp id Ne.symm

/-- Removing color `0` (`W_0 = {0}` and `E_0 = {s(2, 3), s(4, 1)}`) from `K_5` yields a graph
isomorphic to the `4`-cycle `cycleGraph 4`. -/
def kFive_delete_iso_cycleFour :
    ((kFiveGraph.deleteEdges (edgeColorClass kFiveGraph kFiveEfficientColoring 0)).induce
      (colorClass kFiveGraph kFiveEfficientColoring 0)ᶜ) ≃g cycleGraph 4 where
  toFun v := (![0, 0, 1, 3, 2] : Fin 5 → Fin 4) v.1
  invFun
    | 0 => ⟨1, by simp⟩
    | 1 => ⟨2, by simp⟩
    | 2 => ⟨4, by simp⟩
    | 3 => ⟨3, by simp⟩
  left_inv := by
    rintro ⟨v, hv⟩
    fin_cases v <;> first | exact False.elim (hv rfl) | rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_compl_iff, mem_colorClass_iff, kFiveEfficientColoring_inl] at hu hv
    simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj]
    have hedge : ∀ {a b : Fin 5}, kFiveGraph.Adj a b →
        (s(a, b) ∈ edgeColorClass kFiveGraph kFiveEfficientColoring 0 ↔ 3 * (a + b) = 0) :=
      fun h ↦ by rw [mk'_mem_edgeColorClass_iff h, kFiveEfficientColoring_inr h]
    rw [and_congr_right fun hadj ↦ not_congr (hedge hadj), kFiveGraph_adj]
    have hdec :
        ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 →
          ((cycleGraph 4).Adj ((![0, 0, 1, 3, 2] : Fin 5 → Fin 4) a)
              ((![0, 0, 1, 3, 2] : Fin 5 → Fin 4) b) ↔
            a ≠ b ∧ 3 * (a + b) ≠ 0) := by
      decide
    exact hdec u v hu hv

/-- In `K_5` (`h = 6 > 4`), `(K_5 \ E_0)[W_0ᶜ]` has a sole connected component (`≃g cycleGraph 4`),
contradicting the claim in Theorem 14's proof that removing `E_i` disconnects `G \ W_i`. -/
theorem connected_kFive_delete :
    ((kFiveGraph.deleteEdges (edgeColorClass kFiveGraph kFiveEfficientColoring 0)).induce
      (colorClass kFiveGraph kFiveEfficientColoring 0)ᶜ).Connected :=
  (kFive_delete_iso_cycleFour.symm.connected_iff).mp (connected_cycleGraph_add_one (n := 3))

/-- The `4`-cycle `cycleGraph 4` admits no efficient total coloring on any palette `α` (since any
color class is a perfect code, contradicting `not_isPerfectCode_cycleGraph_four`). -/
theorem not_isEfficientTotalColoring_cycleGraph_four {α : Type*}
    (c : (cycleGraph 4).totalGraph.Coloring α) :
    ¬ IsEfficientTotalColoring (cycleGraph 4) c :=
  fun hc ↦ not_isPerfectCode_cycleGraph_four _ (hc.isPerfectCode_preimage (c (Sum.inl 0)))

/-- Consequently, `((kFiveGraph.deleteEdges (edgeColorClass ... 0)).induce ...)` admits no
efficient total coloring on any palette `α` (refuting Example 15's claim that its restricted
coloring in `{1, 2, 3, 4}` is efficient, and refuting Theorem 14 item 1). -/
theorem not_isEfficientTotalColoring_kFive_delete {α : Type*}
    (c : ((kFiveGraph.deleteEdges (edgeColorClass kFiveGraph kFiveEfficientColoring 0)).induce
      (colorClass kFiveGraph kFiveEfficientColoring 0)ᶜ).totalGraph.Coloring α) :
    ¬ IsEfficientTotalColoring
      ((kFiveGraph.deleteEdges (edgeColorClass kFiveGraph kFiveEfficientColoring 0)).induce
        (colorClass kFiveGraph kFiveEfficientColoring 0)ᶜ) c := by
  intro hc
  refine not_isEfficientTotalColoring_cycleGraph_four
    (c.comp kFive_delete_iso_cycleFour.symm.totalGraph.toHom) fun v ↦ ?_
  have hbij := hc (kFive_delete_iso_cycleFour.symm v)
  rw [← kFive_delete_iso_cycleFour.symm.image_closedNeighborSet v] at hbij
  exact hbij.comp (kFive_delete_iso_cycleFour.symm.injective.injOn.bijOn_image)

end Example15

/-! ### 3. Counterexample: $K_{5,5} \setminus M$ (Bipartite, Girth 4, $h = 6$) -/

section KFiveFiveCounterexample

/-- The `4`-regular bipartite graph $K_{5,5} \setminus M$ on `Fin 5 ⊕ Fin 5` (`h = 6 > 4`). -/
@[expose] def kFiveFiveMinusMatching : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj
    | Sum.inl r, Sum.inr s => r ≠ s
    | Sum.inr s, Sum.inl r => r ≠ s
    | _, _ => False
  symm := ⟨by rintro (r₁ | s₁) (r₂ | s₂) h <;> simp_all⟩
  loopless := ⟨by rintro (r | s) h <;> exact h⟩

/-- Definitional characterization of adjacency in `kFiveFiveMinusMatching`. -/
theorem kFiveFiveMinusMatching_def (u v : Fin 5 ⊕ Fin 5) :
    kFiveFiveMinusMatching.Adj u v ↔
      (∃ r s, u = Sum.inl r ∧ v = Sum.inr s ∧ r ≠ s) ∨
        (∃ r s, u = Sum.inr s ∧ v = Sum.inl r ∧ r ≠ s) := by
  rcases u with r | s <;> rcases v with r' | s' <;> simp [kFiveFiveMinusMatching]

@[simp, grind =]
theorem kFiveFiveMinusMatching_adj_inl_inr {r s : Fin 5} :
    kFiveFiveMinusMatching.Adj (Sum.inl r) (Sum.inr s) ↔ r ≠ s := Iff.rfl

@[simp, grind =]
theorem kFiveFiveMinusMatching_adj_inr_inl {s r : Fin 5} :
    kFiveFiveMinusMatching.Adj (Sum.inr s) (Sum.inl r) ↔ r ≠ s := Iff.rfl

@[simp, grind =]
theorem kFiveFiveMinusMatching_adj_inl_inl {r₁ r₂ : Fin 5} :
    kFiveFiveMinusMatching.Adj (Sum.inl r₁) (Sum.inl r₂) ↔ False := Iff.rfl

@[simp, grind =]
theorem kFiveFiveMinusMatching_adj_inr_inr {s₁ s₂ : Fin 5} :
    kFiveFiveMinusMatching.Adj (Sum.inr s₁) (Sum.inr s₂) ↔ False := Iff.rfl

/-- Computable decidability of adjacency in `kFiveFiveMinusMatching`. -/
instance instDecidableRelKFiveFiveMinusMatchingAdj :
    DecidableRel kFiveFiveMinusMatching.Adj := by
  rintro (r₁ | s₁) (r₂ | s₂)
  · exact isFalse (kFiveFiveMinusMatching_adj_inl_inl.mp)
  · exact decidable_of_iff (r₁ ≠ s₂) kFiveFiveMinusMatching_adj_inl_inr.symm
  · exact decidable_of_iff (r₂ ≠ s₁) kFiveFiveMinusMatching_adj_inr_inl.symm
  · exact isFalse (kFiveFiveMinusMatching_adj_inr_inr.mp)

/-- `kFiveFiveMinusMatching` is `4`-regular (`h = 6 > 4`). -/
theorem isRegularOfDegree_kFiveFiveMinusMatching :
    kFiveFiveMinusMatching.IsRegularOfDegree 4 := by
  rintro (r | s)
  · revert r; decide
  · revert s; decide

/-- `kFiveFiveMinusMatching` is connected. -/
theorem connected_kFiveFiveMinusMatching : kFiveFiveMinusMatching.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have r02 : kFiveFiveMinusMatching.Reachable (Sum.inl 0) (Sum.inr 2) := Adj.reachable (by decide)
  have r01 : kFiveFiveMinusMatching.Reachable (Sum.inl 0) (Sum.inr 1) := Adj.reachable (by decide)
  have r2 : kFiveFiveMinusMatching.Reachable (Sum.inl 0) (Sum.inl 2) :=
    r01.trans (Adj.reachable (by decide))
  have hcover : ∀ x : Fin 5 ⊕ Fin 5,
      x = Sum.inl 0 ∨ kFiveFiveMinusMatching.Adj (Sum.inl 0) x ∨
        kFiveFiveMinusMatching.Adj (Sum.inr 2) x ∨ kFiveFiveMinusMatching.Adj (Sum.inr 1) x ∨
        kFiveFiveMinusMatching.Adj (Sum.inl 2) x := by
    decide
  have h0 : ∀ x : Fin 5 ⊕ Fin 5, kFiveFiveMinusMatching.Reachable (Sum.inl 0) x := by
    intro x
    rcases hcover x with rfl | h | h | h | h
    · exact Reachable.refl _
    · exact Adj.reachable h
    · exact r02.trans (Adj.reachable h)
    · exact r01.trans (Adj.reachable h)
    · exact r2.trans (Adj.reachable h)
  exact (h0 u).symm.trans (h0 v)

/-- `kFiveFiveMinusMatching` is bipartite. -/
theorem isBipartite_kFiveFiveMinusMatching : kFiveFiveMinusMatching.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) ?_⟩
  rintro (r₁ | s₁) (r₂ | s₂) hadj
  · exact False.elim (kFiveFiveMinusMatching_adj_inl_inl.mp hadj)
  · simp
  · simp
  · exact False.elim (kFiveFiveMinusMatching_adj_inr_inr.mp hadj)

/-- `kFiveFiveMinusMatching` has extended girth strictly greater than `3`. -/
theorem three_lt_egirth_kFiveFiveMinusMatching :
    (3 : ℕ∞) < kFiveFiveMinusMatching.egirth :=
  isBipartite_three_lt_egirth isBipartite_kFiveFiveMinusMatching

/-- Computable edge-color function for $K_{5,5} \setminus M$: `3 * r - 2 * s` on `s(inl r, inr s)`.
-/
@[expose] def kFiveFiveEdgeAux : Fin 5 ⊕ Fin 5 → Fin 5 ⊕ Fin 5 → Fin 5
  | Sum.inl r, Sum.inr s => 3 * r - 2 * s
  | Sum.inr s, Sum.inl r => 3 * r - 2 * s
  | _, _ => 0

/-- Explicit `5`-color efficient total coloring of $K_{5,5} \setminus M$: `Sum.inl r ↦ r`,
`Sum.inr s ↦ s`, and edge `s(inl r, inr s) ↦ 3 * r - 2 * s` in `Fin 5`. -/
@[expose] def kFiveFiveEfficientColoring : kFiveFiveMinusMatching.totalGraph.Coloring (Fin 5) :=
  let cV : kFiveFiveMinusMatching.Coloring (Fin 5) :=
    Coloring.mk (Sum.elim id id) (by
      rintro (r₁ | s₁) (r₂ | s₂) hadj
      · exact False.elim (kFiveFiveMinusMatching_adj_inl_inl.mp hadj)
      · exact hadj
      · exact Ne.symm hadj
      · exact False.elim (kFiveFiveMinusMatching_adj_inr_inr.mp hadj))
  let cE : kFiveFiveMinusMatching.EdgeLabeling (Fin 5) :=
    EdgeLabeling.mk (fun u v _ ↦ kFiveFiveEdgeAux u v)
      (fun u v _ ↦ by rcases u with r₁ | s₁ <;> rcases v with r₂ | s₂ <;> rfl)
  have hcE : kFiveFiveMinusMatching.IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change kFiveFiveEdgeAux v w₁ = kFiveFiveEdgeAux v w₂ at hcol
    revert v w₁ w₂ h₁ h₂ hcol; decide
  have hVE :
      ∀ v (e : kFiveFiveMinusMatching.edgeSet),
        v ∈ (e : Sym2 (Fin 5 ⊕ Fin 5)) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    have he' : kFiveFiveMinusMatching.Adj a b := (kFiveFiveMinusMatching.mem_edgeSet).mp he
    change Sum.elim id id v ≠ kFiveFiveEdgeAux a b
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · revert v b he'; decide
    · revert a v he'; decide
  totalColoringOfVertexAndEdge kFiveFiveMinusMatching cV cE hcE hVE

@[simp, grind =]
theorem kFiveFiveEfficientColoring_inl (v : Fin 5 ⊕ Fin 5) :
    kFiveFiveEfficientColoring (Sum.inl v) = Sum.elim id id v := (rfl)

@[simp, grind =]
theorem kFiveFiveEfficientColoring_inr {r s : Fin 5}
    (h : kFiveFiveMinusMatching.Adj (Sum.inl r) (Sum.inr s)) :
    kFiveFiveEfficientColoring
      (Sum.inr ⟨s(Sum.inl r, Sum.inr s), (kFiveFiveMinusMatching.mem_edgeSet).mpr h⟩) =
      3 * r - 2 * s := (rfl)

/-- `kFiveFiveEfficientColoring` is an efficient total coloring of `kFiveFiveMinusMatching`. -/
theorem isEfficientTotalColoring_kFiveFiveEfficientColoring :
    IsEfficientTotalColoring kFiveFiveMinusMatching kFiveFiveEfficientColoring := by
  intro v
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · rw [mem_closedNeighborSet] at hw₁ hw₂
    simp only [kFiveFiveEfficientColoring_inl] at heq
    revert v w₁ w₂ hw₁ hw₂ heq; decide
  · simp only [Set.mem_image, mem_closedNeighborSet, kFiveFiveEfficientColoring_inl]
    revert v a; decide

/-- **Refutation of Theorem 14 item 2**: deleting the color-`0` edges `E_0` from
$K_{5,5} \setminus M$ yields a graph that is still **bipartite** (contradicting "non-bipartite",
even with `h = 6 > 4` even and `(3 : ℕ∞) < egirth`). -/
theorem isBipartite_kFiveFive_deleteEdges :
    (kFiveFiveMinusMatching.deleteEdges
      (edgeColorClass kFiveFiveMinusMatching kFiveFiveEfficientColoring 0)).IsBipartite :=
  isBipartite_kFiveFiveMinusMatching.of_hom (Hom.ofLE (deleteEdges_le _))

private def kFiveFiveMap : Fin 5 ⊕ Fin 5 → Fin 4 ⊕ Fin 4
  | Sum.inl 1 => Sum.inl 0
  | Sum.inr 2 => Sum.inl 1
  | Sum.inl 4 => Sum.inl 2
  | Sum.inr 3 => Sum.inl 3
  | Sum.inl 2 => Sum.inr 0
  | Sum.inr 1 => Sum.inr 1
  | Sum.inl 3 => Sum.inr 2
  | Sum.inr 4 => Sum.inr 3
  | _ => Sum.inl 0

private def kFiveFiveDeletedComplEquiv :
    ↑(colorClass kFiveFiveMinusMatching kFiveFiveEfficientColoring 0)ᶜ ≃ Fin 4 ⊕ Fin 4 where
  toFun v := kFiveFiveMap v.1
  invFun
    | Sum.inl 0 => ⟨Sum.inl 1, by simp⟩
    | Sum.inl 1 => ⟨Sum.inr 2, by simp⟩
    | Sum.inl 2 => ⟨Sum.inl 4, by simp⟩
    | Sum.inl 3 => ⟨Sum.inr 3, by simp⟩
    | Sum.inr 0 => ⟨Sum.inl 2, by simp⟩
    | Sum.inr 1 => ⟨Sum.inr 1, by simp⟩
    | Sum.inr 2 => ⟨Sum.inl 3, by simp⟩
    | Sum.inr 3 => ⟨Sum.inr 4, by simp⟩
  left_inv := by
    rintro ⟨r | s, h⟩
    · fin_cases r <;> first | exact False.elim (h rfl) | rfl
    · fin_cases s <;> first | exact False.elim (h rfl) | rfl
  right_inv := by
    rintro (a | b) <;> [fin_cases a; fin_cases b] <;> rfl

/-- In $K_{5,5} \setminus M$ (`h = 6 > 4`, girth `4`), deleting `W_0` and `E_0` gives the disjoint
union `cycleGraph 4 ⊕g cycleGraph 4` of two `4`-cycles. -/
def kFiveFive_delete_iso_sum_cycleFour :
    ((kFiveFiveMinusMatching.deleteEdges
      (edgeColorClass kFiveFiveMinusMatching kFiveFiveEfficientColoring 0)).induce
      (colorClass kFiveFiveMinusMatching kFiveFiveEfficientColoring 0)ᶜ) ≃g
      (cycleGraph 4 ⊕g cycleGraph 4) where
  toEquiv := kFiveFiveDeletedComplEquiv
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_compl_iff, mem_colorClass_iff, kFiveFiveEfficientColoring_inl] at hu hv
    simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj]
    have hedge : ∀ {a b : Fin 5 ⊕ Fin 5}, kFiveFiveMinusMatching.Adj a b →
        (s(a, b) ∈ edgeColorClass kFiveFiveMinusMatching kFiveFiveEfficientColoring 0 ↔
          kFiveFiveEdgeAux a b = 0) :=
      fun hab ↦ by rw [mk'_mem_edgeColorClass_iff hab]; rfl
    rw [and_congr_right fun hadj ↦ not_congr (hedge hadj)]
    have hdec :
        ∀ a b : Fin 5 ⊕ Fin 5, Sum.elim id id a ≠ 0 → Sum.elim id id b ≠ 0 →
          ((cycleGraph 4 ⊕g cycleGraph 4).Adj (kFiveFiveMap a) (kFiveFiveMap b) ↔
            kFiveFiveMinusMatching.Adj a b ∧ kFiveFiveEdgeAux a b ≠ 0) := by
      decide
    exact hdec u v hu hv

/-- **Refutation of Theorem 14 item 1**: in `(K_{5,5} \ M \ E_0)[W_0ᶜ] ≃g C_4 ⊕g C_4`, neither
`C_4` component admits any efficient total coloring (since `3 ∤ 4`), and every remaining color
`j ∈ ({1, 2, 3, 4} : Finset (Fin 5))` occurs on both a vertex and an edge of the first `C_4`
component (contradicting the claim that each component drops a color `j ≠ 0`). -/
theorem kFiveFive_delete_refutes_item_one :
    (∀ {α : Type*} (c : (cycleGraph 4).totalGraph.Coloring α),
      ¬ IsEfficientTotalColoring (cycleGraph 4) c) ∧
    (∀ j : Fin 5, j ≠ 0 →
      (∃ x ∈ ({Sum.inl 1, Sum.inr 2, Sum.inl 4, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)),
        kFiveFiveEfficientColoring (Sum.inl x) = j) ∧
      (∃ x ∈ ({Sum.inl 1, Sum.inr 2, Sum.inl 4, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)),
        ∃ y ∈ ({Sum.inl 1, Sum.inr 2, Sum.inl 4, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)),
          ∃ h : kFiveFiveMinusMatching.Adj x y,
            kFiveFiveEfficientColoring
              (Sum.inr ⟨s(x, y), (kFiveFiveMinusMatching.mem_edgeSet).mpr h⟩) = j)) := by
  refine ⟨fun c ↦ not_isEfficientTotalColoring_cycleGraph_four c, fun j hj ↦ ?_⟩
  fin_cases j
  · exact False.elim (hj rfl)
  · exact ⟨⟨Sum.inl 1, by simp, rfl⟩,
      ⟨Sum.inl 4, by simp, Sum.inr 3, by simp, by decide, by decide⟩⟩
  · exact ⟨⟨Sum.inr 2, by simp, rfl⟩,
      ⟨Sum.inr 3, by simp, Sum.inl 1, by simp, by decide, by decide⟩⟩
  · exact ⟨⟨Sum.inr 3, by simp, rfl⟩,
      ⟨Sum.inr 2, by simp, Sum.inl 4, by simp, by decide, by decide⟩⟩
  · exact ⟨⟨Sum.inl 4, by simp, rfl⟩,
      ⟨Sum.inl 1, by simp, Sum.inr 2, by simp, by decide, by decide⟩⟩

end KFiveFiveCounterexample

/-! ### 4. Counterexample: 20-Vertex Split Graph $Q_3 \sqcup Q_3 + \{w_0,\dots,w_3\}$ -/

section TwentyVertexCounterexample

/-- Computable adjacency helper for `twentyVertexSplitGraph`. -/
@[expose] def twentyVertexAdjAux (a b : ℕ) : Bool :=
  if b < 8 then
    a < b && ((a ^^^ b) == 1 || (a ^^^ b) == 2 || (a ^^^ b) == 4)
  else if 8 ≤ a && b < 16 then
    a < b && (((a - 8) ^^^ (b - 8)) == 1 || ((a - 8) ^^^ (b - 8)) == 2 ||
      ((a - 8) ^^^ (b - 8)) == 4)
  else if b == 16 then a == 0 || a == 6 || a == 10 || a == 12
  else if b == 17 then a == 1 || a == 7 || a == 11 || a == 13
  else if b == 18 then a == 2 || a == 4 || a == 8 || a == 14
  else if b == 19 then a == 3 || a == 5 || a == 9 || a == 15
  else false

/-- Connected `4`-regular triangle-free `20`-vertex graph `Q_3 ⊔ Q_3 + {w_0..w_3}` (`h = 6 > 4`)
whose removal of the color-`4` class disconnects the two `3`-cubes `0..7` and `8..15`. -/
@[expose] def twentyVertexSplitGraph : SimpleGraph (Fin 20) where
  Adj u v := twentyVertexAdjAux (min u.val v.val) (max u.val v.val) = true
  symm := ⟨fun u v h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have hfalse : twentyVertexAdjAux u.val u.val = false := by revert u; decide
    simp only [min_self, max_self, hfalse, Bool.false_eq_true] at h⟩

/-- Definitional unfolding of `twentyVertexSplitGraph` adjacency. -/
theorem twentyVertexSplitGraph_def (u v : Fin 20) :
    twentyVertexSplitGraph.Adj u v ↔
      twentyVertexAdjAux (min u.val v.val) (max u.val v.val) = true := Iff.rfl

@[simp, grind =]
theorem twentyVertexSplitGraph_adj {u v : Fin 20} :
    twentyVertexSplitGraph.Adj u v ↔
      twentyVertexAdjAux (min u.val v.val) (max u.val v.val) = true := Iff.rfl

/-- Computable decidability of adjacency in `twentyVertexSplitGraph`. -/
instance instDecidableRelTwentyVertexSplitGraphAdj :
    DecidableRel twentyVertexSplitGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (twentyVertexAdjAux (min u.val v.val) (max u.val v.val) = true)
    twentyVertexSplitGraph_adj.symm

/-- `twentyVertexSplitGraph` is `4`-regular (`h = 6 > 4`). -/
theorem isRegularOfDegree_twentyVertexSplitGraph :
    twentyVertexSplitGraph.IsRegularOfDegree 4 := by
  intro v; revert v; decide

/-- `twentyVertexSplitGraph` is connected. -/
theorem connected_twentyVertexSplitGraph : twentyVertexSplitGraph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have r01 : twentyVertexSplitGraph.Reachable 0 1 := Adj.reachable (by decide)
  have r02 : twentyVertexSplitGraph.Reachable 0 2 := Adj.reachable (by decide)
  have r03 : twentyVertexSplitGraph.Reachable 0 3 := r01.trans (Adj.reachable (by decide))
  have r016 : twentyVertexSplitGraph.Reachable 0 16 := Adj.reachable (by decide)
  have r010 : twentyVertexSplitGraph.Reachable 0 10 := r016.trans (Adj.reachable (by decide))
  have r012 : twentyVertexSplitGraph.Reachable 0 12 := r016.trans (Adj.reachable (by decide))
  have r011 : twentyVertexSplitGraph.Reachable 0 11 := r010.trans (Adj.reachable (by decide))
  have hcover : ∀ x : Fin 20,
      ∃ y ∈ ({0, 1, 2, 3, 16, 10, 12, 11} : Finset (Fin 20)),
        x = y ∨ twentyVertexSplitGraph.Adj y x := by
    decide
  have h0 : ∀ x : Fin 20, twentyVertexSplitGraph.Reachable 0 x := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hcover x
    have hy0 : twentyVertexSplitGraph.Reachable 0 y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl 0
      · exact r01
      · exact r02
      · exact r03
      · exact r016
      · exact r010
      · exact r012
      · exact r011
    rcases hxy with rfl | hadj
    · exact hy0
    · exact hy0.trans (Adj.reachable hadj)
  exact (h0 u).symm.trans (h0 v)

/-- `twentyVertexSplitGraph` is triangle-free, i.e., `(3 : ℕ∞) < twentyVertexSplitGraph.egirth`. -/
theorem three_lt_egirth_twentyVertexSplitGraph :
    (3 : ℕ∞) < twentyVertexSplitGraph.egirth := by
  rw [three_lt_egirth_iff_forall_adj]; decide

/-- Vertex coloring `[0,1,2,3,3,2,1,0, 0,1,2,3,3,2,1,0, 4,4,4,4]` on `twentyVertexSplitGraph`. -/
@[expose] def splitVertexColor (v : Fin 20) : Fin 5 :=
  match v.val with
  | 0 | 7 | 8 | 15 => 0
  | 1 | 6 | 9 | 14 => 1
  | 2 | 5 | 10 | 13 => 2
  | 3 | 4 | 11 | 12 => 3
  | _ => 4

/-- Edge-color function on the `40` edges of `twentyVertexSplitGraph`. -/
@[expose] def splitEdgeColorAux (a b : ℕ) : Fin 5 :=
  if b < 16 then
    let x := a % 8; let y := b % 8
    if x ^^^ y == 4 then 4
    else match x, y with
      | 0, 1 | 4, 6 | 1, 3 => if (x == 0 && y == 1) then 2 else 0
      | 2, 3 | 4, 5 => 1
      | 0, 2 | 5, 7 => 3
      | 6, 7 => 2
      | _, _ => 0
  else match a, b with
    | 10, 16 | 13, 17 | 2, 18 | 5, 19 => 0
    | 0, 16 | 7, 17 | 8, 18 | 15, 19 => 1
    | 12, 16 | 11, 17 | 4, 18 | 3, 19 => 2
    | 6, 16 | 1, 17 | 14, 18 | 9, 19 => 3
    | _, _ => 0

/-- Explicit `5`-color efficient total coloring of `twentyVertexSplitGraph`: vertex colors
`[0,1,2,3,3,2,1,0, 0,1,2,3,3,2,1,0, 4,4,4,4]` and explicit proper edge coloring on its `40` edges.
-/
@[expose] def twentyVertexEfficientColoring :
    twentyVertexSplitGraph.totalGraph.Coloring (Fin 5) :=
  let cV : twentyVertexSplitGraph.Coloring (Fin 5) :=
    Coloring.mk splitVertexColor (by decide)
  let cE : twentyVertexSplitGraph.EdgeLabeling (Fin 5) :=
    EdgeLabeling.mk
      (fun u v _ ↦ splitEdgeColorAux (min u.val v.val) (max u.val v.val))
      (fun u v _ ↦ by rw [min_comm, max_comm])
  have hcE : twentyVertexSplitGraph.IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change splitEdgeColorAux (min v.val w₁.val) (max v.val w₁.val) =
      splitEdgeColorAux (min v.val w₂.val) (max v.val w₂.val) at hcol
    revert v w₁ w₂ h₁ h₂ hcol; decide
  have hVE :
      ∀ v (e : twentyVertexSplitGraph.edgeSet), v ∈ (e : Sym2 (Fin 20)) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    have he' : twentyVertexSplitGraph.Adj a b := (twentyVertexSplitGraph.mem_edgeSet).mp he
    change splitVertexColor v ≠ splitEdgeColorAux (min a.val b.val) (max a.val b.val)
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · revert v b he'; decide
    · revert a v he'; decide
  totalColoringOfVertexAndEdge twentyVertexSplitGraph cV cE hcE hVE

@[simp, grind =]
theorem twentyVertexEfficientColoring_inl (v : Fin 20) :
    twentyVertexEfficientColoring (Sum.inl v) = splitVertexColor v := (rfl)

/-- Value of `twentyVertexEfficientColoring` on edges of `twentyVertexSplitGraph`. -/
theorem twentyVertexEfficientColoring_inr {u v : Fin 20} (h : twentyVertexSplitGraph.Adj u v) :
    twentyVertexEfficientColoring
      (Sum.inr ⟨s(u, v), (twentyVertexSplitGraph.mem_edgeSet).mpr h⟩) =
      splitEdgeColorAux (min u.val v.val) (max u.val v.val) := (rfl)

/-- `twentyVertexEfficientColoring` is an efficient total coloring of `twentyVertexSplitGraph`. -/
theorem isEfficientTotalColoring_twentyVertexEfficientColoring :
    IsEfficientTotalColoring twentyVertexSplitGraph twentyVertexEfficientColoring := by
  intro v
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun a _ ↦ ?_⟩
  · rw [mem_closedNeighborSet] at hw₁ hw₂
    simp only [twentyVertexEfficientColoring_inl] at heq
    revert v w₁ w₂ hw₁ hw₂ heq; decide
  · simp only [Set.mem_image, mem_closedNeighborSet, twentyVertexEfficientColoring_inl]
    revert v a; decide

/-- **Refutation of connectedness of `G \ W_i` in Theorem 14**: removing `W_4 = {16, 17, 18, 19}`
from `twentyVertexSplitGraph` leaves `0` and `8` in disconnected components, so
`twentyVertexSplitGraph.induce (colorClass ... 4)ᶜ` is disconnected. -/
theorem not_connected_twentyVertex_induce_compl :
    ¬ (twentyVertexSplitGraph.induce
      (colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ).Connected := by
  intro hconn
  have h0 : (0 : Fin 20) ∈
      (colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ := by
    rw [Set.mem_compl_iff, mem_colorClass_iff, twentyVertexEfficientColoring_inl]; decide
  have h8 : (8 : Fin 20) ∈
      (colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ := by
    rw [Set.mem_compl_iff, mem_colorClass_iff, twentyVertexEfficientColoring_inl]; decide
  obtain ⟨w⟩ := hconn ⟨0, h0⟩ ⟨8, h8⟩
  have hlt16 : ∀ x : Fin 20, splitVertexColor x ≠ 4 → x.val < 16 := by decide
  have hno : ∀ a b : Fin 20, a.val < 8 → b.val < 16 →
      twentyVertexSplitGraph.Adj a b → b.val < 8 := by decide
  have hstep :
      ∀ {a b : ↑(colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ},
        (twentyVertexSplitGraph.induce
          (colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ).Adj a b →
          a.1.val < 8 → b.1.val < 8 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj ha8
    rw [Set.mem_compl_iff, mem_colorClass_iff, twentyVertexEfficientColoring_inl] at hb
    exact hno a b ha8 (hlt16 b hb) hadj
  have hwalk :
      ∀ {a b : ↑(colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ},
        (twentyVertexSplitGraph.induce
          (colorClass twentyVertexSplitGraph twentyVertexEfficientColoring 4)ᶜ).Walk a b →
          a.1.val < 8 → b.1.val < 8 := by
    intro a b walk
    induction walk with
    | nil => exact id
    | cons hadj _ ih => exact fun h ↦ ih (hstep hadj h)
  exact absurd (hwalk w (by decide : (0 : Fin 20).val < 8)) (by decide : ¬ (8 : Fin 20).val < 8)

end TwentyVertexCounterexample

/-! ### 5. Example 16 ($K_{2n+1}$) -/

section Example16

private lemma two_mul_add_one_zmod (n : ℕ) :
    (2 : ZMod (2 * n + 1)) * (n + 1 : ZMod (2 * n + 1)) = 1 := by
  have h2n : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self (2 * n + 1)
  calc
    (2 : ZMod (2 * n + 1)) * (n + 1 : ZMod (2 * n + 1))
        = ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) + 1 := by push_cast; ring
    _ = 1 := by rw [h2n, zero_add]

/-- Explicit `(2n + 1)`-color efficient total coloring of `K_{2n+1}` on `ZMod (2 * n + 1)`
(Example 16): vertex `j` receives color `j`, and edge `s(u, v)` receives `(n + 1) * (u + v)` (so
edge `(j - i)(j + i)` receives color `j`). -/
def oddCompleteTotalColoring (n : ℕ) :
    (completeGraph (ZMod (2 * n + 1))).totalGraph.Coloring (ZMod (2 * n + 1)) :=
  let cV : (completeGraph (ZMod (2 * n + 1))).Coloring (ZMod (2 * n + 1)) :=
    Coloring.mk id (fun h ↦ h)
  let f : ZMod (2 * n + 1) → ZMod (2 * n + 1) → ZMod (2 * n + 1) :=
    fun u v ↦ (n + 1 : ZMod (2 * n + 1)) * (u + v)
  let cE : (completeGraph (ZMod (2 * n + 1))).EdgeLabeling (ZMod (2 * n + 1)) :=
    EdgeLabeling.mk (fun u v _ ↦ f u v) (fun u v _ ↦ by simp [f, add_comm])
  have hcE : (completeGraph (ZMod (2 * n + 1))).IsProperEdgeColoring cE := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change f v w₁ = f v w₂ at hcol
    have hmul : 2 * f v w₁ = 2 * f v w₂ := congrArg (2 * ·) hcol
    simp only [f, ← mul_assoc, two_mul_add_one_zmod, one_mul] at hmul
    exact add_left_cancel hmul
  have hVE :
      ∀ v (e : (completeGraph (ZMod (2 * n + 1))).edgeSet),
        v ∈ (e : Sym2 (ZMod (2 * n + 1))) → cV v ≠ cE e := by
    rintro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    have he' : (completeGraph (ZMod (2 * n + 1))).Adj a b :=
      ((completeGraph (ZMod (2 * n + 1))).mem_edgeSet).mp he
    change v ≠ f a b
    rw [Sym2.mem_iff] at hv
    intro heq
    have hmul : 2 * v = 2 * f a b := congrArg (2 * ·) heq
    simp only [f, ← mul_assoc, two_mul_add_one_zmod, one_mul] at hmul
    rcases hv with rfl | rfl
    · exact he' (by linear_combination hmul)
    · exact he' (by linear_combination -hmul)
  totalColoringOfVertexAndEdge (completeGraph (ZMod (2 * n + 1))) cV cE hcE hVE

/-- Definitional expansion of `oddCompleteTotalColoring` on vertices. -/
@[simp, grind =]
theorem oddCompleteTotalColoring_inl (n : ℕ) (v : ZMod (2 * n + 1)) :
    oddCompleteTotalColoring n (Sum.inl v) = v := (rfl)

/-- Definitional expansion of `oddCompleteTotalColoring` on edges. -/
@[simp, grind =]
theorem oddCompleteTotalColoring_inr (n : ℕ) {u v : ZMod (2 * n + 1)}
    (h : (completeGraph (ZMod (2 * n + 1))).Adj u v) :
    oddCompleteTotalColoring n
      (Sum.inr ⟨s(u, v), ((completeGraph (ZMod (2 * n + 1))).mem_edgeSet).mpr h⟩) =
      (n + 1 : ZMod (2 * n + 1)) * (u + v) := (rfl)

/-- Verification of Example 16's explicit edge formula: every edge `s(j - i, j + i)` receives color
`j`. -/
theorem oddCompleteTotalColoring_sub_add (n : ℕ) (j i : ZMod (2 * n + 1))
    (h : (completeGraph (ZMod (2 * n + 1))).Adj (j - i) (j + i)) :
    oddCompleteTotalColoring n
      (Sum.inr ⟨s(j - i, j + i), ((completeGraph (ZMod (2 * n + 1))).mem_edgeSet).mpr h⟩) = j := by
  rw [oddCompleteTotalColoring_inr n h]
  have h2 : (n + 1 : ZMod (2 * n + 1)) * 2 = 1 := by
    rw [mul_comm _ (2 : ZMod (2 * n + 1))]
    exact two_mul_add_one_zmod n
  calc
    (n + 1 : ZMod (2 * n + 1)) * (j - i + (j + i))
        = ((n + 1 : ZMod (2 * n + 1)) * 2) * j := by ring
    _ = 1 * j := by rw [h2]
    _ = j := one_mul j

/-- `oddCompleteTotalColoring n` is an efficient total coloring of `K_{2n+1}` for all `n : ℕ`. -/
theorem isEfficientTotalColoring_oddCompleteTotalColoring (n : ℕ) :
    IsEfficientTotalColoring (completeGraph (ZMod (2 * n + 1))) (oddCompleteTotalColoring n) := by
  intro v
  rw [closedNeighborSet_top]
  simp [oddCompleteTotalColoring_inl]

/-- Each vertex color class of `oddCompleteTotalColoring n` is a singleton `{j}`. -/
theorem colorClass_oddCompleteTotalColoring (n : ℕ) (j : ZMod (2 * n + 1)) :
    colorClass (completeGraph (ZMod (2 * n + 1))) (oddCompleteTotalColoring n) j = {j} := by
  ext v
  simp [mem_colorClass_iff, oddCompleteTotalColoring_inl]

/-- `completeGraph (ZMod (2 * n + 1))` is `2n`-regular. -/
theorem isRegularOfDegree_completeGraph_zmod (n : ℕ) :
    (completeGraph (ZMod (2 * n + 1))).IsRegularOfDegree (2 * n) := by
  have h := IsRegularOfDegree.top (V := ZMod (2 * n + 1))
  rwa [ZMod.card, Nat.add_sub_cancel] at h

/-- `completeGraph (ZMod (2 * n + 1))` is connected. -/
theorem connected_completeGraph_zmod (n : ℕ) :
    (completeGraph (ZMod (2 * n + 1))).Connected :=
  connected_top

/-- For all `n ≥ 1`, `K_{2n+1}` contains a triangle (`{0, 1, 2}`), so `(3 : ℕ∞) < egirth` fails.
-/
theorem not_three_lt_egirth_completeGraph_zmod {n : ℕ} (hn : 1 ≤ n) :
    ¬ (3 : ℕ∞) < (completeGraph (ZMod (2 * n + 1))).egirth := by
  rw [three_lt_egirth_iff_forall_adj]
  push Not
  have hv0 : ((0 : ℕ) : ZMod (2 * n + 1)).val = 0 := ZMod.val_natCast_of_lt (by omega)
  have hv1 : ((1 : ℕ) : ZMod (2 * n + 1)).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((2 : ℕ) : ZMod (2 * n + 1)).val = 2 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨0, 1, 2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hval := congrArg ZMod.val h
  · change ((0 : ℕ) : ZMod (2 * n + 1)).val = ((1 : ℕ) : ZMod (2 * n + 1)).val at hval; omega
  · change ((1 : ℕ) : ZMod (2 * n + 1)).val = ((2 : ℕ) : ZMod (2 * n + 1)).val at hval; omega
  · change ((2 : ℕ) : ZMod (2 * n + 1)).val = ((0 : ℕ) : ZMod (2 * n + 1)).val at hval; omega

/-- Erratum for Example 16: `K_{2n+1}` is `2n`-regular with `2n + 1` colors (`h - 2 = 2n` and
`h - 1 = 2n + 1`), so `h = 2 * n + 2 ≠ n + 1` for every `n ≥ 1`. -/
theorem oddComplete_erratum_h_ne {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 2 ≠ n + 1 ∧ Fintype.card (ZMod (2 * n + 1)) + 1 = 2 * n + 2 :=
  ⟨by omega, by rw [ZMod.card]⟩

end Example16

end Papers.arxiv_2602_09965
