module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Jin, Yuping Gao, "Conflict-free
   chromatic index of bipartite graphs", arXiv:2604.24183, https://arxiv.org/abs/2604.24183.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ConflictFree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2604_24183.BipartiteBounds

/-!
# Characterization of Trees with Conflict-Free Chromatic Index Two and Three

This module formalizes the tree characterization (`\label{thm:tree}`, conditions
`\label{condition:i}` and `\label{condition:ii}`) and its proof (`\label{sec:tree}`) from Jin and
Gao (`arXiv:2604.24183`), together with the complementary characterization for the family of trees
having conflict-free chromatic index `3` (`\label{prob:tree-three}`).

For a finite tree `T : SimpleGraph V` with at least two edges (`2 ≤ T.edgeFinset.card`), no single
color can conflict-free color `T`, and `T.conflictFreeChromaticIndex = 2` holds if and only if
there exists a nonempty proper edge subset `F ⊂ T.edgeFinset` satisfying the closed
edge-neighborhood degree equations on every edge of `T`. Combining this characterization with the
bipartite bound $\chi'_{\mathrm{CF}}(T) \le 3$ yields the complementary characterization of trees
with $\chi'_{\mathrm{CF}}(T) = 3$. We also prove the equivalence of `edgeSubsetDegree F` with the
vertex degree in `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))`, evaluate
`conflictFreeChromaticIndex` on graphs with zero or one edge, and provide both positive
(`pathGraph 4`, $\chi'_{\mathrm{CF}} = 2$) and negative (`subdividedStarWithLeaf`,
$\chi'_{\mathrm{CF}} = 3$) concrete tree witnesses.

## Main declarations

- `Papers.arxiv_2604_24183.edgeSubsetDegree`: number of edges in `F : Finset (Sym2 V)` incident
  with a vertex `u`, together with `edgeSubsetDegree_def`, `edgeSubsetDegree_apply`,
  `edgeSubsetDegree_edgeFinset`, `edgeSubsetDegree_sdiff_edgeFinset`, and
  `edgeSubsetDegree_eq_degree_fromEdgeSet`.
- `Papers.arxiv_2604_24183.card_closedEdgeSubset_of_mem`,
  `Papers.arxiv_2604_24183.card_closedEdgeSubset_of_notMem`, and
  `Papers.arxiv_2604_24183.isConflictFreeEdgeColorable_two_iff_exists_finset`: closed
  edge-neighborhood color counts $n_i(uv)$ and $2$-colorability degree criterion.
- `Papers.arxiv_2604_24183.not_isConflictFreeEdgeColorable_one_of_isTree`,
  `Papers.arxiv_2604_24183.two_le_conflictFreeChromaticIndex_of_isTree`, and
  `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_le_three_of_isTree`: sharp sandwich
  $2 \le \chi'_{\mathrm{CF}}(T) \le 3$ for finite trees with at least two edges.
- `Papers.arxiv_2604_24183.thm_tree`, `Papers.arxiv_2604_24183.thm_tree_fromEdgeSet`, and
  `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_eq_three_iff_of_isTree`: necessary and
  sufficient edge-subset characterizations of trees with $\chi'_{\mathrm{CF}}(T) = 2$ and
  $\chi'_{\mathrm{CF}}(T) = 3$ under standard Lean axioms.
- `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_pathGraph_four` and
  `Papers.arxiv_2604_24183.conflictFreeChromaticIndex_subdividedStarWithLeaf`: concrete intended
  tree witnesses achieving $\chi'_{\mathrm{CF}} = 2$ and $\chi'_{\mathrm{CF}} = 3$.

## Source correspondence

- `arxiv.tex`: tree upper bound remark (line 156), Problem
  `\label{prob:tree-three}` (lines 158–161), Theorem `\label{thm:tree}` with conditions
  `\label{condition:i}` and `\label{condition:ii}` (lines 167–177), and Section `\label{sec:tree}`
  (lines 252–273).
-/

public section

namespace Papers.arxiv_2604_24183

open SimpleGraph

section EdgeSubsetDegree

variable {V : Type*}

/-- For a finite set of unordered vertex pairs `F : Finset (Sym2 V)` and a vertex `u : V`,
`edgeSubsetDegree F u` counts the pairs `e ∈ F` incident with `u`, representing $d_F(u)$. -/
def edgeSubsetDegree [DecidableEq V] (F : Finset (Sym2 V)) (u : V) : ℕ :=
  (F.filter (u ∈ ·)).card

/-- Unapplied definitional equality for `edgeSubsetDegree`. -/
theorem edgeSubsetDegree_def [DecidableEq V] (F : Finset (Sym2 V)) :
    edgeSubsetDegree F = fun u ↦ (F.filter (u ∈ ·)).card := by
  rfl

/-- Evaluation of `edgeSubsetDegree F u` as the cardinality of incident pairs in `F`. -/
@[simp, grind =]
theorem edgeSubsetDegree_apply [DecidableEq V] (F : Finset (Sym2 V)) (u : V) :
    edgeSubsetDegree F u = (F.filter (u ∈ ·)).card := by
  rfl

/-- The empty edge subset has degree zero at every vertex. -/
theorem edgeSubsetDegree_empty [DecidableEq V] (u : V) :
    edgeSubsetDegree (∅ : Finset (Sym2 V)) u = 0 := by
  simp

/-- Monotonicity of `edgeSubsetDegree` with respect to edge-subset inclusion. -/
theorem edgeSubsetDegree_mono [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (u : V) :
    edgeSubsetDegree F₁ u ≤ edgeSubsetDegree F₂ u := by
  rw [edgeSubsetDegree_apply, edgeSubsetDegree_apply]
  exact Finset.card_le_card (Finset.filter_subset_filter (u ∈ ·) h)

/-- On the full edge finset of a finite simple graph `G`, `edgeSubsetDegree G.edgeFinset u`
coincides with `G.degree u`. -/
theorem edgeSubsetDegree_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    edgeSubsetDegree G.edgeFinset u = G.degree u := by
  rw [edgeSubsetDegree_apply, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

/-- Every edge subset `F ⊆ G.edgeFinset` has `edgeSubsetDegree F u ≤ G.degree u`. -/
theorem edgeSubsetDegree_le_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (u : V) :
    edgeSubsetDegree F u ≤ G.degree u :=
  (edgeSubsetDegree_mono hF u).trans_eq (edgeSubsetDegree_edgeFinset G u)

/-- On the complementary edge subset `G.edgeFinset \ F` for `F ⊆ G.edgeFinset`, the degree at `u`
is `G.degree u - edgeSubsetDegree F u`. -/
theorem edgeSubsetDegree_sdiff_edgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (u : V) :
    edgeSubsetDegree (G.edgeFinset \ F) u = G.degree u - edgeSubsetDegree F u := by
  have hdisj : Disjoint (F.filter (u ∈ ·)) ((G.edgeFinset \ F).filter (u ∈ ·)) :=
    Disjoint.mono (Finset.filter_subset (u ∈ ·) F)
      (Finset.filter_subset (u ∈ ·) (G.edgeFinset \ F)) disjoint_sdiff_self_right
  have hunion : F.filter (u ∈ ·) ∪ (G.edgeFinset \ F).filter (u ∈ ·) =
      G.edgeFinset.filter (u ∈ ·) := by
    rw [← Finset.filter_union, Finset.union_sdiff_of_subset hF]
  have hsum : edgeSubsetDegree F u + edgeSubsetDegree (G.edgeFinset \ F) u = G.degree u := by
    rw [edgeSubsetDegree_apply, edgeSubsetDegree_apply, ← Finset.card_union_of_disjoint hdisj,
      hunion, ← edgeSubsetDegree_apply, edgeSubsetDegree_edgeFinset]
  omega

/-- For any subset `F ⊆ G.edgeFinset`, the spanning subgraph
`SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` has `edgeFinset = F`. -/
theorem edgeFinset_fromEdgeSet_of_subset {G : SimpleGraph V} [Fintype G.edgeSet]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    [Fintype (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet] :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeFinset = F := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ by simp_all, fun heF ↦ ?_⟩
    have hne : u ≠ v := (G.mem_edgeSet.mp (G.mem_edgeFinset.mp (hF heF))).ne
    simp_all

/-- Equivalence of `edgeSubsetDegree F u` with the vertex degree in the spanning subgraph
`SimpleGraph.fromEdgeSet (F : Set (Sym2 V))` whenever `F ⊆ G.edgeFinset`. -/
theorem edgeSubsetDegree_eq_degree_fromEdgeSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (u : V) :
    edgeSubsetDegree F u = (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree u := by
  rw [← edgeSubsetDegree_edgeFinset (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) u]
  congr 1
  convert (edgeFinset_fromEdgeSet_of_subset hF).symm

end EdgeSubsetDegree

section ClosedNeighborhoodCounting

variable {V : Type*}

private theorem sym2_eq_mk_of_mem_of_mem {u v : V} (huv : u ≠ v) {e : Sym2 V}
    (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (huv rfl)

private theorem filter_mem_or_eq_union [DecidableEq V] (F : Finset (Sym2 V)) (u v : V) :
    F.filter (fun e ↦ u ∈ e ∨ v ∈ e) = F.filter (u ∈ ·) ∪ F.filter (v ∈ ·) := by
  ext e
  simp [and_or_left]

private theorem filter_mem_inter_eq_singleton_of_mem [DecidableEq V] {F : Finset (Sym2 V)}
    {u v : V} (huv : u ≠ v) (hmem : s(u, v) ∈ F) :
    F.filter (u ∈ ·) ∩ F.filter (v ∈ ·) = {s(u, v)} := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ ↦ sym2_eq_mk_of_mem_of_mem huv hu hv, fun he ↦ ?_⟩
  subst he
  exact ⟨⟨hmem, Sym2.mem_mk_left u v⟩, ⟨hmem, Sym2.mem_mk_right u v⟩⟩

private theorem filter_mem_inter_eq_empty_of_notMem [DecidableEq V] {F : Finset (Sym2 V)}
    {u v : V} (huv : u ≠ v) (hnot : s(u, v) ∉ F) :
    F.filter (u ∈ ·) ∩ F.filter (v ∈ ·) = ∅ := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨heF, hu⟩, ⟨_, hv⟩⟩
  have heq : e = s(u, v) := sym2_eq_mk_of_mem_of_mem huv hu hv
  exact hnot (heq ▸ heF)

/-- Additive closed edge-neighborhood count when `s(u, v) ∈ F`: the number of edges in `F`
incident with `u` or `v`, plus `1` for the shared edge `s(u, v)`, equals $d_F(u) + d_F(v)$. -/
theorem card_closedEdgeSubset_add_one_of_mem [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hmem : s(u, v) ∈ F) :
    (F.filter (fun e ↦ u ∈ e ∨ v ∈ e)).card + 1 =
      edgeSubsetDegree F u + edgeSubsetDegree F v := by
  have hinter := filter_mem_inter_eq_singleton_of_mem huv hmem
  have hcard := Finset.card_union_add_card_inter (F.filter (u ∈ ·)) (F.filter (v ∈ ·))
  rw [← filter_mem_or_eq_union, hinter, Finset.card_singleton, ← edgeSubsetDegree_apply,
    ← edgeSubsetDegree_apply] at hcard
  exact hcard

/-- Closed edge-neighborhood count when `s(u, v) ∈ F`: $n_F(uv) = d_F(u) + d_F(v) - 1$. -/
theorem card_closedEdgeSubset_of_mem [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hmem : s(u, v) ∈ F) :
    (F.filter (fun e ↦ u ∈ e ∨ v ∈ e)).card =
      edgeSubsetDegree F u + edgeSubsetDegree F v - 1 := by
  have h := card_closedEdgeSubset_add_one_of_mem huv hmem
  omega

/-- Uniqueness characterization when `s(u, v) ∈ F`: `F` contributes a unique edge to the closed
edge neighborhood of `s(u, v)` if and only if $d_F(u) + d_F(v) = 2$. -/
theorem card_closedEdgeSubset_eq_one_iff_of_mem [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hmem : s(u, v) ∈ F) :
    (F.filter (fun e ↦ u ∈ e ∨ v ∈ e)).card = 1 ↔
      edgeSubsetDegree F u + edgeSubsetDegree F v = 2 := by
  have h := card_closedEdgeSubset_add_one_of_mem huv hmem
  omega

/-- Closed edge-neighborhood count when `s(u, v) ∉ F`: $n_F(uv) = d_F(u) + d_F(v)$. -/
theorem card_closedEdgeSubset_of_notMem [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : s(u, v) ∉ F) :
    (F.filter (fun e ↦ u ∈ e ∨ v ∈ e)).card =
      edgeSubsetDegree F u + edgeSubsetDegree F v := by
  have hinter := filter_mem_inter_eq_empty_of_notMem huv hnot
  have hcard := Finset.card_union_add_card_inter (F.filter (u ∈ ·)) (F.filter (v ∈ ·))
  rw [← filter_mem_or_eq_union, hinter, Finset.card_empty, add_zero, ← edgeSubsetDegree_apply,
    ← edgeSubsetDegree_apply] at hcard
  exact hcard

/-- Uniqueness characterization when `s(u, v) ∉ F`: `F` contributes a unique edge to the closed
edge neighborhood of `s(u, v)` if and only if $d_F(u) + d_F(v) = 1$. -/
theorem card_closedEdgeSubset_eq_one_iff_of_notMem [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnot : s(u, v) ∉ F) :
    (F.filter (fun e ↦ u ∈ e ∨ v ∈ e)).card = 1 ↔
      edgeSubsetDegree F u + edgeSubsetDegree F v = 1 := by
  rw [card_closedEdgeSubset_of_notMem huv hnot]

private theorem existsUnique_closedEdgeNeighborSet_iff_card_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : Type*} {φ : G.EdgeLabeling α} {c : α}
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hmemS : ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ S ↔ φ e' = c)
    {u v : V} (huv : G.Adj u v) :
    (∃! e' : G.edgeSet, e' ∈ G.closedEdgeNeighborSet ⟨s(u, v), huv⟩ ∧ φ e' = c) ↔
      (S.filter (fun x ↦ u ∈ x ∨ v ∈ x)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨e₀, ⟨he₀_nbhd, he₀_col⟩, huniq⟩ ↦ ?_, fun ⟨x₀, hx₀_eq⟩ ↦ ?_⟩
  · refine ⟨(e₀ : Sym2 V), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨(hmemS e₀).mpr he₀_col, (G.mem_closedEdgeNeighborSet_mk_iff huv).mp he₀_nbhd⟩
    · obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
      have hxG : x ∈ G.edgeSet := G.mem_edgeFinset.mp (hS hxS)
      have heq : (⟨x, hxG⟩ : G.edgeSet) = e₀ :=
        huniq ⟨x, hxG⟩ ⟨(G.mem_closedEdgeNeighborSet_mk_iff huv).mpr hxu, (hmemS ⟨x, hxG⟩).mp hxS⟩
      exact congrArg Subtype.val heq
  · have hx₀_mem : x₀ ∈ S.filter (fun x ↦ u ∈ x ∨ v ∈ x) := by
      rw [hx₀_eq]
      exact Finset.mem_singleton_self x₀
    obtain ⟨hx₀S, hx₀u⟩ := Finset.mem_filter.mp hx₀_mem
    have hx₀G : x₀ ∈ G.edgeSet := G.mem_edgeFinset.mp (hS hx₀S)
    refine ⟨⟨x₀, hx₀G⟩,
      ⟨(G.mem_closedEdgeNeighborSet_mk_iff huv).mpr hx₀u, (hmemS ⟨x₀, hx₀G⟩).mp hx₀S⟩,
      fun e' ⟨he'_nbhd, he'_col⟩ ↦ Subtype.ext ?_⟩
    have he'_mem : (e' : Sym2 V) ∈ S.filter (fun x ↦ u ∈ x ∨ v ∈ x) :=
      Finset.mem_filter.mpr
        ⟨(hmemS e').mpr he'_col, (G.mem_closedEdgeNeighborSet_mk_iff huv).mp he'_nbhd⟩
    rw [hx₀_eq, Finset.mem_singleton] at he'_mem
    exact he'_mem

private def colorZeroEdgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.EdgeLabeling (Fin 2)) : Finset (Sym2 V) :=
  (Finset.univ.filter fun e : G.edgeSet ↦ (φ e).val = 0).map
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem colorZeroEdgeFinset_subset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.EdgeLabeling (Fin 2)) :
    colorZeroEdgeFinset φ ⊆ G.edgeFinset := by
  intro x hx
  rw [colorZeroEdgeFinset, Finset.mem_map] at hx
  rcases hx with ⟨e, _, rfl⟩
  exact G.mem_edgeFinset.mpr e.2

private theorem mem_colorZeroEdgeFinset_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.EdgeLabeling (Fin 2)) (e : G.edgeSet) :
    (e : Sym2 V) ∈ colorZeroEdgeFinset φ ↔ φ e = 0 := by
  simp [colorZeroEdgeFinset]

private theorem mem_sdiff_colorZeroEdgeFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.EdgeLabeling (Fin 2)) (e : G.edgeSet) :
    (e : Sym2 V) ∈ G.edgeFinset \ colorZeroEdgeFinset φ ↔ φ e = 1 := by
  rw [Finset.mem_sdiff, mem_colorZeroEdgeFinset_iff]
  have he : (e : Sym2 V) ∈ G.edgeFinset := G.mem_edgeFinset.mpr e.2
  have hval : φ e = 0 ∨ φ e = 1 := by
    rcases e' : φ e with ⟨val, hlt⟩
    omega
  refine ⟨fun ⟨_, h0⟩ ↦ hval.resolve_left h0, fun h1 ↦ ⟨he, ?_⟩⟩
  rw [h1]
  decide

private def twoEdgeLabelingOfFinset [DecidableEq V] (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    G.EdgeLabeling (Fin 2) :=
  fun e ↦ if (e : Sym2 V) ∈ F then 0 else 1

private theorem twoEdgeLabelingOfFinset_apply [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (e : G.edgeSet) :
    twoEdgeLabelingOfFinset G F e = if (e : Sym2 V) ∈ F then 0 else 1 :=
  rfl

private theorem isConflictFreeEdgeColoring_finTwo_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : G.EdgeLabeling (Fin 2)}
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (hF0 : ∀ e : G.edgeSet, (e : Sym2 V) ∈ F ↔ φ e = 0)
    (hF1 : ∀ e : G.edgeSet, (e : Sym2 V) ∈ G.edgeFinset \ F ↔ φ e = 1) :
    G.IsConflictFreeEdgeColoring φ ↔
      ∀ u v : V, G.Adj u v →
        (s(u, v) ∈ F →
          edgeSubsetDegree F u + edgeSubsetDegree F v = 2 ∨
            (G.degree u - edgeSubsetDegree F u) +
              (G.degree v - edgeSubsetDegree F v) = 1) ∧
        (s(u, v) ∉ F →
          edgeSubsetDegree F u + edgeSubsetDegree F v = 1 ∨
            (G.degree u - edgeSubsetDegree F u) +
              (G.degree v - edgeSubsetDegree F v) = 2) := by
  have hsdiff_sub : G.edgeFinset \ F ⊆ G.edgeFinset := Finset.sdiff_subset
  rw [G.isConflictFreeEdgeColoring_iff]
  refine ⟨fun hφ u v huv ↦ ?_, fun hcond ⟨e, he⟩ ↦ ?_⟩
  · have hsat : (∃! e' : G.edgeSet,
        e' ∈ G.closedEdgeNeighborSet ⟨s(u, v), huv⟩ ∧ φ e' = 0) ∨
        (∃! e' : G.edgeSet, e' ∈ G.closedEdgeNeighborSet ⟨s(u, v), huv⟩ ∧ φ e' = 1) := by
      obtain ⟨c, hc⟩ := hφ ⟨s(u, v), huv⟩
      rcases c with ⟨val, hlt⟩
      interval_cases val
      · exact Or.inl hc
      · exact Or.inr hc
    rw [existsUnique_closedEdgeNeighborSet_iff_card_eq_one hF hF0 huv,
      existsUnique_closedEdgeNeighborSet_iff_card_eq_one hsdiff_sub hF1 huv] at hsat
    have hdeg_u := edgeSubsetDegree_sdiff_edgeFinset hF u
    have hdeg_v := edgeSubsetDegree_sdiff_edgeFinset hF v
    refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
    · have hnot_sdiff : s(u, v) ∉ G.edgeFinset \ F := fun hs ↦ (Finset.mem_sdiff.mp hs).2 hmem
      rw [card_closedEdgeSubset_eq_one_iff_of_mem huv.ne hmem,
        card_closedEdgeSubset_eq_one_iff_of_notMem huv.ne hnot_sdiff, hdeg_u, hdeg_v] at hsat
      exact hsat
    · have hmem_sdiff : s(u, v) ∈ G.edgeFinset \ F :=
        Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr huv, hnot⟩
      rw [card_closedEdgeSubset_eq_one_iff_of_notMem huv.ne hnot,
        card_closedEdgeSubset_eq_one_iff_of_mem huv.ne hmem_sdiff, hdeg_u, hdeg_v] at hsat
      exact hsat
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hdeg_u := edgeSubsetDegree_sdiff_edgeFinset hF u
      have hdeg_v := edgeSubsetDegree_sdiff_edgeFinset hF v
      obtain ⟨hcond_in, hcond_out⟩ := hcond u v huv
      have hsat : (F.filter (fun x ↦ u ∈ x ∨ v ∈ x)).card = 1 ∨
          ((G.edgeFinset \ F).filter (fun x ↦ u ∈ x ∨ v ∈ x)).card = 1 := by
        by_cases hmem : s(u, v) ∈ F
        · have hnot_sdiff : s(u, v) ∉ G.edgeFinset \ F :=
            fun hs ↦ (Finset.mem_sdiff.mp hs).2 hmem
          rw [card_closedEdgeSubset_eq_one_iff_of_mem huv.ne hmem,
            card_closedEdgeSubset_eq_one_iff_of_notMem huv.ne hnot_sdiff, hdeg_u, hdeg_v]
          exact hcond_in hmem
        · have hmem_sdiff : s(u, v) ∈ G.edgeFinset \ F :=
            Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr huv, hmem⟩
          rw [card_closedEdgeSubset_eq_one_iff_of_notMem huv.ne hmem,
            card_closedEdgeSubset_eq_one_iff_of_mem huv.ne hmem_sdiff, hdeg_u, hdeg_v]
          exact hcond_out hmem
      rcases hsat with hc0 | hc1
      · exact ⟨0, (existsUnique_closedEdgeNeighborSet_iff_card_eq_one hF hF0 huv).mpr hc0⟩
      · exact ⟨1,
          (existsUnique_closedEdgeNeighborSet_iff_card_eq_one hsdiff_sub hF1 huv).mpr hc1⟩

/-- A finite simple graph `G` is $2$-conflict-free edge-colorable if and only if some edge subset
`F ⊆ G.edgeFinset` satisfies the closed edge-neighborhood degree conditions on every edge of `G`. -/
theorem isConflictFreeEdgeColorable_two_iff_exists_finset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsConflictFreeEdgeColorable 2 ↔
      ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧
        ∀ u v : V, G.Adj u v →
          (s(u, v) ∈ F →
            edgeSubsetDegree F u + edgeSubsetDegree F v = 2 ∨
              (G.degree u - edgeSubsetDegree F u) +
                (G.degree v - edgeSubsetDegree F v) = 1) ∧
          (s(u, v) ∉ F →
            edgeSubsetDegree F u + edgeSubsetDegree F v = 1 ∨
              (G.degree u - edgeSubsetDegree F u) +
                (G.degree v - edgeSubsetDegree F v) = 2) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨colorZeroEdgeFinset φ, colorZeroEdgeFinset_subset φ,
    (isConflictFreeEdgeColoring_finTwo_iff (colorZeroEdgeFinset_subset φ)
      (mem_colorZeroEdgeFinset_iff φ) (mem_sdiff_colorZeroEdgeFinset_iff φ)).mp hφ⟩,
    fun ⟨F, hF_sub, hcond⟩ ↦ ?_⟩
  let φ := twoEdgeLabelingOfFinset G F
  have hF0 : ∀ e : G.edgeSet, (e : Sym2 V) ∈ F ↔ φ e = 0 := fun e ↦ by
    simp [φ, twoEdgeLabelingOfFinset_apply]
  have hF1 : ∀ e : G.edgeSet, (e : Sym2 V) ∈ G.edgeFinset \ F ↔ φ e = 1 := fun e ↦ by
    have he : (e : Sym2 V) ∈ G.edgeFinset := G.mem_edgeFinset.mpr e.2
    simp [φ, twoEdgeLabelingOfFinset_apply, Finset.mem_sdiff, he]
  exact ⟨φ, (isConflictFreeEdgeColoring_finTwo_iff hF_sub hF0 hF1).mpr hcond⟩

private theorem isConflictFreeEdgeColorable_one_of_const_color {G : SimpleGraph V} {α : Type*}
    {φ : G.EdgeLabeling α} (hφ : G.IsConflictFreeEdgeColoring φ) {c₀ : α}
    (hconst : ∀ e : G.edgeSet, φ e = c₀) :
    G.IsConflictFreeEdgeColorable 1 := by
  let ψ : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
  refine ⟨ψ, ?_⟩
  rw [G.isConflictFreeEdgeColoring_iff]
  intro e
  obtain ⟨c, e₀, ⟨he₀, he₀_col⟩, huniq⟩ := G.isConflictFreeEdgeColoring_iff.mp hφ e
  have hc : c = c₀ := he₀_col.symm.trans (hconst e₀)
  subst hc
  refine ⟨0, e₀, ⟨he₀, Subsingleton.elim _ _⟩, fun e' ⟨he', _⟩ ↦ huniq e' ⟨he', hconst e'⟩⟩

end ClosedNeighborhoodCounting

section TreeCharacterization

variable {V : Type*}

/-- Any finite graph with zero edges has conflict-free chromatic index `0`. -/
theorem conflictFreeChromaticIndex_eq_zero_of_card_edgeFinset_eq_zero {G : SimpleGraph V}
    [Fintype G.edgeSet] (hcard : G.edgeFinset.card = 0) :
    G.conflictFreeChromaticIndex = 0 := by
  rw [G.conflictFreeChromaticIndex_eq_zero_iff, ← G.edgeFinset_eq_empty]
  exact Finset.card_eq_zero.mp hcard

/-- Any finite graph with exactly one edge has conflict-free chromatic index `1`. -/
theorem conflictFreeChromaticIndex_eq_one_of_card_edgeFinset_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : G.edgeFinset.card = 1) :
    G.conflictFreeChromaticIndex = 1 := by
  rw [G.conflictFreeChromaticIndex_eq_one_iff_forall_subsingleton_neighborSet]
  refine ⟨?_, fun v w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rw [← G.edgeFinset_nonempty, ← Finset.card_pos, hcard]
    exact Nat.zero_lt_one
  · have hdeg : Fintype.card (G.neighborSet v) ≤ 1 := by
      rw [G.card_neighborSet_eq_degree]
      exact (G.degree_le_card_edgeFinset v).trans_eq hcard
    have hsub : Subsingleton (G.neighborSet v) := Fintype.card_le_one_iff_subsingleton.mp hdeg
    exact congrArg Subtype.val (hsub.allEq ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)

/-- Every finite tree `T` satisfies $\chi'_{\mathrm{CF}}(T) \le 3$. -/
theorem conflictFreeChromaticIndex_le_three_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.conflictFreeChromaticIndex ≤ 3 := by
  by_cases hsub : Subsingleton V
  · have hbot : T = ⊥ := by
      ext u v
      exact ⟨fun huv ↦ False.elim (T.loopless.irrefl u (hsub.elim v u ▸ huv)), False.elim⟩
    rw [hbot, conflictFreeChromaticIndex_bot]
    exact zero_le
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hiso : T.HasNoIsolatedVertices := fun u ↦ by
      obtain ⟨v, hne⟩ := exists_ne u
      obtain ⟨p⟩ := hT.1 u v
      cases p with
      | nil => exact False.elim (hne rfl)
      | cons hadj _ => exact ⟨_, hadj⟩
    exact (thm_bipartite hT.isBipartite hiso).2

/-- A finite tree with at least two edges is not `1`-conflict-free edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_one_of_isTree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ T.edgeFinset.card) :
    ¬ T.IsConflictFreeEdgeColorable 1 := by
  intro h1
  have hsub_all := T.isConflictFreeEdgeColorable_one_iff_forall_subsingleton_neighborSet.mp h1
  have hdeg_le : ∀ v : V, T.degree v ≤ 1 := fun v ↦ by
    rw [← T.card_neighborSet_eq_degree]
    have hsub : Subsingleton (T.neighborSet v) := (hsub_all v).coe_sort
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V := by
    calc
      ∑ v : V, T.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = Fintype.card V := by simp
  have hsum_eq : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have htree_card : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

/-- Every finite tree with at least two edges has conflict-free chromatic index at least `2`. -/
theorem two_le_conflictFreeChromaticIndex_of_isTree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ T.edgeFinset.card) :
    2 ≤ T.conflictFreeChromaticIndex := by
  by_contra hlt
  push Not at hlt
  have hle1 : T.conflictFreeChromaticIndex ≤ (1 : ℕ) := Order.le_of_lt_add_one hlt
  exact not_isConflictFreeEdgeColorable_one_of_isTree hT hcard
    ((T.conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable 1).mp hle1)

/-- Necessary and sufficient characterization of trees with conflict-free chromatic index `2`
(`\label{thm:tree}`, conditions `\label{condition:i}` and `\label{condition:ii}`):
for a finite tree `T` with `2 ≤ T.edgeFinset.card`, `T.conflictFreeChromaticIndex = 2` holds if
and only if there exists a nonempty proper edge subset `F ⊂ T.edgeFinset` satisfying the closed
edge-neighborhood degree conditions on every edge of `T`. -/
theorem thm_tree [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ T.edgeFinset.card) :
    T.conflictFreeChromaticIndex = 2 ↔
      ∃ F : Finset (Sym2 V), F.Nonempty ∧ F ⊂ T.edgeFinset ∧
        ∀ u v : V, T.Adj u v →
          (s(u, v) ∈ F →
            edgeSubsetDegree F u + edgeSubsetDegree F v = 2 ∨
              (T.degree u - edgeSubsetDegree F u) +
                (T.degree v - edgeSubsetDegree F v) = 1) ∧
          (s(u, v) ∉ F →
            edgeSubsetDegree F u + edgeSubsetDegree F v = 1 ∨
              (T.degree u - edgeSubsetDegree F u) +
                (T.degree v - edgeSubsetDegree F v) = 2) := by
  have hnot1 : ¬ T.IsConflictFreeEdgeColorable 1 :=
    not_isConflictFreeEdgeColorable_one_of_isTree hT hcard
  have hsucc : T.conflictFreeChromaticIndex = 2 ↔
      T.IsConflictFreeEdgeColorable 2 ∧ ¬ T.IsConflictFreeEdgeColorable 1 :=
    T.conflictFreeChromaticIndex_eq_succ_iff 1
  rw [hsucc]
  refine ⟨fun ⟨⟨φ, hφ⟩, _⟩ ↦ ?_, fun ⟨F, _, hF_ssub, hcond⟩ ↦ ⟨?_, hnot1⟩⟩
  · let F := colorZeroEdgeFinset φ
    have hF_sub : F ⊆ T.edgeFinset := colorZeroEdgeFinset_subset φ
    have hF_ne : F.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hnot1 (isConflictFreeEdgeColorable_one_of_const_color hφ (c₀ := 1) fun e ↦ ?_)
      refine (mem_sdiff_colorZeroEdgeFinset_iff φ e).mp ?_
      rw [Finset.mem_sdiff]
      exact ⟨T.mem_edgeFinset.mpr e.2, fun hmem ↦ by simp [F, hemp] at hmem⟩
    have hF_proper : F ≠ T.edgeFinset := by
      intro hfull
      apply hnot1 (isConflictFreeEdgeColorable_one_of_const_color hφ (c₀ := 0) fun e ↦ ?_)
      refine (mem_colorZeroEdgeFinset_iff φ e).mp ?_
      change (e : Sym2 V) ∈ F
      rw [hfull]
      exact T.mem_edgeFinset.mpr e.2
    refine ⟨F, hF_ne, ssubset_of_subset_of_ne hF_sub hF_proper, ?_⟩
    exact (isConflictFreeEdgeColoring_finTwo_iff hF_sub (mem_colorZeroEdgeFinset_iff φ)
      (mem_sdiff_colorZeroEdgeFinset_iff φ)).mp hφ
  · exact (isConflictFreeEdgeColorable_two_iff_exists_finset T).mpr ⟨F, hF_ssub.subset, hcond⟩

/-- Spanning-subgraph degree formulation of `thm_tree`, expressing $d_F$ directly via the vertex
degree of `SimpleGraph.fromEdgeSet (F : Set (Sym2 V))`. -/
theorem thm_tree_fromEdgeSet [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ T.edgeFinset.card) :
    T.conflictFreeChromaticIndex = 2 ↔
      ∃ F : Finset (Sym2 V), F.Nonempty ∧ F ⊂ T.edgeFinset ∧
        ∀ u v : V, T.Adj u v →
          (s(u, v) ∈ F →
            (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree u +
              (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v = 2 ∨
              (T.degree u - (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree u) +
                (T.degree v - (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v) = 1) ∧
          (s(u, v) ∉ F →
            (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree u +
              (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v = 1 ∨
              (T.degree u - (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree u) +
                (T.degree v - (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v) = 2) := by
  rw [thm_tree hT hcard]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr_right fun hF_ssub ↦ ?_
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  rw [← edgeSubsetDegree_eq_degree_fromEdgeSet hF_ssub.subset u,
    ← edgeSubsetDegree_eq_degree_fromEdgeSet hF_ssub.subset v]

/-- Complementary characterization for trees with conflict-free chromatic index `3`
(`\label{prob:tree-three}`): a finite tree `T` satisfies $\chi'_{\mathrm{CF}}(T) = 3$ if and only
if `2 ≤ T.edgeFinset.card` and no nonempty proper edge subset `F ⊂ T.edgeFinset` satisfies the
closed edge-neighborhood degree conditions of `thm_tree`. -/
theorem conflictFreeChromaticIndex_eq_three_iff_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.conflictFreeChromaticIndex = 3 ↔
      2 ≤ T.edgeFinset.card ∧
        ¬ ∃ F : Finset (Sym2 V), F.Nonempty ∧ F ⊂ T.edgeFinset ∧
          ∀ u v : V, T.Adj u v →
            (s(u, v) ∈ F →
              edgeSubsetDegree F u + edgeSubsetDegree F v = 2 ∨
                (T.degree u - edgeSubsetDegree F u) +
                  (T.degree v - edgeSubsetDegree F v) = 1) ∧
            (s(u, v) ∉ F →
              edgeSubsetDegree F u + edgeSubsetDegree F v = 1 ∨
                (T.degree u - edgeSubsetDegree F u) +
                  (T.degree v - edgeSubsetDegree F v) = 2) := by
  by_cases hcard : 2 ≤ T.edgeFinset.card
  · rw [← thm_tree hT hcard]
    have hge2 : (2 : ℕ∞) ≤ T.conflictFreeChromaticIndex :=
      two_le_conflictFreeChromaticIndex_of_isTree hT hcard
    have hle3 : T.conflictFreeChromaticIndex ≤ (3 : ℕ) :=
      conflictFreeChromaticIndex_le_three_of_isTree hT
    have hne_top : T.conflictFreeChromaticIndex ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hle3
    let k := T.conflictFreeChromaticIndex.toNat
    have hk : (k : ℕ∞) = T.conflictFreeChromaticIndex := ENat.natCast_toNat hne_top
    have hk_ge : 2 ≤ k := Nat.cast_le.mp (hk.symm ▸ hge2)
    have hk_le : k ≤ 3 := Nat.cast_le.mp (hk.symm ▸ hle3)
    refine ⟨fun h3 ↦ ⟨hcard, fun h2 ↦ by rw [h2] at h3; exact absurd h3 (by decide)⟩,
      fun ⟨_, hne2⟩ ↦ ?_⟩
    rw [← hk] at hne2 ⊢
    have hk3 : k = 3 := by
      have hk_ne2 : k ≠ 2 := fun h ↦ hne2 (by exact_mod_cast h)
      omega
    exact_mod_cast hk3
  · refine ⟨fun h3 ↦ False.elim ?_, fun ⟨hc, _⟩ ↦ False.elim (hcard hc)⟩
    have hle1 : T.edgeFinset.card = 0 ∨ T.edgeFinset.card = 1 := by omega
    rcases hle1 with h0 | h1
    · rw [conflictFreeChromaticIndex_eq_zero_of_card_edgeFinset_eq_zero h0] at h3
      exact absurd h3 (by decide)
    · rw [conflictFreeChromaticIndex_eq_one_of_card_edgeFinset_eq_one h1] at h3
      exact absurd h3 (by decide)

end TreeCharacterization

section PathGraphFourWitness

/-- The middle edge `{s(1, 2)}` of the four-vertex path tree `SimpleGraph.pathGraph 4`. -/
def pathGraphFourMiddleEdge : Finset (Sym2 (Fin 4)) :=
  {s((1 : Fin 4), (2 : Fin 4))}

/-- Definitional equality for `pathGraphFourMiddleEdge`. -/
theorem pathGraphFourMiddleEdge_def :
    pathGraphFourMiddleEdge = {s((1 : Fin 4), (2 : Fin 4))} := by
  rfl

/-- Membership characterization for `pathGraphFourMiddleEdge`. -/
@[simp, grind =]
theorem mem_pathGraphFourMiddleEdge_iff (e : Sym2 (Fin 4)) :
    e ∈ pathGraphFourMiddleEdge ↔ e = s((1 : Fin 4), (2 : Fin 4)) := by
  exact Finset.mem_singleton

/-- The four-vertex path `SimpleGraph.pathGraph 4` is a tree. -/
theorem isTree_pathGraph_four : (pathGraph 4).IsTree :=
  isTree_pathGraph_add_one 3

/-- The four-vertex path `SimpleGraph.pathGraph 4` has exactly `3` edges. -/
theorem card_edgeFinset_pathGraph_four : (pathGraph 4).edgeFinset.card = 3 := by
  have h := isTree_pathGraph_four.card_edgeFinset
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  omega

/-- The four-vertex path `SimpleGraph.pathGraph 4` satisfies the domain hypothesis
`2 ≤ (pathGraph 4).edgeFinset.card` of `thm_tree`. -/
theorem two_le_card_edgeFinset_pathGraph_four : 2 ≤ (pathGraph 4).edgeFinset.card := by
  rw [card_edgeFinset_pathGraph_four]
  omega

/-- Concrete verification that `pathGraphFourMiddleEdge` is a nonempty proper edge subset of
`pathGraph 4` satisfying both degree conditions of `thm_tree`. -/
theorem pathGraphFourMiddleEdge_satisfies_thm_tree :
    pathGraphFourMiddleEdge.Nonempty ∧
      pathGraphFourMiddleEdge ⊂ (pathGraph 4).edgeFinset ∧
      ∀ u v : Fin 4, (pathGraph 4).Adj u v →
        (s(u, v) ∈ pathGraphFourMiddleEdge →
          edgeSubsetDegree pathGraphFourMiddleEdge u +
            edgeSubsetDegree pathGraphFourMiddleEdge v = 2 ∨
            ((pathGraph 4).degree u - edgeSubsetDegree pathGraphFourMiddleEdge u) +
              ((pathGraph 4).degree v - edgeSubsetDegree pathGraphFourMiddleEdge v) = 1) ∧
        (s(u, v) ∉ pathGraphFourMiddleEdge →
          edgeSubsetDegree pathGraphFourMiddleEdge u +
            edgeSubsetDegree pathGraphFourMiddleEdge v = 1 ∨
            ((pathGraph 4).degree u - edgeSubsetDegree pathGraphFourMiddleEdge u) +
              ((pathGraph 4).degree v - edgeSubsetDegree pathGraphFourMiddleEdge v) = 2) := by
  refine ⟨⟨s((1 : Fin 4), (2 : Fin 4)), by simp⟩, ?_, ?_⟩
  · refine ssubset_of_subset_of_ne ?_ ?_
    · intro e he
      rw [mem_pathGraphFourMiddleEdge_iff] at he
      subst he
      rw [(pathGraph 4).mem_edgeFinset, (pathGraph 4).mem_edgeSet, pathGraph_adj]
      decide
    · intro heq
      have h01 : s((0 : Fin 4), (1 : Fin 4)) ∈ (pathGraph 4).edgeFinset := by
        rw [(pathGraph 4).mem_edgeFinset, (pathGraph 4).mem_edgeSet, pathGraph_adj]
        decide
      rw [← heq, mem_pathGraphFourMiddleEdge_iff] at h01
      exact absurd h01 (by decide)
  · decide

/-- Concrete intended-domain tree witness: the four-vertex path tree `SimpleGraph.pathGraph 4`
has conflict-free chromatic index `2`. -/
theorem conflictFreeChromaticIndex_pathGraph_four :
    (pathGraph 4).conflictFreeChromaticIndex = 2 :=
  (thm_tree isTree_pathGraph_four two_le_card_edgeFinset_pathGraph_four).mpr
    ⟨pathGraphFourMiddleEdge, pathGraphFourMiddleEdge_satisfies_thm_tree⟩

end PathGraphFourWitness

section SubdividedStarWithLeafWitness

/-- Eight-vertex tree obtained from the subdivided claw $S(2, 2, 2)$ on `{0, 1, 2, 3, 4, 5, 6}`
by attaching one leaf `7` at the root `0`, providing an explicit tree with
$\chi'_{\mathrm{CF}}(T) = 3$. -/
@[expose] def subdividedStarWithLeaf : SimpleGraph (Fin 8) where
  Adj u v :=
    (u ≠ 0 ∧ (if u = 4 then 1 else if u = 5 then 2 else if u = 6 then 3 else 0) = v) ∨
      (v ≠ 0 ∧ (if v = 4 then 1 else if v = 5 then 2 else if v = 6 then 3 else 0) = u)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Computable decidability of adjacency in `subdividedStarWithLeaf`. -/
instance instDecidableRelSubdividedStarWithLeafAdj :
    DecidableRel subdividedStarWithLeaf.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u ≠ 0 ∧ (if u = 4 then 1 else if u = 5 then 2 else if u = 6 then 3 else 0) = v) ∨
      (v ≠ 0 ∧ (if v = 4 then 1 else if v = 5 then 2 else if v = 6 then 3 else 0) = u)))

/-- Adjacency characterization for `subdividedStarWithLeaf`. -/
@[simp, grind =]
theorem subdividedStarWithLeaf_adj (u v : Fin 8) :
    subdividedStarWithLeaf.Adj u v ↔
      (u ≠ 0 ∧ (if u = 4 then 1 else if u = 5 then 2 else if u = 6 then 3 else 0) = v) ∨
        (v ≠ 0 ∧ (if v = 4 then 1 else if v = 5 then 2 else if v = 6 then 3 else 0) = u) :=
  Iff.rfl

private theorem reachable_zero_subdividedStarWithLeaf (v : Fin 8) :
    subdividedStarWithLeaf.Reachable v 0 := by
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (v := 1) (by decide)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (v := 2) (by decide)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (v := 3) (by decide)).trans (Adj.reachable (by decide))
  · exact Adj.reachable (by decide)

/-- The eight-vertex graph `subdividedStarWithLeaf` is a tree. -/
theorem isTree_subdividedStarWithLeaf : subdividedStarWithLeaf.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (reachable_zero_subdividedStarWithLeaf u).trans
    (reachable_zero_subdividedStarWithLeaf v).symm⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  decide

/-- The tree `subdividedStarWithLeaf` has `7` edges, hence satisfies `2 ≤ T.edgeFinset.card`. -/
theorem two_le_card_edgeFinset_subdividedStarWithLeaf :
    2 ≤ subdividedStarWithLeaf.edgeFinset.card := by
  have h : subdividedStarWithLeaf.edgeFinset.card = 7 := by decide
  omega

private theorem card_filter_singleton_mem {α : Type*} [DecidableEq α] (a : α) (F : Finset α) :
    (({a} : Finset α).filter (· ∈ F)).card = if a ∈ F then 1 else 0 := by
  rw [Finset.filter_singleton]
  split_ifs <;> simp

private theorem card_filter_pair_mem {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (F : Finset α) :
    (({a, b} : Finset α).filter (· ∈ F)).card =
      (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) := by
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hab]

private theorem edgeSubsetDegree_subdividedStarWithLeaf_eq
    {F : Finset (Sym2 (Fin 8))} (hF : F ⊆ subdividedStarWithLeaf.edgeFinset) :
    let b := fun e : Sym2 (Fin 8) ↦ if e ∈ F then 1 else 0
    edgeSubsetDegree F 0 = b s(0, 1) + b s(0, 2) + b s(0, 3) + b s(0, 7) ∧
    edgeSubsetDegree F 1 = b s(0, 1) + b s(1, 4) ∧
    edgeSubsetDegree F 2 = b s(0, 2) + b s(2, 5) ∧
    edgeSubsetDegree F 3 = b s(0, 3) + b s(3, 6) ∧
    edgeSubsetDegree F 4 = b s(1, 4) ∧
    edgeSubsetDegree F 5 = b s(2, 5) ∧
    edgeSubsetDegree F 6 = b s(3, 6) ∧
    edgeSubsetDegree F 7 = b s(0, 7) := by
  have hinc : ∀ u : Fin 8, F.filter (u ∈ ·) =
      (subdividedStarWithLeaf.edgeFinset.filter (u ∈ ·)).filter (· ∈ F) := fun u ↦ by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨heF, hu⟩ ↦ ⟨⟨hF heF, hu⟩, heF⟩, fun ⟨⟨_, hu⟩, heF⟩ ↦ ⟨heF, hu⟩⟩
  have h0 : subdividedStarWithLeaf.edgeFinset.filter ((0 : Fin 8) ∈ ·) =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 7)} := by decide
  have h1 : subdividedStarWithLeaf.edgeFinset.filter ((1 : Fin 8) ∈ ·) =
      {s(0, 1), s(1, 4)} := by decide
  have h2 : subdividedStarWithLeaf.edgeFinset.filter ((2 : Fin 8) ∈ ·) =
      {s(0, 2), s(2, 5)} := by decide
  have h3 : subdividedStarWithLeaf.edgeFinset.filter ((3 : Fin 8) ∈ ·) =
      {s(0, 3), s(3, 6)} := by decide
  have h4 : subdividedStarWithLeaf.edgeFinset.filter ((4 : Fin 8) ∈ ·) = {s(1, 4)} := by decide
  have h5 : subdividedStarWithLeaf.edgeFinset.filter ((5 : Fin 8) ∈ ·) = {s(2, 5)} := by decide
  have h6 : subdividedStarWithLeaf.edgeFinset.filter ((6 : Fin 8) ∈ ·) = {s(3, 6)} := by decide
  have h7 : subdividedStarWithLeaf.edgeFinset.filter ((7 : Fin 8) ∈ ·) = {s(0, 7)} := by decide
  intro b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [edgeSubsetDegree_apply, hinc 0, h0]
    by_cases h01 : s((0 : Fin 8), 1) ∈ F <;>
      by_cases h02 : s((0 : Fin 8), 2) ∈ F <;>
      by_cases h03 : s((0 : Fin 8), 3) ∈ F <;>
      by_cases h07 : s((0 : Fin 8), 7) ∈ F <;>
      simp [Finset.filter_insert, Finset.filter_singleton, b, h01, h02, h03, h07]
  · rw [edgeSubsetDegree_apply, hinc 1, h1, card_filter_pair_mem (by decide) F]
  · rw [edgeSubsetDegree_apply, hinc 2, h2, card_filter_pair_mem (by decide) F]
  · rw [edgeSubsetDegree_apply, hinc 3, h3, card_filter_pair_mem (by decide) F]
  · rw [edgeSubsetDegree_apply, hinc 4, h4, card_filter_singleton_mem]
  · rw [edgeSubsetDegree_apply, hinc 5, h5, card_filter_singleton_mem]
  · rw [edgeSubsetDegree_apply, hinc 6, h6, card_filter_singleton_mem]
  · rw [edgeSubsetDegree_apply, hinc 7, h7, card_filter_singleton_mem]

/-- The tree `subdividedStarWithLeaf` is not $2$-conflict-free edge-colorable. -/
theorem not_isConflictFreeEdgeColorable_subdividedStarWithLeaf_two :
    ¬ subdividedStarWithLeaf.IsConflictFreeEdgeColorable 2 := by
  rw [isConflictFreeEdgeColorable_two_iff_exists_finset]
  rintro ⟨F, hF, hcond⟩
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := edgeSubsetDegree_subdividedStarWithLeaf_eq hF
  have hdeg0 : subdividedStarWithLeaf.degree 0 = 4 := by decide
  have hdeg1 : subdividedStarWithLeaf.degree 1 = 2 := by decide
  have hdeg2 : subdividedStarWithLeaf.degree 2 = 2 := by decide
  have hdeg3 : subdividedStarWithLeaf.degree 3 = 2 := by decide
  have hdeg4 : subdividedStarWithLeaf.degree 4 = 1 := by decide
  have hdeg5 : subdividedStarWithLeaf.degree 5 = 1 := by decide
  have hdeg6 : subdividedStarWithLeaf.degree 6 = 1 := by decide
  have hdeg7 : subdividedStarWithLeaf.degree 7 = 1 := by decide
  have hd1_eq : edgeSubsetDegree F 1 = 1 := by
    have hc := hcond 1 4 (by decide)
    rw [hd1, hd4, hdeg1, hdeg4] at hc
    rw [hd1]
    by_cases h01 : s((0 : Fin 8), 1) ∈ F <;> by_cases h14 : s((1 : Fin 8), 4) ∈ F <;> simp_all
  have hd2_eq : edgeSubsetDegree F 2 = 1 := by
    have hc := hcond 2 5 (by decide)
    rw [hd2, hd5, hdeg2, hdeg5] at hc
    rw [hd2]
    by_cases h02 : s((0 : Fin 8), 2) ∈ F <;> by_cases h25 : s((2 : Fin 8), 5) ∈ F <;> simp_all
  have hd3_eq : edgeSubsetDegree F 3 = 1 := by
    have hc := hcond 3 6 (by decide)
    rw [hd3, hd6, hdeg3, hdeg6] at hc
    rw [hd3]
    by_cases h03 : s((0 : Fin 8), 3) ∈ F <;> by_cases h36 : s((3 : Fin 8), 6) ∈ F <;> simp_all
  have hc07 := hcond 0 7 (by decide)
  have hc01 := hcond 0 1 (by decide)
  have hc02 := hcond 0 2 (by decide)
  have hc03 := hcond 0 3 (by decide)
  rw [hd0, hd7, hdeg0, hdeg7] at hc07
  rw [hd1_eq, hd0, hdeg0, hdeg1] at hc01
  rw [hd2_eq, hd0, hdeg0, hdeg2] at hc02
  rw [hd3_eq, hd0, hdeg0, hdeg3] at hc03
  by_cases h01 : s((0 : Fin 8), 1) ∈ F <;>
    by_cases h02 : s((0 : Fin 8), 2) ∈ F <;>
    by_cases h03 : s((0 : Fin 8), 3) ∈ F <;>
    by_cases h07 : s((0 : Fin 8), 7) ∈ F <;>
    simp_all

/-- Concrete negative benchmark tree for `thm_tree` (and member of the family in
`\label{prob:tree-three}`): the eight-vertex tree `subdividedStarWithLeaf` has conflict-free
chromatic index `3`. -/
theorem conflictFreeChromaticIndex_subdividedStarWithLeaf :
    subdividedStarWithLeaf.conflictFreeChromaticIndex = 3 := by
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, conflictFreeChromaticIndex_eq_succ_iff]
  refine ⟨?_, not_isConflictFreeEdgeColorable_subdividedStarWithLeaf_two⟩
  exact (subdividedStarWithLeaf.conflictFreeChromaticIndex_le_iff_isConflictFreeEdgeColorable 3).mp
    (conflictFreeChromaticIndex_le_three_of_isTree isTree_subdividedStarWithLeaf)

end SubdividedStarWithLeafWitness

end Papers.arxiv_2604_24183
