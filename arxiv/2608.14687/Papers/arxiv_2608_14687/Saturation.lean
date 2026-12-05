module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Pawel Pralat,
   "Triangle-Saturated Graphs in the Semi-Random Graph Process", arXiv:2608.14687,
   https://arxiv.org/abs/2608.14687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.FreeProcess.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Graph Saturation, Open and Closed Non-Edge Pairs, and Triangle-Saturated Benchmarks

This module develops the deterministic graph-theoretic foundations for $H$-saturation and
triangle-saturation ($K_3$-saturation) used to analyze the semi-random graph process in
`arXiv:2608.14687`, reusing the canonical `SimpleGraph.IsSaturated`, `SimpleGraph.openEdgeSet`, and
`SimpleGraph.saturationNumber` definitions from `PaperLib.Probability.Combinatorics.FreeProcess`:

1. **General $H$-saturation and triangle-saturation**: we characterize `H.IsSaturated G` in terms
   of adding missing edges `SimpleGraph.edge u v` (`isSaturated_iff_forall_not_free_sup_edge`) and
   establish isomorphism invariance (`isSaturated_congr`). Specializing `H` to
   `(⊤ : SimpleGraph (Fin 3))` yields `IsTriangleSaturated G`, which we prove is invariant under
   graph isomorphism and equivalent to order-theoretic maximality with respect to
   `SimpleGraph.CliqueFree 3`.
2. **Open and closed non-edge pairs**: for distinct non-adjacent vertices `a` and `b` of `G`,
   `IsOpenPair G a b` expresses that `G ⊔ SimpleGraph.edge a b` remains triangle-free (shown
   equivalent to `s(a, b) ∈ (⊤ : SimpleGraph V).openEdgeSet (⊤ : SimpleGraph (Fin 3)) G`),
   whereas `IsClosedPair G a b` expresses that `a` and `b` share a common neighbor in `G`. We prove
   that adding `ab` creates a new $3$-clique if and only if `a` and `b` have a common neighbor,
   deduce the complementarity of open and closed non-edges in triangle-free graphs, derive the
   unconditional non-saturation criterion `not_isTriangleSaturated_of_not_adj_not_closed`, and
   characterize single-edge step-closure of common neighbors
   (`exists_common_neighbor_sup_edge_iff`).
3. **Classical benchmarks and extremal edge lower bound**: we verify that every star graph
   `SimpleGraph.starGraph r` (having `|V| - 1` edges) and every complete bipartite graph
   `completeBipartiteGraph A B` with nonempty parts is triangle-saturated, prove that every
   triangle-saturated graph on a nonempty vertex type is connected (in fact of diameter at most
   `2`), deduce the `|V| - 1` edge lower bound via spanning trees (and `n - 1 ≤
   SimpleGraph.saturationNumber n (⊤ : SimpleGraph (Fin 3))`), and provide concrete positive and
   negative witnesses on `Fin 3`.

## Main declarations

* `Papers.arxiv_2608_14687.isSaturated_iff_forall_not_free_sup_edge`,
  `Papers.arxiv_2608_14687.isSaturated_congr`:
  edge-addition characterization and isomorphism invariance of `SimpleGraph.IsSaturated`.
* `Papers.arxiv_2608_14687.IsTriangleSaturated`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_def`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_iff`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_iff_maximal`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_congr`:
  triangle-saturation ($K_3$-saturation) and maximal triangle-freeness.
* `Papers.arxiv_2608_14687.IsOpenPair`, `Papers.arxiv_2608_14687.isOpenPair_def`,
  `Papers.arxiv_2608_14687.isOpenPair_iff`,
  `Papers.arxiv_2608_14687.isOpenPair_iff_mem_openEdgeSet`,
  `Papers.arxiv_2608_14687.IsOpenPair.symm`,
  `Papers.arxiv_2608_14687.isOpenPair_comm`:
  open non-edge pairs, `openEdgeSet` equivalence, and symmetry.
* `Papers.arxiv_2608_14687.IsClosedPair`, `Papers.arxiv_2608_14687.isClosedPair_def`,
  `Papers.arxiv_2608_14687.isClosedPair_iff`, `Papers.arxiv_2608_14687.IsClosedPair.symm`,
  `Papers.arxiv_2608_14687.isClosedPair_comm`,
  `Papers.arxiv_2608_14687.IsClosedPair.exists_common_neighbor_notMem_of_isIndepSet`:
  closed non-edge pairs, symmetry, and independent-set witness localization.
* `Papers.arxiv_2608_14687.creates_new_triangle_iff_exists_common_neighbor`,
  `Papers.arxiv_2608_14687.not_cliqueFree_sup_edge_iff_exists_common_neighbor`,
  `Papers.arxiv_2608_14687.isOpenPair_iff_not_isClosedPair`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_iff_no_isOpenPair`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_iff_forall_common_neighbor`,
  `Papers.arxiv_2608_14687.not_isTriangleSaturated_of_not_adj_not_closed`,
  `Papers.arxiv_2608_14687.instDecidableIsClosedPair`,
  `Papers.arxiv_2608_14687.instDecidableIsOpenPair`,
  `Papers.arxiv_2608_14687.instDecidableIsTriangleSaturated`:
  common-neighbor characterizations and finite decidability of triangle creation, open/closed
  pairs, and triangle-saturation.
* `Papers.arxiv_2608_14687.exists_common_neighbor_mono`,
  `Papers.arxiv_2608_14687.exists_common_neighbor_sup_edge_iff`,
  `Papers.arxiv_2608_14687.exists_common_neighbor_sup_edge_of_not_exists`,
  `Papers.arxiv_2608_14687.isClosedPair_sup_edge_of_not_isClosedPair`:
  monotonicity and single-edge step-closure of common neighbors and closed pairs.
* `Papers.arxiv_2608_14687.isTriangleSaturated_starGraph`,
  `Papers.arxiv_2608_14687.card_edgeFinset_starGraph`,
  `Papers.arxiv_2608_14687.connected_of_isTriangleSaturated`,
  `Papers.arxiv_2608_14687.sub_one_le_card_edgeFinset_of_isTriangleSaturated`,
  `Papers.arxiv_2608_14687.sub_one_le_saturationNumber_triangle`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_completeBipartiteGraph`,
  `Papers.arxiv_2608_14687.not_isTriangleSaturated_bot_fin_three`,
  `Papers.arxiv_2608_14687.not_isTriangleSaturated_top_fin_three`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_starGraph_fin_three`:
  classical triangle-saturated benchmarks, connectivity, extremal edge lower bound, and `Fin 3`
  witnesses.

## Source correspondence

Corresponds to `arXiv:2608.14687` (`main.tex`):

* Subsection 1.1 (lines 166–179): definitions of $H$-saturated and triangle-saturated
  (maximally triangle-free) graphs (`SimpleGraph.IsSaturated`, `IsTriangleSaturated`,
  `isTriangleSaturated_iff_maximal`), star and complete-bipartite benchmarks
  (`isTriangleSaturated_starGraph`, `card_edgeFinset_starGraph`,
  `isTriangleSaturated_completeBipartiteGraph`), and minimum edge count `n - 1`
  (`connected_of_isTriangleSaturated`, `sub_one_le_card_edgeFinset_of_isTriangleSaturated`,
  `sub_one_le_saturationNumber_triangle`).
* Subsection 2.1 (line 260) and Section 3–4 (lines 338–347, 535–538, 612–613): open and closed
  unordered non-edge pairs (`IsOpenPair`, `IsClosedPair`), open-pair characterization of
  triangle-saturation (`isTriangleSaturated_iff_no_isOpenPair`,
  `not_isTriangleSaturated_of_not_adj_not_closed`), independent-set localization of common
  neighbors (`IsClosedPair.exists_common_neighbor_notMem_of_isIndepSet`), and newly closed pairs
  under single-edge addition (`exists_common_neighbor_sup_edge_iff`,
  `exists_common_neighbor_sup_edge_of_not_exists`, `isClosedPair_sup_edge_of_not_isClosedPair`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_14687

/-! ### General `H`-saturation and triangle-saturation -/

section Saturation

private lemma fromEdgeSet_singleton_eq_edge {V : Type*} (u v : V) :
    SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V)) = SimpleGraph.edge u v := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, SimpleGraph.edge_adj]

/-- Characterization of `SimpleGraph.IsSaturated` in terms of adding missing single edges
`SimpleGraph.edge u v`. -/
theorem isSaturated_iff_forall_not_free_sup_edge {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} :
    H.IsSaturated G ↔
      H.Free G ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ H.Free (G ⊔ SimpleGraph.edge u v) := by
  rw [SimpleGraph.isSaturated_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp u v huv hna hfree
    refine hemp s(u, v) ?_
    rw [SimpleGraph.mem_openEdgeSet]
    refine ⟨?_, ?_, ?_⟩
    · simpa [SimpleGraph.mem_edgeSet] using huv
    · simpa [SimpleGraph.mem_edgeSet] using hna
    · rwa [fromEdgeSet_singleton_eq_edge]
  · intro hall e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_openEdgeSet, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
      SimpleGraph.mem_edgeSet, fromEdgeSet_singleton_eq_edge] at he
    exact hall u v he.1 he.2.1 he.2.2

/-- File-local helper transporting a single-edge addition along a graph isomorphism. -/
private def isoSupEdge {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eG : G₁ ≃g G₂) (u v : V₁) :
    (G₁ ⊔ SimpleGraph.edge u v) ≃g (G₂ ⊔ SimpleGraph.edge (eG u) (eG v)) where
  toEquiv := eG.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.sup_adj, SimpleGraph.edge_adj, eG.map_rel_iff,
      eG.injective.eq_iff, ne_eq]

private lemma isSaturated_imp_of_iso {W₁ W₂ V₁ V₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) (h : H₁.IsSaturated G₁) :
    H₂.IsSaturated G₂ := by
  rw [isSaturated_iff_forall_not_free_sup_edge] at h ⊢
  refine ⟨(SimpleGraph.free_congr eH eG).mp h.1, fun u' v' hu'v' hn' ↦ ?_⟩
  have huv : eG.symm u' ≠ eG.symm v' := fun heq ↦ hu'v' (eG.symm.injective heq)
  have hn : ¬ G₁.Adj (eG.symm u') (eG.symm v') := by
    intro hadj
    exact hn' (by simpa using eG.map_rel_iff.mpr hadj)
  have hnotfree := h.2 (eG.symm u') (eG.symm v') huv hn
  have eSup :
      (G₁ ⊔ SimpleGraph.edge (eG.symm u') (eG.symm v')) ≃g (G₂ ⊔ SimpleGraph.edge u' v') := by
    simpa only [RelIso.apply_symm_apply] using isoSupEdge eG (eG.symm u') (eG.symm v')
  exact mt (SimpleGraph.free_congr eH eSup).mpr hnotfree

/-- `SimpleGraph.IsSaturated` is invariant under graph isomorphisms in both arguments. -/
theorem isSaturated_congr {W₁ W₂ V₁ V₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    H₁.IsSaturated G₁ ↔ H₂.IsSaturated G₂ :=
  ⟨isSaturated_imp_of_iso eH eG, isSaturated_imp_of_iso eH.symm eG.symm⟩

/-- A simple graph `G` is triangle-saturated ($K_3$-saturated) if it is saturated with respect to
the complete graph `(⊤ : SimpleGraph (Fin 3))`. -/
def IsTriangleSaturated {V : Type*} (G : SimpleGraph V) : Prop :=
  (⊤ : SimpleGraph (Fin 3)).IsSaturated G

theorem isTriangleSaturated_def {V : Type*} (G : SimpleGraph V) :
    IsTriangleSaturated G = (⊤ : SimpleGraph (Fin 3)).IsSaturated G :=
  rfl

/-- `G` is triangle-saturated if and only if `G` is $3$-clique-free and adding an edge between any
two distinct non-adjacent vertices destroys $3$-clique-freeness. -/
theorem isTriangleSaturated_iff {V : Type*} {G : SimpleGraph V} :
    IsTriangleSaturated G ↔
      G.CliqueFree 3 ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
  simp only [isTriangleSaturated_def, isSaturated_iff_forall_not_free_sup_edge,
    ← SimpleGraph.cliqueFree_iff_free_top_fin]

/-- A simple graph is triangle-saturated if and only if it is a maximal $3$-clique-free graph on
its vertex type. -/
theorem isTriangleSaturated_iff_maximal {V : Type*} {G : SimpleGraph V} :
    IsTriangleSaturated G ↔ Maximal (fun G' : SimpleGraph V ↦ G'.CliqueFree 3) G := by
  rw [isTriangleSaturated_iff, maximal_iff_forall_gt]
  refine and_congr_right fun _ ↦ ⟨fun hsat G' hlt hG' ↦ ?_, fun hmax u v huv hn ↦ ?_⟩
  · obtain ⟨e, heG', heG⟩ := Set.exists_of_ssubset (SimpleGraph.edgeSet_strict_mono hlt)
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at heG' heG
    have hle : G ⊔ SimpleGraph.edge u v ≤ G' :=
      sup_le hlt.le ((G'.edge_le_iff).mpr (.inr heG'))
    exact hsat u v heG'.ne heG (hG'.anti hle)
  · exact hmax (G.lt_sup_edge u v huv hn)

/-- Triangle-saturation is invariant under graph isomorphism. -/
theorem isTriangleSaturated_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsTriangleSaturated G₁ ↔ IsTriangleSaturated G₂ :=
  isSaturated_congr .refl e

end Saturation

/-! ### Open and closed unordered non-edge pairs -/

section Pairs

/-- An unordered non-edge pair `{a, b}` in `G` is *open* if `a` and `b` are distinct and
non-adjacent in `G`, and `G ⊔ SimpleGraph.edge a b` has no $3$-cliques. -/
def IsOpenPair {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ (G ⊔ SimpleGraph.edge a b).CliqueFree 3

theorem isOpenPair_def {V : Type*} (G : SimpleGraph V) (a b : V) :
    IsOpenPair G a b = (a ≠ b ∧ ¬ G.Adj a b ∧ (G ⊔ SimpleGraph.edge a b).CliqueFree 3) :=
  rfl

@[simp, grind =]
theorem isOpenPair_iff {V : Type*} {G : SimpleGraph V} {a b : V} :
    IsOpenPair G a b ↔ a ≠ b ∧ ¬ G.Adj a b ∧ (G ⊔ SimpleGraph.edge a b).CliqueFree 3 :=
  Iff.rfl

/-- `IsOpenPair G a b` holds if and only if `s(a, b)` belongs to the canonical `PaperLib`
open-edge set `(⊤ : SimpleGraph V).openEdgeSet (⊤ : SimpleGraph (Fin 3)) G`. -/
theorem isOpenPair_iff_mem_openEdgeSet {V : Type*} {G : SimpleGraph V} {a b : V} :
    IsOpenPair G a b ↔
      s(a, b) ∈ (⊤ : SimpleGraph V).openEdgeSet (⊤ : SimpleGraph (Fin 3)) G := by
  rw [isOpenPair_iff, SimpleGraph.mem_openEdgeSet, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
    SimpleGraph.mem_edgeSet, fromEdgeSet_singleton_eq_edge,
    ← SimpleGraph.cliqueFree_iff_free_top_fin]

/-- Symmetry of `IsOpenPair` in the two vertices. -/
theorem IsOpenPair.symm {V : Type*} {G : SimpleGraph V} {a b : V} (h : IsOpenPair G a b) :
    IsOpenPair G b a :=
  ⟨h.1.symm, mt SimpleGraph.Adj.symm h.2.1, SimpleGraph.edge_comm a b ▸ h.2.2⟩

/-- Commutativity of `IsOpenPair`. -/
theorem isOpenPair_comm {V : Type*} {G : SimpleGraph V} {a b : V} :
    IsOpenPair G a b ↔ IsOpenPair G b a :=
  ⟨IsOpenPair.symm, IsOpenPair.symm⟩

/-- An unordered non-edge pair `{a, b}` in `G` is *closed* if `a` and `b` are distinct and
non-adjacent in `G`, and `a` and `b` share at least one common neighbor in `G`. -/
def IsClosedPair {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ ∃ w : V, G.Adj w a ∧ G.Adj w b

theorem isClosedPair_def {V : Type*} (G : SimpleGraph V) (a b : V) :
    IsClosedPair G a b = (a ≠ b ∧ ¬ G.Adj a b ∧ ∃ w : V, G.Adj w a ∧ G.Adj w b) :=
  rfl

@[simp, grind =]
theorem isClosedPair_iff {V : Type*} {G : SimpleGraph V} {a b : V} :
    IsClosedPair G a b ↔ a ≠ b ∧ ¬ G.Adj a b ∧ ∃ w : V, G.Adj w a ∧ G.Adj w b :=
  Iff.rfl

/-- Symmetry of `IsClosedPair` in the two vertices. -/
theorem IsClosedPair.symm {V : Type*} {G : SimpleGraph V} {a b : V} (h : IsClosedPair G a b) :
    IsClosedPair G b a := by
  obtain ⟨hab, hn, w, hwa, hwb⟩ := h
  exact ⟨hab.symm, mt SimpleGraph.Adj.symm hn, w, hwb, hwa⟩

/-- Commutativity of `IsClosedPair`. -/
theorem isClosedPair_comm {V : Type*} {G : SimpleGraph V} {a b : V} :
    IsClosedPair G a b ↔ IsClosedPair G b a :=
  ⟨IsClosedPair.symm, IsClosedPair.symm⟩

/-- If `s` is an independent set in `G` and `b ∈ s`, any common neighbor witnessing
`IsClosedPair G a b` lies outside `s`. -/
theorem IsClosedPair.exists_common_neighbor_notMem_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {s : Set V} {a b : V} (hc : IsClosedPair G a b) (hs : G.IsIndepSet s) (hb : b ∈ s) :
    ∃ w ∉ s, G.Adj w a ∧ G.Adj w b := by
  obtain ⟨w, hwa, hwb⟩ := hc.2.2
  exact ⟨w, fun hws ↦ hs hws hb hwb.ne hwb, hwa, hwb⟩

/-- Adding a missing edge between distinct non-adjacent vertices `a` and `b` creates a $3$-clique
not already present in `G` if and only if `a` and `b` have a common neighbor in `G`. -/
theorem creates_new_triangle_iff_exists_common_neighbor {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    (∃ t : Finset V, ¬ G.IsNClique 3 t ∧ (G ⊔ SimpleGraph.edge a b).IsNClique 3 t) ↔
      ∃ w : V, G.Adj w a ∧ G.Adj w b := by
  classical
  constructor
  · rintro ⟨t, hnt, ht⟩
    have ha : a ∈ t := by
      by_contra hna
      have hset : (t : Set V) \ {a} = t :=
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hna)
      exact hnt ⟨hset ▸ ht.isClique.sdiff_of_sup_edge, ht.card_eq⟩
    have hb : b ∈ t := by
      by_contra hnb
      have ht' : (G ⊔ SimpleGraph.edge b a).IsNClique 3 t := SimpleGraph.edge_comm a b ▸ ht
      have hset : (t : Set V) \ {b} = t :=
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hnb)
      exact hnt ⟨hset ▸ ht'.isClique.sdiff_of_sup_edge, ht.card_eq⟩
    have hba : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard : #((t.erase a).erase b) = 1 := by
      rw [card_erase_of_mem hba, card_erase_of_mem ha, ht.card_eq]
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hwmem : w ∈ (t.erase a).erase b := hw ▸ mem_singleton_self w
    rw [mem_erase, mem_erase] at hwmem
    obtain ⟨hwb, hwa, hwt⟩ := hwmem
    have hadj_a : (G ⊔ SimpleGraph.edge a b).Adj w a := ht.isClique hwt ha hwa
    have hadj_b : (G ⊔ SimpleGraph.edge a b).Adj w b := ht.isClique hwt hb hwb
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hwa, hwb,
      false_and, or_false] at hadj_a hadj_b
    exact ⟨w, hadj_a, hadj_b⟩
  · rintro ⟨w, hwa, hwb⟩
    refine ⟨{w, a, b}, ?_, ?_⟩
    · rw [SimpleGraph.is3Clique_triple_iff]
      exact fun h ↦ hn h.2.2
    · rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨.inl hwa, .inl hwb, .inr ((SimpleGraph.edge_adj a b a b).mpr ⟨.inl ⟨rfl, rfl⟩, hab⟩)⟩

/-- In a $3$-clique-free graph `G`, adding the missing edge between distinct non-adjacent vertices
`a` and `b` creates a $3$-clique if and only if `a` and `b` have a common neighbor in `G`. -/
theorem not_cliqueFree_sup_edge_iff_exists_common_neighbor {V : Type*} {G : SimpleGraph V}
    {a b : V} (hG : G.CliqueFree 3) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    ¬ (G ⊔ SimpleGraph.edge a b).CliqueFree 3 ↔ ∃ w : V, G.Adj w a ∧ G.Adj w b := by
  rw [← creates_new_triangle_iff_exists_common_neighbor hab hn]
  exact ⟨fun h ↦ let ⟨t, ht⟩ := not_forall_not.mp h; ⟨t, hG t, ht⟩,
    fun ⟨_, _, ht⟩ ↦ ht.not_cliqueFree⟩

/-- In a $3$-clique-free graph `G`, a distinct non-adjacent pair `{a, b}` is open if and only if
it is not closed. -/
theorem isOpenPair_iff_not_isClosedPair {V : Type*} {G : SimpleGraph V} {a b : V}
    (hG : G.CliqueFree 3) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    IsOpenPair G a b ↔ ¬ IsClosedPair G a b := by
  rw [isOpenPair_iff, isClosedPair_iff,
    ← not_cliqueFree_sup_edge_iff_exists_common_neighbor hG hab hn]
  simp [hab, hn]

/-- A simple graph `G` is triangle-saturated if and only if it is $3$-clique-free and contains no
open non-edge pair. -/
theorem isTriangleSaturated_iff_no_isOpenPair {V : Type*} {G : SimpleGraph V} :
    IsTriangleSaturated G ↔ G.CliqueFree 3 ∧ ∀ a b : V, ¬ IsOpenPair G a b := by
  rw [isTriangleSaturated_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ ?_
  simp only [isOpenPair_iff, not_and]

/-- A simple graph `G` is triangle-saturated if and only if it is $3$-clique-free and every pair
of distinct non-adjacent vertices shares a common neighbor in `G`. -/
theorem isTriangleSaturated_iff_forall_common_neighbor {V : Type*} {G : SimpleGraph V} :
    IsTriangleSaturated G ↔
      G.CliqueFree 3 ∧ ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃ w : V, G.Adj w a ∧ G.Adj w b := by
  rw [isTriangleSaturated_iff]
  refine and_congr_right fun hG ↦ forall₂_congr fun a b ↦ imp_congr_right fun hab ↦
    imp_congr_right fun hn ↦ ?_
  exact not_cliqueFree_sup_edge_iff_exists_common_neighbor hG hab hn

/-- If `a` and `b` are distinct, non-adjacent in `G`, and do not form a closed pair in `G`, then
`G` is not triangle-saturated (without assuming `G.CliqueFree 3`). -/
theorem not_isTriangleSaturated_of_not_adj_not_closed {V : Type*} {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (hnc : ¬ IsClosedPair G a b) :
    ¬ IsTriangleSaturated G := by
  rw [isTriangleSaturated_iff_forall_common_neighbor]
  rintro ⟨_, hsat⟩
  exact hnc ⟨hab, hn, hsat a b hab hn⟩

/-- Decidability of `IsClosedPair G a b` on finite graphs with decidable equality and adjacency. -/
instance instDecidableIsClosedPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Decidable (IsClosedPair G a b) :=
  decidable_of_iff' _ isClosedPair_iff

/-- Decidability of `IsOpenPair G a b` on finite graphs with decidable equality and adjacency. -/
instance instDecidableIsOpenPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Decidable (IsOpenPair G a b) :=
  decidable_of_iff (a ≠ b ∧ ¬ G.Adj a b ∧ (G ⊔ SimpleGraph.edge a b).cliqueFinset 3 = ∅)
    (by rw [isOpenPair_iff, SimpleGraph.cliqueFinset_eq_empty_iff])

/-- Decidability of `IsTriangleSaturated G` on finite graphs with decidable equality and
adjacency. -/
instance instDecidableIsTriangleSaturated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsTriangleSaturated G) :=
  decidable_of_iff
    (G.cliqueFinset 3 = ∅ ∧ ∀ a b : V, a ≠ b → ¬ G.Adj a b → ∃ w : V, G.Adj w a ∧ G.Adj w b)
    (by rw [isTriangleSaturated_iff_forall_common_neighbor, SimpleGraph.cliqueFinset_eq_empty_iff])

/-- Existence of a common neighbor is monotone with respect to graph inclusion. -/
theorem exists_common_neighbor_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {a b : V} :
    (∃ w : V, G₁.Adj w a ∧ G₁.Adj w b) → ∃ w : V, G₂.Adj w a ∧ G₂.Adj w b :=
  fun ⟨w, hwa, hwb⟩ ↦ ⟨w, hle hwa, hle hwb⟩

/-- For distinct vertices `a ≠ b`, `a` and `b` share a common neighbor in `G ⊔ SimpleGraph.edge u v`
if and only if they already share a common neighbor in `G`, or `u ≠ v` and one endpoint of `uv`
coincides with `a` or `b` while the other endpoint is adjacent in `G` to the remaining vertex. -/
theorem exists_common_neighbor_sup_edge_iff {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (hab : a ≠ b) :
    (∃ w : V, (G ⊔ SimpleGraph.edge u v).Adj w a ∧ (G ⊔ SimpleGraph.edge u v).Adj w b) ↔
      (∃ w : V, G.Adj w a ∧ G.Adj w b) ∨
        u ≠ v ∧ ((v = a ∧ G.Adj u b) ∨ (u = a ∧ G.Adj v b) ∨
          (v = b ∧ G.Adj u a) ∨ (u = b ∧ G.Adj v a)) := by
  constructor
  · rintro ⟨w, hwa | hwa, hwb | hwb⟩
    · exact .inl ⟨w, hwa, hwb⟩
    · rw [SimpleGraph.edge_adj] at hwb
      rcases hwb with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hwne⟩
      · exact .inr ⟨hwne, .inr (.inr (.inl ⟨rfl, hwa⟩))⟩
      · exact .inr ⟨hwne.symm, .inr (.inr (.inr ⟨rfl, hwa⟩))⟩
    · rw [SimpleGraph.edge_adj] at hwa
      rcases hwa with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hwne⟩
      · exact .inr ⟨hwne, .inl ⟨rfl, hwb⟩⟩
      · exact .inr ⟨hwne.symm, .inr (.inl ⟨rfl, hwb⟩)⟩
    · rw [SimpleGraph.edge_adj] at hwa hwb
      rcases hwa with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hwne⟩ <;>
        rcases hwb with ⟨⟨h1, rfl⟩ | ⟨h1, rfl⟩, _⟩
      · exact (hab rfl).elim
      · exact (hwne h1).elim
      · exact (hwne h1).elim
      · exact (hab rfl).elim
  · rintro (hG | ⟨huv, ⟨rfl, hub⟩ | ⟨rfl, hvb⟩ | ⟨rfl, hua⟩ | ⟨rfl, hva⟩⟩)
    · exact exists_common_neighbor_mono le_sup_left hG
    · exact ⟨u, .inr ((SimpleGraph.edge_adj u v u v).mpr ⟨.inl ⟨rfl, rfl⟩, huv⟩), .inl hub⟩
    · exact ⟨v, .inr ((SimpleGraph.edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩), .inl hvb⟩
    · exact ⟨u, .inl hua, .inr ((SimpleGraph.edge_adj u v u v).mpr ⟨.inl ⟨rfl, rfl⟩, huv⟩)⟩
    · exact ⟨v, .inl hva, .inr ((SimpleGraph.edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, huv.symm⟩)⟩

/-- Single-edge step-closure rule for common neighbors: if `a ≠ b` had no common neighbor in `G`
and gains a common neighbor in `G ⊔ SimpleGraph.edge u v`, then `{a, b}` consists of one of `u, v`
together with a `G`-neighbor of the other. -/
theorem exists_common_neighbor_sup_edge_of_not_exists {V : Type*} {G : SimpleGraph V}
    {a b u v : V} (hab : a ≠ b) (hn : ¬ ∃ w : V, G.Adj w a ∧ G.Adj w b)
    (hsup : ∃ w : V, (G ⊔ SimpleGraph.edge u v).Adj w a ∧ (G ⊔ SimpleGraph.edge u v).Adj w b) :
    (v = a ∧ G.Adj u b) ∨ (u = a ∧ G.Adj v b) ∨ (v = b ∧ G.Adj u a) ∨ (u = b ∧ G.Adj v a) :=
  (((exists_common_neighbor_sup_edge_iff hab).mp hsup).resolve_left hn).2

/-- Single-edge step-closure rule for `IsClosedPair`: if `{a, b}` is not closed in `G` and becomes
closed in `G ⊔ SimpleGraph.edge u v`, then `{a, b}` consists of one of `u, v` together with a
`G`-neighbor of the other. -/
theorem isClosedPair_sup_edge_of_not_isClosedPair {V : Type*} {G : SimpleGraph V}
    {a b u v : V} (hnc : ¬ IsClosedPair G a b) (hc : IsClosedPair (G ⊔ SimpleGraph.edge u v) a b) :
    (v = a ∧ G.Adj u b) ∨ (u = a ∧ G.Adj v b) ∨ (v = b ∧ G.Adj u a) ∨ (u = b ∧ G.Adj v a) := by
  obtain ⟨hab, hnab, hsup⟩ := hc
  have hn : ¬ G.Adj a b := fun hadj ↦ hnab (.inl hadj)
  have hnw : ¬ ∃ w : V, G.Adj w a ∧ G.Adj w b := fun hw ↦ hnc ⟨hab, hn, hw⟩
  exact exists_common_neighbor_sup_edge_of_not_exists hab hnw hsup

end Pairs

/-! ### Classical benchmarks and extremal edge lower bound -/

section Benchmarks

/-- Every star graph `SimpleGraph.starGraph r` is triangle-saturated. -/
theorem isTriangleSaturated_starGraph {V : Type*} (r : V) :
    IsTriangleSaturated (SimpleGraph.starGraph r) := by
  rw [isTriangleSaturated_iff_forall_common_neighbor]
  refine ⟨SimpleGraph.cliqueFree_starGraph_three r, fun a b hab hn ↦ ?_⟩
  rw [SimpleGraph.starGraph_adj] at hn
  have har : r ≠ a := fun h ↦ hn ⟨hab, .inl h.symm⟩
  have hbr : r ≠ b := fun h ↦ hn ⟨hab, .inr h.symm⟩
  exact ⟨r, SimpleGraph.starGraph_center_adj har, SimpleGraph.starGraph_center_adj hbr⟩

/-- On a finite vertex type `V`, the star graph centered at `r` has `Fintype.card V - 1` edges. -/
theorem card_edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    #(SimpleGraph.starGraph r).edgeFinset = Fintype.card V - 1 := by
  have h := (SimpleGraph.isTree_starGraph r).card_edgeFinset
  lia

/-- Every triangle-saturated graph on a nonempty vertex type is connected. -/
theorem connected_of_isTriangleSaturated {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (hG : IsTriangleSaturated G) : G.Connected := by
  rw [isTriangleSaturated_iff_forall_common_neighbor] at hG
  refine (SimpleGraph.connected_iff G).mpr ⟨fun u v ↦ ?_, ‹Nonempty V›⟩
  obtain rfl | huv := eq_or_ne u v
  · exact .rfl
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨w, hwu, hwv⟩ := hG.2 u v huv hadj
      exact hwu.symm.reachable.trans hwv.reachable

/-- Every triangle-saturated graph on a finite vertex type `V` has at least `Fintype.card V - 1`
edges. -/
theorem sub_one_le_card_edgeFinset_of_isTriangleSaturated {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTriangleSaturated G) :
    Fintype.card V - 1 ≤ #G.edgeFinset := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hconn : G.Connected := connected_of_isTriangleSaturated hG
    obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
    classical
    have hcard : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
    have hmono : #T.edgeFinset ≤ #G.edgeFinset :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    lia

/-- Every triangle-saturated graph on `Fin n` has at least `n - 1` edges, so
`n - 1 ≤ SimpleGraph.saturationNumber n (⊤ : SimpleGraph (Fin 3))`. -/
theorem sub_one_le_saturationNumber_triangle (n : ℕ) :
    n - 1 ≤ SimpleGraph.saturationNumber n (⊤ : SimpleGraph (Fin 3)) := by
  classical
  rw [SimpleGraph.saturationNumber_def, SimpleGraph.hostSaturationNumber_def]
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free (⊥ : SimpleGraph (Fin n)) := by
    rw [← SimpleGraph.cliqueFree_iff_free_top_fin]
    intro s hs
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := Finset.card_eq_three.mp hs.2
    exact hs.1 (by simp) (by simp) hab
  have hne : {G : SimpleGraph (Fin n) |
      (⊤ : SimpleGraph (Fin n)).IsHostSaturated (⊤ : SimpleGraph (Fin 3)) G}.Nonempty :=
    (SimpleGraph.nonempty_setOf_isHostSaturated_iff _ _).mpr hfree
  obtain ⟨G, hG⟩ := hne
  refine le_csInf ⟨G.edgeSet.ncard, G, hG, rfl⟩ ?_
  rintro _ ⟨G', hG', rfl⟩
  have hsat : IsTriangleSaturated G' := by
    rw [isTriangleSaturated_def, ← SimpleGraph.isHostSaturated_top_iff]
    exact hG'
  have hcard := sub_one_le_card_edgeFinset_of_isTriangleSaturated hsat
  simpa only [Fintype.card_fin, ← SimpleGraph.coe_edgeFinset G', Set.ncard_coe_finset] using hcard

/-- Every complete bipartite graph `completeBipartiteGraph A B` with nonempty parts `A` and `B`
is triangle-saturated. -/
theorem isTriangleSaturated_completeBipartiteGraph {A B : Type*} [Nonempty A] [Nonempty B] :
    IsTriangleSaturated (completeBipartiteGraph A B) := by
  rw [isTriangleSaturated_iff_forall_common_neighbor]
  refine ⟨?_, fun u v huv hn ↦ ?_⟩
  · classical
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp ht
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> simp at hxy hxz hyz
  · rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · obtain ⟨b₀⟩ := ‹Nonempty B›
      exact ⟨.inr b₀, by simp, by simp⟩
    · simp at hn
    · simp at hn
    · obtain ⟨a₀⟩ := ‹Nonempty A›
      exact ⟨.inl a₀, by simp, by simp⟩

/-- The empty graph on `Fin 3` is not triangle-saturated. -/
theorem not_isTriangleSaturated_bot_fin_three :
    ¬ IsTriangleSaturated (⊥ : SimpleGraph (Fin 3)) := by
  refine not_isTriangleSaturated_of_not_adj_not_closed (a := 0) (b := 1) (by decide) (by simp) ?_
  simp

/-- The complete graph on `Fin 3` is not triangle-saturated because it contains a triangle. -/
theorem not_isTriangleSaturated_top_fin_three :
    ¬ IsTriangleSaturated (⊤ : SimpleGraph (Fin 3)) := by
  rw [isTriangleSaturated_def, SimpleGraph.isSaturated_iff]
  exact fun h ↦ h.1 .rfl

/-- Concrete positive witness: the star graph on `Fin 3` centered at `0` is triangle-saturated. -/
theorem isTriangleSaturated_starGraph_fin_three :
    IsTriangleSaturated (SimpleGraph.starGraph (0 : Fin 3)) :=
  isTriangleSaturated_starGraph 0

end Benchmarks

end Papers.arxiv_2608_14687
