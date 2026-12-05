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

public import PaperLib.Combinatorics.EdgeColoring.SubgraphConflictFree
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_24183.Defs

/-!
# Conflict-Free Chromatic Index Bounds for Bipartite and General Graphs

This module formalizes the upper bounds on the subgraph conflict-free chromatic index
$\chi'_{\mathrm{sCF}}(G)$ and conflict-free chromatic index $\chi'_{\mathrm{CF}}(G)$ for bipartite
graphs and general finite simple graphs from Jin and Gao (`arXiv:2604.24183`), proved entirely
under standard Lean axioms:

1. **Basic sandwich relation** (`\label{lem:basic-relation}`):
   $\chi'_{\mathrm{sCF}}(G) \le \chi'_{\mathrm{CF}}(G) \le \chi'_{\mathrm{sCF}}(G) + 1$.
2. **Bipartite upper bound and resolution of the bipartite conjecture**
   (`\label{subsec:bi}`, `\label{thm:bipartite}`, `\label{conj:bipartite}`):
   for every finite bipartite graph $G$ without isolated vertices, constructing a partial
   $2$-edge coloring from a matching covering a minimal $Y$-dominating set $D \subseteq X$
   together with chosen $D$-incident edges for uncovered vertices of $Y$ proves
   $\chi'_{\mathrm{sCF}}(G) \le 2$ and hence $\chi'_{\mathrm{CF}}(G) \le 3$.
3. **Logarithmic chromatic-number bound for general graphs**
   (`\label{subsec:general}`, `\label{thm:general-bound}`):
   by strong induction on $\chi(G)$, splitting a $(2k)$-coloring into two halves of $k$ color
   classes and combining the inductive subgraph coloring on internal edges with the bipartite
   $2$-coloring on cross edges yields
   $\chi'_{\mathrm{sCF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil$ and
   $\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil + 1$.

## Main declarations

- `Papers.arxiv_2604_24183.lem_basic_relation`:
  $\chi'_{\mathrm{sCF}}(G) \le \chi'_{\mathrm{CF}}(G) \le \chi'_{\mathrm{sCF}}(G) + 1$.
- `Papers.arxiv_2604_24183.isSubgraphConflictFreeEdgeColorable_two_of_isBipartite`:
  every finite bipartite graph without isolated vertices is $2$-subgraph-conflict-free
  edge-colorable.
- `Papers.arxiv_2604_24183.thm_bipartite`:
  $\chi'_{\mathrm{sCF}}(G) \le 2$ and $\chi'_{\mathrm{CF}}(G) \le 3$ for finite bipartite graphs
  without isolated vertices.
- `Papers.arxiv_2604_24183.conj_bipartite`:
  $\chi'_{\mathrm{CF}}(G) \le 3$ for finite bipartite graphs without isolated vertices.
- `Papers.arxiv_2604_24183.thm_general_bound`:
  $\chi'_{\mathrm{sCF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil$ and
  $\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil + 1$ for finite graphs without
  isolated vertices.

## Source correspondence

- `arxiv.tex`: Conjecture `\label{conj:bipartite}` (lines 113–116),
  Lemma `\label{lem:basic-relation}` (lines 121–124), Theorem `\label{thm:bipartite}`
  (lines 126–128) and Subsection `\label{subsec:bi}` (lines 213–239), Theorem
  `\label{thm:general-bound}` (lines 134–137) and Subsection `\label{subsec:general}`
  (lines 241–249).
-/

public section

namespace Papers.arxiv_2604_24183

open SimpleGraph

/-! ### Basic Relation Between $\chi'_{\mathrm{sCF}}$ and $\chi'_{\mathrm{CF}}$ -/

section BasicRelation

variable {V : Type*}

/-- Sandwich inequality relating the subgraph conflict-free chromatic index and the full
conflict-free chromatic index (`\label{lem:basic-relation}`):
$\chi'_{\mathrm{sCF}}(G) \le \chi'_{\mathrm{CF}}(G) \le \chi'_{\mathrm{sCF}}(G) + 1$. -/
theorem lem_basic_relation (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex ≤ G.conflictFreeChromaticIndex ∧
      G.conflictFreeChromaticIndex ≤ G.subgraphConflictFreeChromaticIndex + 1 :=
  ⟨G.subgraphConflictFreeChromaticIndex_le_conflictFreeChromaticIndex,
    G.conflictFreeChromaticIndex_le_subgraphConflictFreeChromaticIndex_add_one⟩

end BasicRelation

/-! ### Upper Bound for Bipartite Graphs -/

section BipartiteBound

variable {V : Type*}

/-- Auxiliary spanning subgraph built in the bipartite $2$-coloring construction: edges of the
matching `M` together with one chosen edge `(g y, y)` for each vertex `y ∈ Y \ M.verts`. -/
private def bipartiteColoringSubgraph {G : SimpleGraph V} {Y D : Set V}
    (M : G.Subgraph) (g : V → V)
    (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y) : SimpleGraph V where
  Adj u v :=
    M.Adj u v ∨ (v ∈ Y \ M.verts ∧ u = g v) ∨ (u ∈ Y \ M.verts ∧ v = g u)
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    rcases h with hM | h1 | h2
    · exact Or.inl hM.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  loopless := by
    refine ⟨fun u h ↦ ?_⟩
    rcases h with hM | ⟨⟨huY, _⟩, hu_eq⟩ | ⟨⟨huY, _⟩, hu_eq⟩
    · exact G.loopless.irrefl u (M.adj_sub hM)
    · have hadj : G.Adj (g u) u := (hg u huY).2
      rw [← hu_eq] at hadj
      exact G.loopless.irrefl u hadj
    · have hadj : G.Adj (g u) u := (hg u huY).2
      rw [← hu_eq] at hadj
      exact G.loopless.irrefl u hadj

private lemma bipartiteColoringSubgraph_le {G : SimpleGraph V} {Y D : Set V}
    (M : G.Subgraph) (g : V → V)
    (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y) :
    bipartiteColoringSubgraph M g hg ≤ G := by
  rintro u v (hM | ⟨⟨hvY, _⟩, rfl⟩ | ⟨⟨huY, _⟩, rfl⟩)
  · exact M.adj_sub hM
  · exact (hg v hvY).2
  · exact ((hg u huY).2).symm

/-- Orientation of matching edges incident to a vertex in `X`. -/
private lemma matching_adj_of_mem_left {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {M : G.Subgraph}
    (hM_adj : ∀ ⦃u v : V⦄, M.Adj u v →
      (u ∈ D ∧ v ∈ privateNeighborSet G D u) ∨ (v ∈ D ∧ u ∈ privateNeighborSet G D v))
    {x z : V} (hxX : x ∈ X) (hxz : M.Adj x z) :
    x ∈ D ∧ z ∈ privateNeighborSet G D x := by
  rcases hM_adj hxz with h | ⟨hzD, hxP⟩
  · exact h
  · exfalso
    have hxY : x ∈ Y := privateNeighborSet_subset_right hG hDX hzD hxP
    exact Set.disjoint_left.mp hG.disjoint hxX hxY

/-- Orientation of matching edges incident to a vertex in `Y`. -/
private lemma matching_adj_of_mem_right {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {M : G.Subgraph}
    (hM_adj : ∀ ⦃u v : V⦄, M.Adj u v →
      (u ∈ D ∧ v ∈ privateNeighborSet G D u) ∨ (v ∈ D ∧ u ∈ privateNeighborSet G D v))
    {w y : V} (hyY : y ∈ Y) (hwy : M.Adj w y) :
    w ∈ D ∧ y ∈ privateNeighborSet G D w := by
  rcases hM_adj hwy with h | ⟨hyD, _⟩
  · exact h
  · exfalso
    exact Set.disjoint_left.mp hG.disjoint (hDX hyD) hyY

/-- Orientation of color-`1` edges incident to a vertex in `X`. -/
private lemma uncovered_star_of_mem_left {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (M : G.Subgraph) (g : V → V)
    (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y) {x z : V} (hxX : x ∈ X)
    (h : (z ∈ Y \ M.verts ∧ x = g z) ∨ (x ∈ Y \ M.verts ∧ z = g x)) :
    z ∈ Y \ M.verts ∧ x = g z ∧ x ∈ D := by
  rcases h with ⟨hz, rfl⟩ | ⟨⟨hxY, _⟩, _⟩
  · exact ⟨hz, rfl, (hg z hz.1).1⟩
  · exfalso
    exact Set.disjoint_left.mp hG.disjoint hxX hxY

/-- Orientation of color-`1` edges incident to a vertex in `Y`. -/
private lemma uncovered_star_of_mem_right {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) (M : G.Subgraph) (g : V → V)
    (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y) {w y : V} (hyY : y ∈ Y)
    (h : (y ∈ Y \ M.verts ∧ w = g y) ∨ (w ∈ Y \ M.verts ∧ y = g w)) :
    y ∈ Y \ M.verts ∧ w = g y := by
  rcases h with hy | ⟨⟨hwY, _⟩, rfl⟩
  · exact hy
  · exfalso
    exact Set.disjoint_left.mp hG.disjoint (hDX (hg w hwY).1) hyY

/-- No vertex of `X \ D` is incident to any colored edge of `bipartiteColoringSubgraph`. -/
private lemma not_bipartiteColoringSubgraph_adj_of_not_mem_dom {G : SimpleGraph V}
    {X Y D : Set V} (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {M : G.Subgraph}
    (hM_adj : ∀ ⦃u v : V⦄, M.Adj u v →
      (u ∈ D ∧ v ∈ privateNeighborSet G D u) ∨ (v ∈ D ∧ u ∈ privateNeighborSet G D v))
    (g : V → V) (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y)
    {x z : V} (hxX : x ∈ X) (hxD : x ∉ D) :
    ¬ (bipartiteColoringSubgraph M g hg).Adj x z := by
  rintro (hM | hstar)
  · exact hxD (matching_adj_of_mem_left hG hDX hM_adj hxX hM).1
  · exact hxD (uncovered_star_of_mem_left hG M g hg hxX hstar).2.2

/-- Case 1 of the bipartite bound (`x ∈ D`): color `0` appears uniquely in `E_G[xy] ∩ E(H)` at the
matching edge `xp` covering `x`. -/
private lemma bipartite_scf_case_mem_dom {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {M : G.Subgraph}
    (hM_match : M.IsMatching) (hD_sub_M : D ⊆ M.verts)
    (hM_adj : ∀ ⦃u v : V⦄, M.Adj u v →
      (u ∈ D ∧ v ∈ privateNeighborSet G D u) ∨ (v ∈ D ∧ u ∈ privateNeighborSet G D v))
    (g : V → V) (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y)
    [DecidablePred (· ∈ M.spanningCoe.edgeSet)]
    {x y : V} (hxD : x ∈ D) (hyY : y ∈ Y) (hxy : G.Adj x y) :
    let H := bipartiteColoringSubgraph M g hg
    let hHG := bipartiteColoringSubgraph_le M g hg
    let φ : H.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ M.spanningCoe.edgeSet then 0 else 1
    ∃ c : Fin 2, ∃! e' : H.edgeSet,
      (⟨e'.1, edgeSet_mono hHG e'.2⟩ : G.edgeSet) ∈
        G.closedEdgeNeighborSet ⟨s(x, y), hxy⟩ ∧ φ e' = c := by
  intro H hHG φ
  obtain ⟨p, hxp_M, hp_uniq⟩ := hM_match (hD_sub_M hxD)
  have hxp_H : H.Adj x p := Or.inl hxp_M
  let e₀ : H.edgeSet := ⟨s(x, p), hxp_H⟩
  refine ⟨0, e₀, ⟨?_, ?_⟩, fun ⟨e'_val, he'H⟩ ⟨he'_mem, he'_col⟩ ↦ ?_⟩
  · rw [mem_closedEdgeNeighborSet_mk_iff hxy]
    exact Or.inl (Sym2.mem_mk_left x p)
  · dsimp only [φ, e₀]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (M.spanningCoe.mem_edgeSet.mpr hxp_M))
  · have he'_M : e'_val ∈ M.spanningCoe.edgeSet := by
      dsimp only [φ] at he'_col
      by_contra hnot
      have h1 : (if e'_val ∈ M.spanningCoe.edgeSet then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
      exact absurd (h1.symm.trans he'_col) (by decide)
    rw [mem_closedEdgeNeighborSet_mk_iff hxy] at he'_mem
    rcases he'_mem with hx_mem | hy_mem
    · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx_mem
      have hxz_M : M.Adj x z := M.spanningCoe.mem_edgeSet.mp he'_M
      have hzp : z = p := hp_uniq z hxz_M
      subst hzp
      rfl
    · obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.mp hy_mem
      have hyx'_M : M.Adj y x' := M.spanningCoe.mem_edgeSet.mp he'_M
      obtain ⟨hx'D, hyP⟩ := matching_adj_of_mem_right hG hDX hM_adj hyY hyx'_M.symm
      obtain ⟨_, hall⟩ := (mem_privateNeighborSet_iff_adj_forall G hx'D y).mp hyP
      have hxx' : x = x' := (hall x hxD).mp hxy.symm
      subst hxx'
      have hyp : y = p := hp_uniq y hyx'_M.symm
      subst hyp
      exact Subtype.ext Sym2.eq_swap

/-- Case 2 of the bipartite bound (`x ∈ X \ D`): `x` is incident to no colored edge, so `y`
witnesses a unique color-`0` edge if `y ∈ M.verts` and a unique color-`1` edge otherwise. -/
private lemma bipartite_scf_case_not_mem_dom {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {M : G.Subgraph}
    (hM_match : M.IsMatching)
    (hM_adj : ∀ ⦃u v : V⦄, M.Adj u v →
      (u ∈ D ∧ v ∈ privateNeighborSet G D u) ∨ (v ∈ D ∧ u ∈ privateNeighborSet G D v))
    (g : V → V) (hg : ∀ y ∈ Y, g y ∈ D ∧ G.Adj (g y) y)
    [DecidablePred (· ∈ M.spanningCoe.edgeSet)]
    {x y : V} (hxX : x ∈ X) (hxD : x ∉ D) (hyY : y ∈ Y) (hxy : G.Adj x y) :
    let H := bipartiteColoringSubgraph M g hg
    let hHG := bipartiteColoringSubgraph_le M g hg
    let φ : H.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ M.spanningCoe.edgeSet then 0 else 1
    ∃ c : Fin 2, ∃! e' : H.edgeSet,
      (⟨e'.1, edgeSet_mono hHG e'.2⟩ : G.edgeSet) ∈
        G.closedEdgeNeighborSet ⟨s(x, y), hxy⟩ ∧ φ e' = c := by
  intro H hHG φ
  have hx_no_H : ∀ z : V, ¬ H.Adj x z :=
    fun z ↦ not_bipartiteColoringSubgraph_adj_of_not_mem_dom hG hDX hM_adj g hg hxX hxD
  by_cases hyM : y ∈ M.verts
  · obtain ⟨x', hyx'_M, hx'_uniq⟩ := hM_match hyM
    have hyx'_H : H.Adj y x' := Or.inl hyx'_M
    let e₀ : H.edgeSet := ⟨s(y, x'), hyx'_H⟩
    refine ⟨0, e₀, ⟨?_, ?_⟩, fun ⟨e'_val, he'H⟩ ⟨he'_mem, he'_col⟩ ↦ ?_⟩
    · rw [mem_closedEdgeNeighborSet_mk_iff hxy]
      exact Or.inr (Sym2.mem_mk_left y x')
    · dsimp only [φ, e₀]
      exact ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot (M.spanningCoe.mem_edgeSet.mpr hyx'_M))
    · have he'_M : e'_val ∈ M.spanningCoe.edgeSet := by
        dsimp only [φ] at he'_col
        by_contra hnot
        have h1 : (if e'_val ∈ M.spanningCoe.edgeSet then (0 : Fin 2) else 1) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
        exact absurd (h1.symm.trans he'_col) (by decide)
      rw [mem_closedEdgeNeighborSet_mk_iff hxy] at he'_mem
      rcases he'_mem with hx_mem | hy_mem
      · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx_mem
        exact False.elim (hx_no_H z (H.mem_edgeSet.mp he'H))
      · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hy_mem
        have hyz_M : M.Adj y z := M.spanningCoe.mem_edgeSet.mp he'_M
        have hzx' : z = x' := hx'_uniq z hyz_M
        subst hzx'
        rfl
  · have hy_sdiff : y ∈ Y \ M.verts := ⟨hyY, hyM⟩
    have hgy_H : H.Adj (g y) y := Or.inr (Or.inl ⟨hy_sdiff, rfl⟩)
    let e₀ : H.edgeSet := ⟨s(g y, y), hgy_H⟩
    refine ⟨1, e₀, ⟨?_, ?_⟩, fun ⟨e'_val, he'H⟩ ⟨he'_mem, he'_col⟩ ↦ ?_⟩
    · rw [mem_closedEdgeNeighborSet_mk_iff hxy]
      exact Or.inr (Sym2.mem_mk_right (g y) y)
    · dsimp only [φ, e₀]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      have hgy_M : M.Adj (g y) y := M.spanningCoe.mem_edgeSet.mp hmem
      exact False.elim (hyM (M.edge_vert hgy_M.symm))
    · have he'_notM : e'_val ∉ M.spanningCoe.edgeSet := by
        dsimp only [φ] at he'_col
        intro hmem
        have h0 : (if e'_val ∈ M.spanningCoe.edgeSet then (0 : Fin 2) else 1) = 0 :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hmem)
        exact absurd (h0.symm.trans he'_col) (by decide)
      rw [mem_closedEdgeNeighborSet_mk_iff hxy] at he'_mem
      rcases he'_mem with hx_mem | hy_mem
      · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx_mem
        exact False.elim (hx_no_H z (H.mem_edgeSet.mp he'H))
      · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hy_mem
        have hyz_H : H.Adj y z := H.mem_edgeSet.mp he'H
        have hyz_notM : ¬ M.Adj y z := fun hM ↦ he'_notM (M.spanningCoe.mem_edgeSet.mpr hM)
        rcases hyz_H.symm with hzy_M | hstar
        · exact False.elim (hyz_notM hzy_M.symm)
        · have hz_eq : z = g y :=
            (uncovered_star_of_mem_right hG hDX M g hg hyY hstar).2
          subst hz_eq
          exact Subtype.ext Sym2.eq_swap

/-- Bipartite `2`-subgraph-conflict-free edge-colorability for an explicit bipartition
`(X, Y)`. -/
private lemma isSubgraphConflictFreeEdgeColorable_two_of_isBipartiteWith [Finite V]
    {G : SimpleGraph V} {X Y : Set V} (hG : G.IsBipartiteWith X Y)
    (hiso : G.HasNoIsolatedVertices) :
    G.IsSubgraphConflictFreeEdgeColorable 2 := by
  classical
  obtain ⟨D, hmin⟩ := exists_isMinimalYDominating_of_hasNoIsolatedVertices hG hiso
  have hdom : IsYDominating G X Y D := ((isMinimalYDominating_iff G X Y D).mp hmin).1
  obtain ⟨hDX, hdom_forall⟩ := (isYDominating_iff_forall_mem hG).mp hdom
  obtain ⟨M, hM_match, hD_sub_M, _, hM_adj⟩ :=
    exists_isMatching_covering_minimalYDominating hG hmin
  have hex_g : ∀ y : V, ∃ x : V, y ∈ Y → x ∈ D ∧ G.Adj x y := fun y ↦ by
    by_cases hy : y ∈ Y
    · obtain ⟨x, hxD, hadj⟩ := hdom_forall y hy
      exact ⟨x, fun _ ↦ ⟨hxD, hadj⟩⟩
    · exact ⟨y, fun h ↦ False.elim (hy h)⟩
  choose g hg using hex_g
  let H := bipartiteColoringSubgraph M g hg
  let hHG := bipartiteColoringSubgraph_le M g hg
  let φ : H.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ M.spanningCoe.edgeSet then 0 else 1
  rw [isSubgraphConflictFreeEdgeColorable_iff]
  refine ⟨H, hHG, φ, ?_⟩
  rw [isSubgraphConflictFreeEdgeColoring_iff]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    rcases hG.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · by_cases huD : u ∈ D
      · exact bipartite_scf_case_mem_dom hG hDX hM_match hD_sub_M hM_adj g hg huD hvY huv
      · exact bipartite_scf_case_not_mem_dom hG hDX hM_match hM_adj g hg huX huD hvY huv
    · have hswap : (⟨s(u, v), he⟩ : G.edgeSet) = ⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap]
      by_cases hvD : v ∈ D
      · exact bipartite_scf_case_mem_dom hG hDX hM_match hD_sub_M hM_adj g hg hvD huY huv.symm
      · exact bipartite_scf_case_not_mem_dom hG hDX hM_match hM_adj g hg hvX hvD huY huv.symm

/-- Every finite bipartite graph without isolated vertices admits a $2$-subgraph-conflict-free
edge coloring (`\label{subsec:bi}`). -/
theorem isSubgraphConflictFreeEdgeColorable_two_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hiso : G.HasNoIsolatedVertices) :
    G.IsSubgraphConflictFreeEdgeColorable 2 := by
  obtain ⟨X, Y, hXY⟩ := hG.exists_isBipartiteWith
  exact isSubgraphConflictFreeEdgeColorable_two_of_isBipartiteWith hXY hiso

/-- For every finite bipartite graph `G` without isolated vertices (`\label{thm:bipartite}`),
$\chi'_{\mathrm{sCF}}(G) \le 2$ and $\chi'_{\mathrm{CF}}(G) \le 3$. -/
theorem thm_bipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hiso : G.HasNoIsolatedVertices) :
    G.subgraphConflictFreeChromaticIndex ≤ 2 ∧ G.conflictFreeChromaticIndex ≤ 3 := by
  have hscf : G.subgraphConflictFreeChromaticIndex ≤ 2 :=
    (isSubgraphConflictFreeEdgeColorable_two_of_isBipartite hG
      hiso).subgraphConflictFreeChromaticIndex_le
  refine ⟨hscf, ?_⟩
  calc G.conflictFreeChromaticIndex
      ≤ G.subgraphConflictFreeChromaticIndex + 1 := (lem_basic_relation G).2
    _ ≤ 2 + 1 := add_le_add_left hscf 1
    _ = 3 := rfl

/-- Affirmative resolution of the bipartite conflict-free chromatic index conjecture
(`\label{conj:bipartite}`): every finite bipartite graph without isolated vertices satisfies
$\chi'_{\mathrm{CF}}(G) \le 3$. -/
theorem conj_bipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) (hiso : G.HasNoIsolatedVertices) :
    G.conflictFreeChromaticIndex ≤ 3 :=
  (thm_bipartite hG hiso).2

end BipartiteBound

/-! ### Logarithmic Chromatic-Number Bound for General Graphs -/

section GeneralBound

variable {V : Type*}

/-- Lifting a subgraph conflict-free edge coloring from `J.induce J.support` (which strips
isolated vertices) back to `J` itself. -/
private lemma isSubgraphConflictFreeEdgeColorable_of_induce_support {J : SimpleGraph V} {m : ℕ}
    (h : (J.induce J.support).IsSubgraphConflictFreeEdgeColorable m) :
    J.IsSubgraphConflictFreeEdgeColorable m := by
  rw [isSubgraphConflictFreeEdgeColorable_iff] at h ⊢
  obtain ⟨K', hK'J', φ', hφ'⟩ := h
  rw [isSubgraphConflictFreeEdgeColoring_iff] at hφ'
  let K : SimpleGraph V := {
    Adj := fun u v ↦ ∃ (hu : u ∈ J.support) (hv : v ∈ J.support), K'.Adj ⟨u, hu⟩ ⟨v, hv⟩
    symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun u ⟨hu, _, hadj⟩ ↦ K'.loopless.irrefl ⟨u, hu⟩ hadj⟩
  }
  have hKJ : K ≤ J := fun _ _ ⟨_, _, hadj⟩ ↦ hK'J' hadj
  have hK_iff : ∀ (u v : V) (hu : u ∈ J.support) (hv : v ∈ J.support),
      K.Adj u v ↔ K'.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    fun _ _ hu hv ↦ ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hu, hv, hadj⟩⟩
  let f : ∀ u v : V, K.Adj u v → Fin m := fun u v huv ↦
    φ' ⟨s(⟨u, ⟨v, hKJ huv⟩⟩, ⟨v, ⟨u, (hKJ huv).symm⟩⟩),
      K'.mem_edgeSet.mpr ((hK_iff u v ⟨v, hKJ huv⟩ ⟨u, (hKJ huv).symm⟩).mp huv)⟩
  have hf_symm : ∀ (u v : V) (huv : K.Adj u v), f v u huv.symm = f u v huv :=
    fun _ _ _ ↦ congrArg φ' (Subtype.ext Sym2.eq_swap)
  let φ : K.EdgeLabeling (Fin m) := EdgeLabeling.mk f hf_symm
  have hφ_mk : ∀ (a b : J.support) (hab : K'.Adj a b),
      φ ⟨s(a.1, b.1), K.mem_edgeSet.mpr ⟨a.2, b.2, hab⟩⟩ =
        φ' ⟨s(a, b), K'.mem_edgeSet.mpr hab⟩ := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [← EdgeLabeling.get_eq φ a b ⟨ha, hb, hab⟩, EdgeLabeling.get_mk]
  refine ⟨K, hKJ, φ, ?_⟩
  rw [isSubgraphConflictFreeEdgeColoring_iff]
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : J.Adj u v := J.mem_edgeSet.mp he
    have hu : u ∈ J.support := ⟨v, huv⟩
    have hv : v ∈ J.support := ⟨u, huv.symm⟩
    let e_supp : (J.induce J.support).edgeSet := ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
    obtain ⟨col, ⟨e₀', he₀'⟩, ⟨he₀'_mem, he₀'_col⟩, huniq⟩ := hφ' e_supp
    induction e₀' using Sym2.ind with
    | _ a b =>
      have hab : K'.Adj a b := K'.mem_edgeSet.mp he₀'
      let e₀ : K.edgeSet := ⟨s(a.1, b.1), K.mem_edgeSet.mpr ⟨a.2, b.2, hab⟩⟩
      refine ⟨col, e₀, ⟨?_, (hφ_mk a b hab).trans he₀'_col⟩,
        fun ⟨e₁, he₁K⟩ ⟨he₁_mem, he₁_col⟩ ↦ ?_⟩
      · rw [mem_closedEdgeNeighborSet_iff] at he₀'_mem ⊢
        obtain ⟨w, hw₁, hw₂⟩ := he₀'_mem
        exact ⟨w.1, Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩, Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
      · induction e₁ using Sym2.ind with
        | _ x y =>
          have hxyK : K.Adj x y := K.mem_edgeSet.mp he₁K
          obtain ⟨hx, hy, hxyK'⟩ := hxyK
          let e₁' : K'.edgeSet := ⟨s(⟨x, hx⟩, ⟨y, hy⟩), K'.mem_edgeSet.mpr hxyK'⟩
          have he₁'_mem :
              (⟨e₁'.1, edgeSet_mono hK'J' e₁'.2⟩ : (J.induce J.support).edgeSet) ∈
                (J.induce J.support).closedEdgeNeighborSet e_supp := by
            rw [mem_closedEdgeNeighborSet_iff] at he₁_mem ⊢
            obtain ⟨w, hw₁, hw₂⟩ := he₁_mem
            have hw_supp : w ∈ J.support := by
              rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
              · exact hu
              · exact hv
            refine ⟨⟨w, hw_supp⟩, ?_, ?_⟩
            · rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
            · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
          have he₁'_col : φ' e₁' = col :=
            (hφ_mk ⟨x, hx⟩ ⟨y, hy⟩ hxyK').symm.trans he₁_col
          have heq : e₁' = ⟨s(a, b), he₀'⟩ := huniq e₁' ⟨he₁'_mem, he₁'_col⟩
          exact Subtype.ext (congrArg (Sym2.map (Subtype.val : J.support → V))
            (congrArg (Subtype.val : K'.edgeSet → Sym2 J.support) heq))

/-- Combining subgraph conflict-free edge colorings on two edge-disjoint spanning subgraphs whose
union is `G` by using disjoint color palettes `Fin k₁` and `Fin k₂` inside `Fin (k₁ + k₂)`. -/
private lemma isSubgraphConflictFreeEdgeColorable_add_of_sup {G G₁ G₂ : SimpleGraph V}
    (hG : G = G₁ ⊔ G₂) (hdisj : ∀ u v : V, ¬ (G₁.Adj u v ∧ G₂.Adj u v))
    {k₁ k₂ : ℕ} (h₁ : G₁.IsSubgraphConflictFreeEdgeColorable k₁)
    (h₂ : G₂.IsSubgraphConflictFreeEdgeColorable k₂) :
    G.IsSubgraphConflictFreeEdgeColorable (k₁ + k₂) := by
  classical
  rw [isSubgraphConflictFreeEdgeColorable_iff] at h₁ h₂ ⊢
  obtain ⟨K₁, hK₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨K₂, hK₂, φ₂, hφ₂⟩ := h₂
  rw [isSubgraphConflictFreeEdgeColoring_iff] at hφ₁ hφ₂
  let K : SimpleGraph V := K₁ ⊔ K₂
  have hKG : K ≤ G := hG ▸ sup_le_sup hK₁ hK₂
  have hK_disj : ∀ s : Sym2 V, ¬ (s ∈ K₁.edgeSet ∧ s ∈ K₂.edgeSet) := by
    intro s ⟨hs₁, hs₂⟩
    induction s using Sym2.ind with
    | _ u v => exact hdisj u v ⟨hK₁ (K₁.mem_edgeSet.mp hs₁), hK₂ (K₂.mem_edgeSet.mp hs₂)⟩
  have hK_or : ∀ e : K.edgeSet, e.1 ∈ K₁.edgeSet ∨ e.1 ∈ K₂.edgeSet := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rcases (K.mem_edgeSet.mp hs : K₁.Adj u v ∨ K₂.Adj u v) with h | h
      · exact Or.inl (K₁.mem_edgeSet.mpr h)
      · exact Or.inr (K₂.mem_edgeSet.mpr h)
  have hK₂_of_not_K₁ : ∀ (e : K.edgeSet), e.1 ∉ K₁.edgeSet → e.1 ∈ K₂.edgeSet :=
    fun e hnot ↦ (hK_or e).resolve_left hnot
  let φ : K.EdgeLabeling (Fin (k₁ + k₂)) := fun e ↦
    if he₁ : e.1 ∈ K₁.edgeSet then
      Fin.castAdd k₂ (φ₁ ⟨e.1, he₁⟩)
    else
      Fin.natAdd k₁ (φ₂ ⟨e.1, hK₂_of_not_K₁ e he₁⟩)
  refine ⟨K, hKG, φ, ?_⟩
  rw [isSubgraphConflictFreeEdgeColoring_iff]
  intro e
  have he_or : e.1 ∈ G₁.edgeSet ∨ e.1 ∈ G₂.edgeSet := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : (G₁ ⊔ G₂).Adj u v := hG ▸ G.mem_edgeSet.mp hs
      rcases huv with h | h
      · exact Or.inl (G₁.mem_edgeSet.mpr h)
      · exact Or.inr (G₂.mem_edgeSet.mpr h)
  rcases he_or with he₁ | he₂
  · obtain ⟨c₁, e₀, ⟨he₀_mem, he₀_col⟩, huniq⟩ := hφ₁ ⟨e.1, he₁⟩
    let e₀K : K.edgeSet := ⟨e₀.1, edgeSet_mono le_sup_left e₀.2⟩
    refine ⟨Fin.castAdd k₂ c₁, e₀K, ⟨?_, ?_⟩, fun e' ⟨he'_mem, he'_col⟩ ↦ ?_⟩
    · rw [mem_closedEdgeNeighborSet_iff] at he₀_mem ⊢
      exact he₀_mem
    · dsimp only [φ, e₀K]
      split_ifs with hmem
      · exact congrArg (Fin.castAdd k₂) he₀_col
      · exact False.elim (hmem e₀.2)
    · dsimp only [φ] at he'_col
      split_ifs at he'_col with he'₁
      · have hcol₁ : φ₁ ⟨e'.1, he'₁⟩ = c₁ := Fin.castAdd_injective k₁ k₂ he'_col
        have he'_mem₁ :
            (⟨e'.1, edgeSet_mono hK₁ he'₁⟩ : G₁.edgeSet) ∈
              G₁.closedEdgeNeighborSet ⟨e.1, he₁⟩ := by
          rw [mem_closedEdgeNeighborSet_iff] at he'_mem ⊢
          exact he'_mem
        exact Subtype.ext (congrArg (Subtype.val : K₁.edgeSet → Sym2 V)
          (huniq ⟨e'.1, he'₁⟩ ⟨he'_mem₁, hcol₁⟩))
      · exfalso
        have hlt : (Fin.castAdd k₂ c₁).1 < k₁ := c₁.2
        have hge : k₁ ≤ (Fin.natAdd k₁ (φ₂ ⟨e'.1, hK₂_of_not_K₁ e' he'₁⟩)).1 := by
          simp [Fin.natAdd]
        omega
  · obtain ⟨c₂, e₀, ⟨he₀_mem, he₀_col⟩, huniq⟩ := hφ₂ ⟨e.1, he₂⟩
    let e₀K : K.edgeSet := ⟨e₀.1, edgeSet_mono le_sup_right e₀.2⟩
    have he₀_not₁ : e₀.1 ∉ K₁.edgeSet := fun hmem ↦ hK_disj e₀.1 ⟨hmem, e₀.2⟩
    refine ⟨Fin.natAdd k₁ c₂, e₀K, ⟨?_, ?_⟩, fun e' ⟨he'_mem, he'_col⟩ ↦ ?_⟩
    · rw [mem_closedEdgeNeighborSet_iff] at he₀_mem ⊢
      exact he₀_mem
    · dsimp only [φ, e₀K]
      split_ifs
      exact congrArg (Fin.natAdd k₁) he₀_col
    · dsimp only [φ] at he'_col
      split_ifs at he'_col with he'₁
      · exfalso
        have hlt : (Fin.castAdd k₂ (φ₁ ⟨e'.1, he'₁⟩)).1 < k₁ := (φ₁ ⟨e'.1, he'₁⟩).2
        have hge : k₁ ≤ (Fin.natAdd k₁ c₂).1 := by simp [Fin.natAdd]
        omega
      · have hcol₂ : φ₂ ⟨e'.1, hK₂_of_not_K₁ e' he'₁⟩ = c₂ :=
          Fin.natAdd_injective k₂ k₁ he'_col
        have he'_mem₂ :
            (⟨e'.1, edgeSet_mono hK₂ (hK₂_of_not_K₁ e' he'₁)⟩ : G₂.edgeSet) ∈
              G₂.closedEdgeNeighborSet ⟨e.1, he₂⟩ := by
          rw [mem_closedEdgeNeighborSet_iff] at he'_mem ⊢
          exact he'_mem
        exact Subtype.ext (congrArg (Subtype.val : K₂.edgeSet → Sym2 V)
          (huniq ⟨e'.1, hK₂_of_not_K₁ e' he'₁⟩ ⟨he'_mem₂, hcol₂⟩))

/-- Strong induction on `c = G.chromaticNumber.toNat` proving
$\chi'_{\mathrm{sCF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil$ (`\label{subsec:general}`). -/
private lemma isSubgraphConflictFreeEdgeColorable_two_mul_clog_aux.{u} :
    ∀ (c : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W),
      G.HasNoIsolatedVertices → G.chromaticNumber.toNat = c →
      G.IsSubgraphConflictFreeEdgeColorable (2 * Nat.clog 2 c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro W _ G hiso hc
    have hcol_c : G.Colorable c := hc ▸ G.colorable_chromaticNumber_of_fintype
    by_cases hc2 : c ≤ 2
    · interval_cases c
      · have hempty : IsEmpty W := G.colorable_zero_iff.mp hcol_c
        have hbot : G = ⊥ := by
          ext u
          exact hempty.elim u
        exact hbot ▸ isSubgraphConflictFreeEdgeColorable_bot _
      · have hbot : G = ⊥ := G.colorable_one_iff.mp hcol_c
        exact hbot ▸ isSubgraphConflictFreeEdgeColorable_bot _
      · have hbip : G.IsBipartite :=
          G.chromaticNumber_le_two_iff_isBipartite.mp
            (G.chromaticNumber_le_iff_colorable.mpr hcol_c)
        have h2 : 2 * Nat.clog 2 2 = 2 := by decide
        rw [h2]
        exact isSubgraphConflictFreeEdgeColorable_two_of_isBipartite hbip hiso
    · let t : ℕ := Nat.clog 2 c
      have ht_gt1 : 1 < t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
      let k : ℕ := 2 ^ (t - 1)
      have h2k : 2 * k = 2 ^ t := by
        calc 2 * k = 2 * 2 ^ (t - 1) := rfl
          _ = 2 ^ (t - 1 + 1) := (pow_succ' 2 (t - 1)).symm
          _ = 2 ^ t := by rw [Nat.sub_add_cancel (by omega)]
      have hc_le_2k : c ≤ 2 * k := by
        rw [h2k]
        exact Nat.le_pow_clog (by decide : 1 < 2) c
      have hk_lt_c : k < c :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
      have hcol_2k : G.Colorable (2 * k) := hcol_c.mono hc_le_2k
      let φ : G.Coloring (Fin (2 * k)) := hcol_2k.toColoring (by simp)
      let A : Set W := {v : W | (φ v).1 < k}
      let B : Set W := {v : W | k ≤ (φ v).1}
      have hAB_disj : Disjoint A B :=
        Set.disjoint_left.mpr fun _ hvA hvB ↦ Nat.not_lt_of_ge hvB hvA
      let H_bip : SimpleGraph W := G.between A B
      let F : SimpleGraph W := {
        Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
        symm := by
          refine ⟨fun u v ⟨hadj, hAB⟩ ↦ ⟨hadj.symm, ?_⟩⟩
          rcases hAB with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨hv, hu⟩
          · exact Or.inr ⟨hv, hu⟩
        loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩
      }
      have hG_sup : G = F ⊔ H_bip := by
        ext u v
        simp only [sup_adj, F]
        refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun hF ↦ hF.1) (fun hH ↦ hH.1)⟩
        rcases lt_or_ge (φ u).1 k with huA | huB <;> rcases lt_or_ge (φ v).1 k with hvA | hvB
        · exact Or.inl ⟨hadj, Or.inl ⟨huA, hvA⟩⟩
        · exact Or.inr ⟨hadj, Or.inl ⟨huA, hvB⟩⟩
        · exact Or.inr ⟨hadj, Or.inr ⟨huB, hvA⟩⟩
        · exact Or.inl ⟨hadj, Or.inr ⟨huB, hvB⟩⟩
      have hFH_disj : ∀ u v : W, ¬ (F.Adj u v ∧ H_bip.Adj u v) := by
        rintro u v ⟨⟨_, hF⟩, hH⟩
        rw [between_adj] at hH
        rcases hF with ⟨huA, hvA⟩ | ⟨huB, hvB⟩ <;>
          rcases hH.2 with ⟨huA', hvB'⟩ | ⟨huB', hvA'⟩
        · exact Set.disjoint_left.mp hAB_disj hvA hvB'
        · exact Set.disjoint_left.mp hAB_disj huA huB'
        · exact Set.disjoint_left.mp hAB_disj huA' huB
        · exact Set.disjoint_left.mp hAB_disj hvA' hvB
      have hF_col : F.Colorable k := by
        let ψ_nat : W → ℕ := fun v ↦ if (φ v).1 < k then (φ v).1 else (φ v).1 - k
        have hψ_lt : ∀ v : W, ψ_nat v < k := fun v ↦ by
          dsimp only [ψ_nat]
          split_ifs <;> omega
        let ψ_fun : W → Fin k := fun v ↦ ⟨ψ_nat v, hψ_lt v⟩
        have hψ : F.Coloring (Fin k) := Coloring.mk ψ_fun fun {u v} ⟨hadj, hsame⟩ heq ↦ by
          have hne_val : (φ u).1 ≠ (φ v).1 := fun h ↦ φ.valid hadj (Fin.ext h)
          have heq_val : ψ_nat u = ψ_nat v := congrArg Fin.val heq
          dsimp only [ψ_nat] at heq_val
          rcases hsame with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
          · have hu_lt : (φ u).1 < k := huA
            have hv_lt : (φ v).1 < k := hvA
            split_ifs at heq_val
            exact hne_val heq_val
          · have hu_not : ¬ (φ u).1 < k := Nat.not_lt_of_ge huB
            have hv_not : ¬ (φ v).1 < k := Nat.not_lt_of_ge hvB
            split_ifs at heq_val
            omega
        exact hψ.colorable.mono (by simp)
      have hF'_col : (F.induce F.support).Colorable k :=
        hF_col.of_hom (Embedding.induce F.support).toHom
      have hF'_le : (F.induce F.support).chromaticNumber ≤ k := hF'_col.chromaticNumber_le
      have hF'_ne_top : (F.induce F.support).chromaticNumber ≠ ⊤ :=
        chromaticNumber_ne_top_iff_exists.mpr ⟨k, hF'_col⟩
      let c' : ℕ := (F.induce F.support).chromaticNumber.toNat
      have hc'_le_k : c' ≤ k :=
        Nat.cast_le.mp ((ENat.natCast_toNat hF'_ne_top).trans_le hF'_le)
      have hc'_lt_c : c' < c := lt_of_le_of_lt hc'_le_k hk_lt_c
      have hF'_scf : (F.induce F.support).IsSubgraphConflictFreeEdgeColorable (2 * (t - 1)) := by
        have h_ih :=
          ih c' hc'_lt_c (F.induce F.support) F.hasNoIsolatedVertices_induce_support rfl
        have hclog_le : Nat.clog 2 c' ≤ t - 1 := by
          calc Nat.clog 2 c' ≤ Nat.clog 2 (2 ^ (t - 1)) := Nat.clog_mono_right 2 hc'_le_k
            _ = t - 1 := Nat.clog_pow 2 (t - 1) (by decide)
        exact h_ih.mono (Nat.mul_le_mul_left 2 hclog_le)
      have hF_scf : F.IsSubgraphConflictFreeEdgeColorable (2 * (t - 1)) :=
        isSubgraphConflictFreeEdgeColorable_of_induce_support hF'_scf
      have hH'_bip : (H_bip.induce H_bip.support).IsBipartite := by
        rw [← chromaticNumber_le_two_iff_isBipartite]
        exact (chromaticNumber_mono_of_hom (Embedding.induce H_bip.support).toHom).trans
          (chromaticNumber_le_two_iff_isBipartite.mpr (G.between_isBipartite hAB_disj))
      have hH'_scf : (H_bip.induce H_bip.support).IsSubgraphConflictFreeEdgeColorable 2 :=
        isSubgraphConflictFreeEdgeColorable_two_of_isBipartite hH'_bip
          H_bip.hasNoIsolatedVertices_induce_support
      have hH_scf : H_bip.IsSubgraphConflictFreeEdgeColorable 2 :=
        isSubgraphConflictFreeEdgeColorable_of_induce_support hH'_scf
      have hG_scf : G.IsSubgraphConflictFreeEdgeColorable (2 * (t - 1) + 2) :=
        isSubgraphConflictFreeEdgeColorable_add_of_sup hG_sup hFH_disj hF_scf hH_scf
      have h2t : 2 * (t - 1) + 2 = 2 * t := by omega
      exact h2t ▸ hG_scf

/-- For every finite simple graph `G` without isolated vertices (`\label{thm:general-bound}`),
$\chi'_{\mathrm{sCF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil$ and
$\chi'_{\mathrm{CF}}(G) \le 2 \lceil \log_2 \chi(G) \rceil + 1$. -/
theorem thm_general_bound [Finite V] {G : SimpleGraph V} (hiso : G.HasNoIsolatedVertices) :
    G.subgraphConflictFreeChromaticIndex ≤
        (2 * Nat.clog 2 G.chromaticNumber.toNat : ℕ) ∧
      G.conflictFreeChromaticIndex ≤
        (2 * Nat.clog 2 G.chromaticNumber.toNat + 1 : ℕ) := by
  have hscf_col :
      G.IsSubgraphConflictFreeEdgeColorable (2 * Nat.clog 2 G.chromaticNumber.toNat) :=
    isSubgraphConflictFreeEdgeColorable_two_mul_clog_aux G.chromaticNumber.toNat G hiso rfl
  have hscf :
      G.subgraphConflictFreeChromaticIndex ≤ (2 * Nat.clog 2 G.chromaticNumber.toNat : ℕ) :=
    hscf_col.subgraphConflictFreeChromaticIndex_le
  refine ⟨hscf, ?_⟩
  calc G.conflictFreeChromaticIndex
      ≤ G.subgraphConflictFreeChromaticIndex + 1 := (lem_basic_relation G).2
    _ ≤ (2 * Nat.clog 2 G.chromaticNumber.toNat : ℕ) + 1 := add_le_add_left hscf 1
    _ = (2 * Nat.clog 2 G.chromaticNumber.toNat + 1 : ℕ) := by push_cast; rfl

end GeneralBound

end Papers.arxiv_2604_24183
