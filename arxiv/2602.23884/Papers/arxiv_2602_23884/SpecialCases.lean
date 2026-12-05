module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandor E. Tuñón-Andrés,
   Alejandro Estrada-Moreno, and Juan A. Rodríguez-Velázquez, "The Equidistant Dimension of
   Corona Product Graphs", arXiv:2602.23884 (v1), https://arxiv.org/abs/2602.23884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2602_23884.GeneralBounds

/-!
# Particular Cases, Empty-Bisector Invariant Bounds, and Eccentricity/Universal-Vertex Formulas

Lean 4 formalization of the empty-bisector invariant inequalities, tightness families
($K_{r,s}$, $K_5 \odot N_1$, and $(K_n \odot N_m) \odot H$), base-equidistant upper bound,
eccentricity-at-most-$2$ bipartition and corona formulas, and universal-vertex ($\Delta(G) =
\mathrm{n}(G) - 1$) dichotomy from `arXiv:2602.23884`
(`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`,
Section `\label{Sec:MinorResults}`, lines 1243--1489).

## Main declarations

- **Empty-bisector invariant bounds**:
  `isVertexCover_emptyBisectorGraph_of_isDistanceEqualizerSet`,
  `vertexCoverNum_emptyBisectorGraph_le_equidistantDim`,
  `isIndepSet_emptyBisectorGraph_neighborSet`, `degree_le_indepNum_emptyBisectorGraph`,
  `maxDegree_le_indepNum_emptyBisectorGraph`,
  `isIndepSet_emptyBisectorGraph_of_isClique_of_three_le_card`,
  `not_isIndepSet_emptyBisectorGraph_clique_two_pathGraph_three`,
  `cliqueNum_le_indepNum_emptyBisectorGraph`.
- **Tightness on $K_{r,s}$ and $K_5 \odot N_1$**: `equidistantDim_completeBipartiteGraph`,
  `k5CoronaN1_invariants`.
- **Upper bound in terms of $\xi(G)$ & tightness on $(K_n \odot N_m) \odot H$**:
  `equidistantDim_corona_le_equidistantDim_mul_add_card`, `equidistantDim_knCoronaNm`,
  `betaStar_knCoronaNm`, `equidistantDim_knCoronaNm_corona`.
- **Vertices of eccentricity at most $2$**:
  `isBipartiteWith_emptyBisectorGraph_of_eccent_le_two`,
  `isDistanceEqualizerSet_corona_of_eccent_le_two`, `betaStar_eq_zero_of_eccent_le_two`,
  `equidistantDim_corona_unit_of_eccent_le_two`,
  `equidistantDim_corona_subsingleton_of_eccent_le_two`,
  `isBipartite_emptyBisectorGraph_of_eccent_le_two`,
  `equidistantDim_corona_le_of_eccent_le_two`,
  `equidistantDim_corona_eq_of_eccent_le_two_of_degree_eq_indepNum`.
- **Base graphs with a universal vertex ($\Delta(G) = \mathrm{n}(G) - 1$)**:
  `one_le_minDegree_of_maxDegree_eq_card_sub_one`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_two_le_minDegree`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_minDegree_eq_one`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one`.

## Source correspondence

`arXiv:2602.23884`
`Results_on_the_equidistant_dimention_of_corona_product_graphs_v5.6.tex`:
- `\label{RelationsGprime}`: `isVertexCover_emptyBisectorGraph_of_isDistanceEqualizerSet`,
  `vertexCoverNum_emptyBisectorGraph_le_equidistantDim`,
  `isIndepSet_emptyBisectorGraph_neighborSet`, `degree_le_indepNum_emptyBisectorGraph`,
  `maxDegree_le_indepNum_emptyBisectorGraph`,
  `isIndepSet_emptyBisectorGraph_of_isClique_of_three_le_card`,
  `not_isIndepSet_emptyBisectorGraph_clique_two_pathGraph_three`,
  `cliqueNum_le_indepNum_emptyBisectorGraph`.
- Tightness remarks & `\label{fig:Fig3}` (lines 1273--1347):
  `equidistantDim_completeBipartiteGraph`, `k5CoronaN1_invariants`.
- `\label{xiupperbound}` & tightness on $K_n \odot N_m$ (lines 1351--1388):
  `equidistantDim_corona_le_equidistantDim_mul_add_card`, `equidistantDim_knCoronaNm`,
  `betaStar_knCoronaNm`, `equidistantDim_knCoronaNm_corona`.
- `\label{excentr2bipart}`: `isBipartiteWith_emptyBisectorGraph_of_eccent_le_two`,
  `isDistanceEqualizerSet_corona_of_eccent_le_two`, `betaStar_eq_zero_of_eccent_le_two`,
  `equidistantDim_corona_unit_of_eccent_le_two`,
  `equidistantDim_corona_subsingleton_of_eccent_le_two`.
- `\label{excent2grmax}`: `isBipartite_emptyBisectorGraph_of_eccent_le_two`,
  `equidistantDim_corona_le_of_eccent_le_two`.
- `\label{excent2_xi_eq}`: `equidistantDim_corona_eq_of_eccent_le_two_of_degree_eq_indepNum`.
- Universal-vertex proposition (lines 1461--1488, $\Delta(G) = \mathrm{n}(G) - 1$):
  `one_le_minDegree_of_maxDegree_eq_card_sub_one`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_two_le_minDegree`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_minDegree_eq_one`,
  `equidistantDim_corona_of_maxDegree_eq_card_sub_one`.

## Formalization Notes

- **Proof note on `\label{RelationsGprime}`(iii) (line 1269)**: The one-line proof sketch states
  that for $\mathrm{n}(G) \ne 2$ every clique in $G$ is an independent set in $\widehat{G}$. That
  intermediate claim holds for all cliques of cardinality at least $3$
  (`isIndepSet_emptyBisectorGraph_of_isClique_of_three_le_card`), whereas a $2$-clique can be
  adjacent in $\widehat{G}$ when $\mathrm{n}(G) \ge 3$ — for instance $\{0, 1\}$ in $P_3$
  (`not_isIndepSet_emptyBisectorGraph_clique_two_pathGraph_three`). Nevertheless, the proposition
  statement $\omega(G) \le \alpha(\widehat{G})$ for $\mathrm{n}(G) \ne 2$ holds in full generality
  (`cliqueNum_le_indepNum_emptyBisectorGraph`), because when $\omega(G) = 2$ and
  $\mathrm{n}(G) \ge 3$, either a third vertex is unreachable from the $2$-clique (making it
  equidistant at $\infty$) or one endpoint of the $2$-clique has degree at least $2$, yielding a
  $2$-element independent neighborhood in $\widehat{G}$ by part (ii).
-/

@[expose] public section

namespace Papers.arxiv_2602_23884

open SimpleGraph

/-! ### 1. Relationships Between Invariants of `G` and `G.emptyBisectorGraph` -/

section EmptyBisectorRelations

variable {V : Type*}

/-- Every distance-equalizer set `S` of `G` is a vertex cover of `G.emptyBisectorGraph`. -/
theorem isVertexCover_emptyBisectorGraph_of_isDistanceEqualizerSet {G : SimpleGraph V}
    {S : Set V} (hS : G.IsDistanceEqualizerSet S) :
    G.emptyBisectorGraph.IsVertexCover S := by
  intro u v hadj
  obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
  by_contra hnot
  push Not at hnot
  obtain ⟨w, -, hwbis⟩ := isDistanceEqualizerSet_iff.mp hS hnot.1 hnot.2 hne
  rw [hbis] at hwbis
  exact Set.notMem_empty w hwbis

/-- For every simple graph `G`, the vertex cover number of `G.emptyBisectorGraph` is at most the
equidistant dimension of `G`. -/
theorem vertexCoverNum_emptyBisectorGraph_le_equidistantDim (G : SimpleGraph V) :
    G.emptyBisectorGraph.vertexCoverNum ≤ G.equidistantDim := by
  obtain ⟨S, hScard, hS⟩ := G.equidistantDim_exists
  rw [← hScard]
  exact (isVertexCover_emptyBisectorGraph_of_isDistanceEqualizerSet hS).vertexCoverNum_le

/-- For every vertex `u` of `G`, its open neighborhood `G.neighborSet u` is an independent set in
`G.emptyBisectorGraph` (witnessed by `u` in every pairwise bisector). -/
theorem isIndepSet_emptyBisectorGraph_neighborSet (G : SimpleGraph V) (u : V) :
    G.emptyBisectorGraph.IsIndepSet (G.neighborSet u) := by
  intro x hx y hy _ hadj
  have hmem : u ∈ G.bisector x y := by
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr hx, edist_eq_one_iff_adj.mpr hy]
  rw [(emptyBisectorGraph_adj.mp hadj).2] at hmem
  exact Set.notMem_empty u hmem

/-- On a finite vertex type, every vertex degree `G.degree u` is at most
`G.emptyBisectorGraph.indepNum`. -/
theorem degree_le_indepNum_emptyBisectorGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.degree u ≤ G.emptyBisectorGraph.indepNum := by
  rw [← card_neighborFinset_eq_degree]
  have hind : G.emptyBisectorGraph.IsIndepSet (G.neighborFinset u : Set V) := by
    rw [coe_neighborFinset]
    exact isIndepSet_emptyBisectorGraph_neighborSet G u
  exact hind.card_le_indepNum

/-- On a finite vertex type, the maximum degree `G.maxDegree` is at most
`G.emptyBisectorGraph.indepNum`. -/
theorem maxDegree_le_indepNum_emptyBisectorGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.maxDegree ≤ G.emptyBisectorGraph.indepNum :=
  G.maxDegree_le_of_forall_degree_le _ (degree_le_indepNum_emptyBisectorGraph G)

/-- Every clique of cardinality at least `3` in `G` is an independent set in
`G.emptyBisectorGraph`. -/
theorem isIndepSet_emptyBisectorGraph_of_isClique_of_three_le_card {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsClique (s : Set V)) (h3 : 3 ≤ s.card) :
    G.emptyBisectorGraph.IsIndepSet (s : Set V) := by
  classical
  intro x hx y hy _ hadj
  have hlt : ({x, y} : Finset V).card < s.card :=
    Finset.card_le_two.trans_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) h3)
  obtain ⟨z, hzs, hzxy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
  have hmem : z ∈ G.bisector x y := by
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr (hs hzs hx hzxy.1),
      edist_eq_one_iff_adj.mpr (hs hzs hy hzxy.2)]
  rw [(emptyBisectorGraph_adj.mp hadj).2] at hmem
  exact Set.notMem_empty z hmem

/-- In `pathGraph 3` (which is connected of order `3 ≠ 2`), `{0, 1}` is a `2`-clique in
`pathGraph 3` that is not an independent set in `(pathGraph 3).emptyBisectorGraph`. -/
theorem not_isIndepSet_emptyBisectorGraph_clique_two_pathGraph_three :
    (pathGraph 3).IsNClique 2 ({0, 1} : Finset (Fin 3)) ∧
      ¬ (pathGraph 3).emptyBisectorGraph.IsIndepSet (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
  refine ⟨by decide, fun hind ↦ ?_⟩
  exact hind (by simp) (by simp) (by decide) emptyBisectorGraph_pathGraph_three_adj_zero_one

private lemma two_le_indepNum_of_two_neighbors [Finite V] {G : SimpleGraph V}
    {u v₁ v₂ : V} (h1 : G.Adj u v₁) (h2 : G.Adj u v₂) (hne : v₁ ≠ v₂) :
    2 ≤ G.emptyBisectorGraph.indepNum := by
  classical
  have hsub : (({v₁, v₂} : Finset V) : Set V) ⊆ G.neighborSet u := by
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  have hind : G.emptyBisectorGraph.IsIndepSet (({v₁, v₂} : Finset V) : Set V) :=
    (isIndepSet_emptyBisectorGraph_neighborSet G u).mono hsub
  calc 2 = ({v₁, v₂} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ G.emptyBisectorGraph.indepNum := hind.card_le_indepNum

private lemma two_le_indepNum_emptyBisectorGraph_of_walk_exit [Finite V] {G : SimpleGraph V}
    {x y : V} (hxy_adj : G.Adj x y) {a z : V} (ha : a = x ∨ a = y) (hzx : z ≠ x) (hzy : z ≠ y)
    (p : G.Walk a z) : 2 ≤ G.emptyBisectorGraph.indepNum := by
  induction p with
  | nil => rcases ha with rfl | rfl <;> contradiction
  | @cons a b _ hab _ ih =>
    by_cases hb : b = x ∨ b = y
    · exact ih hb hzx hzy
    · push Not at hb
      rcases ha with rfl | rfl
      · exact two_le_indepNum_of_two_neighbors hxy_adj hab hb.2.symm
      · exact two_le_indepNum_of_two_neighbors hxy_adj.symm hab hb.1.symm

/-- For every simple graph `G` on a finite vertex type with `Nat.card V ≠ 2`, the clique number
`G.cliqueNum` is at most `G.emptyBisectorGraph.indepNum`. -/
theorem cliqueNum_le_indepNum_emptyBisectorGraph [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V ≠ 2) : G.cliqueNum ≤ G.emptyBisectorGraph.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  rcases lt_trichotomy s.card 2 with hlt | heq | hgt
  · have hind : G.emptyBisectorGraph.IsIndepSet (s : Set V) := fun x hx y hy hne _ ↦
      hne (Finset.card_le_one.mp (by omega : s.card ≤ 1) x (Finset.mem_coe.mp hx)
        y (Finset.mem_coe.mp hy))
    exact hind.card_le_indepNum
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp heq
    have hxy_adj : G.Adj x y := hs.isClique (by simp) (by simp) hxy
    have hcard_le : 2 ≤ Fintype.card V := by
      have hle_u : ({x, y} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [Finset.card_pair hxy] at hle_u
    have hcard_ne : Fintype.card V ≠ 2 := by rwa [← Nat.card_eq_fintype_card]
    have hlt_univ : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair hxy, Finset.card_univ]; omega
    obtain ⟨z, -, hzxy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzxy
    rw [Finset.card_pair hxy]
    by_cases hr : G.Reachable x z
    · obtain ⟨p⟩ := hr
      exact two_le_indepNum_emptyBisectorGraph_of_walk_exit hxy_adj (Or.inl rfl) hzxy.1 hzxy.2 p
    · have hrzx : ¬ G.Reachable z x := fun h ↦ hr h.symm
      have hrzy : ¬ G.Reachable z y := fun h ↦ hr (hxy_adj.reachable.trans h.symm)
      have hbis : z ∈ G.bisector x y := by
        rw [mem_bisector_iff, edist_eq_top_of_not_reachable hrzx,
          edist_eq_top_of_not_reachable hrzy]
      have hnadj : ¬ G.emptyBisectorGraph.Adj x y := fun hadj ↦
        Set.notMem_empty z ((emptyBisectorGraph_adj.mp hadj).2 ▸ hbis)
      have hind : G.emptyBisectorGraph.IsIndepSet (({x, y} : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hnadj hadj
        · exact hnadj hadj.symm
        · exact hab rfl
      have h2 := hind.card_le_indepNum
      rwa [Finset.card_pair hxy] at h2
  · exact (isIndepSet_emptyBisectorGraph_of_isClique_of_three_le_card
      hs.isClique hgt).card_le_indepNum

end EmptyBisectorRelations

/-! ### 2. Tightness on `K_{r,s}`, `K_5 ⊙ N_1`, and `(K_n ⊙ N_m) ⊙ H` -/

section TightnessAndCoronaBound

variable {V W : Type*}

/-- For nonempty finite types `α, β` with `Nat.card α ≤ Nat.card β`, the complete bipartite graph
`completeBipartiteGraph α β` attains equality between `vertexCoverNum` of its empty bisector graph
and `equidistantDim` (both equal to `Nat.card α`). -/
theorem equidistantDim_completeBipartiteGraph {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] (hle : Nat.card α ≤ Nat.card β) :
    (completeBipartiteGraph α β).emptyBisectorGraph.vertexCoverNum = (Nat.card α : ℕ∞) ∧
      (completeBipartiteGraph α β).equidistantDim = (Nat.card α : ℕ∞) := by
  let G := completeBipartiteGraph α β
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hconn : G.Connected := by
    have : Nonempty (α ⊕ β) := ⟨Sum.inl a₀⟩
    refine ⟨fun x y ↦ ?_⟩
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact (Adj.reachable (by simp [G] : G.Adj (Sum.inl a₁) (Sum.inr b₀))).trans
        (Adj.reachable (by simp [G] : G.Adj (Sum.inr b₀) (Sum.inl a₂)))
    · exact Adj.reachable (by simp [G] : G.Adj (Sum.inl a₁) (Sum.inr b₂))
    · exact Adj.reachable (by simp [G] : G.Adj (Sum.inr b₁) (Sum.inl a₂))
    · exact (Adj.reachable (by simp [G] : G.Adj (Sum.inr b₁) (Sum.inl a₀))).trans
        (Adj.reachable (by simp [G] : G.Adj (Sum.inl a₀) (Sum.inr b₂)))
  let A : Set (α ⊕ β) := Set.range Sum.inl
  let B : Set (α ⊕ β) := Set.range Sum.inr
  have hBip : G.IsBipartiteWith A B := IsBipartiteWith.completeBipartiteGraph α β
  have hAB : A ∪ B = Set.univ := by
    ext (a | b)
    · exact iff_of_true (Or.inl ⟨a, rfl⟩) trivial
    · exact iff_of_true (Or.inr ⟨b, rfl⟩) trivial
  have hadj := emptyBisectorGraph_completeBipartite_of_isBipartiteWith hconn hBip hAB
  have hAncard : A.ncard = Nat.card α := by
    dsimp [A]; rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_univ]
  have hBncard : B.ncard = Nat.card β := by
    dsimp [B]; rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ]
  have hA_vc : G.emptyBisectorGraph.IsVertexCover A := fun u v huv ↦
    ((hadj u v).mp huv).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hvc_eq : G.emptyBisectorGraph.vertexCoverNum = (Nat.card α : ℕ∞) := by
    refine le_antisymm
      (hA_vc.vertexCoverNum_le.trans_eq
        ((Set.toFinite A).cast_ncard_eq.symm.trans (by rw [hAncard])))
      (le_iInf₂ fun C hC ↦ ?_)
    by_cases hAC : A ⊆ C
    · calc (Nat.card α : ℕ∞) = A.encard := by rw [← (Set.toFinite A).cast_ncard_eq, hAncard]
        _ ≤ C.encard := Set.encard_le_encard hAC
    · obtain ⟨a, haA, haC⟩ := Set.not_subset.mp hAC
      have hBC : B ⊆ C := fun b hbB ↦
        (hC ((hadj a b).mpr (Or.inl ⟨haA, hbB⟩))).resolve_left haC
      calc (Nat.card α : ℕ∞) ≤ (Nat.card β : ℕ∞) := by exact_mod_cast hle
        _ = B.encard := by rw [← (Set.toFinite B).cast_ncard_eq, hBncard]
        _ ≤ C.encard := Set.encard_le_encard hBC
  have hdeq : G.IsDistanceEqualizerSet A := by
    intro u v hu hv _
    rcases u with a₁ | b₁
    · exact (hu ⟨a₁, rfl⟩).elim
    · rcases v with a₂ | b₂
      · exact (hv ⟨a₂, rfl⟩).elim
      · refine ⟨Sum.inl a₀, ⟨a₀, rfl⟩, ?_⟩
        rw [mem_bisector_iff,
          edist_eq_one_iff_adj.mpr (by simp [G] : G.Adj (Sum.inl a₀) (Sum.inr b₁)),
          edist_eq_one_iff_adj.mpr (by simp [G] : G.Adj (Sum.inl a₀) (Sum.inr b₂))]
  have hdim_eq : G.equidistantDim = (Nat.card α : ℕ∞) := le_antisymm
    (hdeq.equidistantDim_le.trans_eq
      ((Set.toFinite A).cast_ncard_eq.symm.trans (by rw [hAncard])))
    (hvc_eq ▸ vertexCoverNum_emptyBisectorGraph_le_equidistantDim G)
  exact ⟨hvc_eq, hdim_eq⟩

private lemma exists_fin_ne_pair {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_two.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma edist_bot_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    (⊥ : SimpleGraph α).edist a b = ⊤ :=
  edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
    cases p with
    | nil => exact hab rfl
    | cons h _ => exact h

private lemma emptyBisectorGraph_knCoronaBot_adj {n : ℕ} {α : Type*} (hn : 3 ≤ n)
    (x y : Fin n ⊕ (Fin n × α)) :
    ((⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph α)).emptyBisectorGraph.Adj x y ↔
      (∃ i a, x = Sum.inl i ∧ y = Sum.inr (i, a)) ∨
        (∃ i a, y = Sum.inl i ∧ x = Sum.inr (i, a)) := by
  let G := (⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph α)
  have hadj_pair : ∀ (i : Fin n) (a : α),
      G.emptyBisectorGraph.Adj (Sum.inl i) (Sum.inr (i, a)) := by
    intro i a
    refine emptyBisectorGraph_adj.mpr ⟨Sum.inl_ne_inr,
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
    rw [mem_bisector_iff] at hz
    rcases z with k | ⟨k, b⟩
    · rw [edist_corona_inl_inl, edist_corona_inl_inr] at hz
      by_cases hki : k = i
      · subst hki; simp at hz
      · rw [edist_top_of_ne hki] at hz; norm_num at hz
    · by_cases hki : k = i
      · subst hki
        rw [edist_corona_inr_inl, edist_self, edist_corona_inr_inr_same] at hz
        by_cases hba : b = a
        · subst hba; simp at hz
        · rw [edist_bot_of_ne hba] at hz; norm_num at hz
      · rw [edist_corona_inr_inl, edist_corona_inr_inr_of_ne _ _ hki,
          edist_top_of_ne hki] at hz
        norm_num at hz
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hne, hbis⟩ := emptyBisectorGraph_adj.mp hadj
    rcases x with i | ⟨i, a⟩ <;> rcases y with j | ⟨j, b⟩
    · have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
      obtain ⟨k, hki, hkj⟩ := exists_fin_ne_pair hn i j
      have hmem : (Sum.inl k : Fin n ⊕ (Fin n × α)) ∈ G.bisector (Sum.inl i) (Sum.inl j) := by
        rw [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inl,
          edist_top_of_ne hki, edist_top_of_ne hkj]
      rw [hbis] at hmem; exact (Set.notMem_empty _ hmem).elim
    · by_cases hij : i = j
      · subst hij; exact Or.inl ⟨i, b, rfl, rfl⟩
      · have hmem : (Sum.inl j : Fin n ⊕ (Fin n × α)) ∈
            G.bisector (Sum.inl i) (Sum.inr (j, b)) := by
          rw [mem_bisector_iff, edist_corona_inl_inl, edist_corona_inl_inr,
            edist_top_of_ne (Ne.symm hij), edist_self, zero_add]
        rw [hbis] at hmem; exact (Set.notMem_empty _ hmem).elim
    · by_cases hij : j = i
      · subst hij; exact Or.inr ⟨j, a, rfl, rfl⟩
      · have hmem : (Sum.inl i : Fin n ⊕ (Fin n × α)) ∈
            G.bisector (Sum.inr (i, a)) (Sum.inl j) := by
          rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inl,
            edist_self, zero_add, edist_top_of_ne (Ne.symm hij)]
        rw [hbis] at hmem; exact (Set.notMem_empty _ hmem).elim
    · by_cases hij : i = j
      · subst hij
        have hmem : (Sum.inl i : Fin n ⊕ (Fin n × α)) ∈
            G.bisector (Sum.inr (i, a)) (Sum.inr (i, b)) := by
          rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inr]
        rw [hbis] at hmem; exact (Set.notMem_empty _ hmem).elim
      · obtain ⟨k, hki, hkj⟩ := exists_fin_ne_pair hn i j
        have hmem : (Sum.inl k : Fin n ⊕ (Fin n × α)) ∈
            G.bisector (Sum.inr (i, a)) (Sum.inr (j, b)) := by
          rw [mem_bisector_iff, edist_corona_inl_inr, edist_corona_inl_inr,
            edist_top_of_ne hki, edist_top_of_ne hkj]
        rw [hbis] at hmem; exact (Set.notMem_empty _ hmem).elim
  · rcases h with ⟨i, a, rfl, rfl⟩ | ⟨i, a, rfl, rfl⟩
    · exact hadj_pair i a
    · exact (hadj_pair i a).symm

/-- On $G = K_5 \odot N_1$, formalized as `(⊤ : SimpleGraph (Fin 5)).corona (⊥ : SimpleGraph Unit)`,
all five invariants `G.emptyBisectorGraph.vertexCoverNum`, `G.emptyBisectorGraph.indepNum`,
`G.equidistantDim`, `G.maxDegree`, and `G.cliqueNum` equal `5`, while `betaStar G = 0`. -/
theorem k5CoronaN1_invariants :
    let G := (⊤ : SimpleGraph (Fin 5)).corona (⊥ : SimpleGraph Unit)
    G.emptyBisectorGraph.vertexCoverNum = 5 ∧
      G.emptyBisectorGraph.indepNum = 5 ∧
      G.equidistantDim = 5 ∧
      G.maxDegree = 5 ∧
      G.cliqueNum = 5 ∧
      betaStar G = 0 := by
  intro G
  obtain ⟨hb0, hvc⟩ := betaStar_k5CoronaN1_eq_zero_and_vertexCoverNum_eq_five
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  have hcard10 : Nat.card (Fin 5 ⊕ (Fin 5 × Unit)) = 10 := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]
  have hind : G.emptyBisectorGraph.indepNum = 5 := by
    rw [hvc, hcard10] at hgallai; dsimp at hgallai; omega
  have htop_vc0 : (⊤ : SimpleGraph (Fin 5)).emptyBisectorGraph.vertexCoverNum = 0 :=
    vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_top_of_three_le_card (by decide))
  have hdim : G.equidistantDim = 5 := by
    have h := (equidistantDim_corona_eq_card_iff connected_top
      (H := (⊥ : SimpleGraph Unit))).mpr (Or.inl htop_vc0)
    rwa [Nat.card_fin] at h
  have hdeg0 : G.degree (Sum.inl 0) = 5 := by decide
  have hmax : G.maxDegree = 5 := le_antisymm
    ((maxDegree_le_indepNum_emptyBisectorGraph G).trans_eq hind)
    (hdeg0.symm.trans_le (G.degree_le_maxDegree (Sum.inl 0)))
  let K : Finset (Fin 5 ⊕ (Fin 5 × Unit)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hK_clique : G.IsClique (K : Set (Fin 5 ⊕ (Fin 5 × Unit))) := by
    intro x hx y hy hne
    simp only [K, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.coe_univ, Set.mem_univ, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    exact corona_adj_inl_inl.mpr (fun h ↦ hne (congrArg Sum.inl h))
  have hK_card : K.card = 5 := by simp [K]
  have hcliq : G.cliqueNum = 5 := le_antisymm
    ((cliqueNum_le_indepNum_emptyBisectorGraph (G := G)
      (by rw [hcard10]; decide)).trans_eq hind)
    (hK_card.symm.trans_le hK_clique.card_le_cliqueNum)
  exact ⟨hvc, hind, hdim, hmax, hcliq, hb0⟩

/-- Upper bound on the corona equidistant dimension `(G.corona H).equidistantDim` in terms of
`G.equidistantDim`: for finite `V, W` and connected `G`,
`(G.corona H).equidistantDim ≤ G.equidistantDim * Nat.card W + Nat.card V`. -/
theorem equidistantDim_corona_le_equidistantDim_mul_add_card [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    (G.corona H).equidistantDim ≤
      G.equidistantDim * (Nat.card W : ℕ∞) + (Nat.card V : ℕ∞) :=
  (equidistantDim_corona_le_upper_bound hG H).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (vertexCoverNum_emptyBisectorGraph_le_equidistantDim G) zero_le) le_rfl)

/-- For `3 ≤ n` and `1 ≤ m`, the corona `K_n ⊙ N_m` has equidistant dimension `n`. -/
theorem equidistantDim_knCoronaNm {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph (Fin m))).equidistantDim = (n : ℕ∞) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hvc0 : (⊤ : SimpleGraph (Fin n)).emptyBisectorGraph.vertexCoverNum = 0 :=
    vertexCoverNum_eq_zero.mpr (emptyBisectorGraph_top_of_three_le_card (by simp [hn]))
  have h := (equidistantDim_corona_eq_card_iff connected_top
    (H := (⊥ : SimpleGraph (Fin m)))).mpr (Or.inl hvc0)
  rwa [Nat.card_fin] at h

/-- For `3 ≤ n`, the forward-equalized intersection parameter `betaStar` of `K_n ⊙ N_m` is `0`. -/
theorem betaStar_knCoronaNm {n m : ℕ} (hn : 3 ≤ n) :
    betaStar ((⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph (Fin m))) = 0 := by
  let G := (⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph (Fin m))
  let U₀ : Set (Fin n ⊕ (Fin n × Fin m)) := Set.range Sum.inr
  let L₀ : Set (Fin n ⊕ (Fin n × Fin m)) := Set.range Sum.inl
  have hU₀ : G.emptyBisectorGraph.IsVertexCover U₀ := by
    intro x y hadj
    rcases (emptyBisectorGraph_knCoronaBot_adj hn x y).mp hadj with
      ⟨i, a, rfl, rfl⟩ | ⟨i, a, rfl, rfl⟩
    · exact Or.inr ⟨(i, a), rfl⟩
    · exact Or.inl ⟨(i, a), rfl⟩
  have hL₀ : G.emptyBisectorGraph.IsVertexCover L₀ := by
    intro x y hadj
    rcases (emptyBisectorGraph_knCoronaBot_adj hn x y).mp hadj with
      ⟨i, a, rfl, rfl⟩ | ⟨i, a, rfl, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  have hfwd : IsForwardEqualizedPair G U₀ L₀ := by
    refine isForwardEqualizedPair_iff.mpr ⟨?_, fun u v hu hv ↦ ?_⟩
    · ext (i | p)
      · exact iff_of_true (Or.inr ⟨i, rfl⟩) trivial
      · exact iff_of_true (Or.inl ⟨p, rfl⟩) trivial
    · rcases u with i | ⟨i, a⟩
      · exact (hu.2 ⟨i, rfl⟩).elim
      · rcases v with j | p
        · obtain ⟨k, hki, hkj⟩ := exists_fin_ne_pair hn i j
          refine ⟨Sum.inl k, ?_⟩
          rw [edist_corona_inl_inr, edist_corona_inl_inl, edist_top_of_ne hki,
            edist_top_of_ne hkj]
        · exact (hv.2 ⟨p, rfl⟩).elim
  have hinter : (U₀ ∩ L₀).ncard = 0 := by
    have hemp : U₀ ∩ L₀ = ∅ := by ext (i | p) <;> simp [U₀, L₀]
    rw [hemp, Set.ncard_empty]
  exact Nat.eq_zero_of_le_zero ((betaStar_le_ncard_inter hU₀ hL₀ hfwd).trans_eq hinter)

private lemma ncard_ge_and_eq_range_inl_of_isVertexCover_knCoronaNm {n m : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) {C : Set (Fin n ⊕ (Fin n × Fin m))}
    (hC : ((⊤ : SimpleGraph (Fin n)).corona
      (⊥ : SimpleGraph (Fin m))).emptyBisectorGraph.IsVertexCover C) :
    n ≤ C.ncard ∧ (C.ncard ≤ n → C = Set.range Sum.inl) := by
  classical
  let F : Finset (Fin n ⊕ (Fin n × Fin m)) := C.toFinset
  have hFC : F.card = C.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  let block : Fin n → Finset (Fin n ⊕ (Fin n × Fin m)) := fun i ↦
    F.filter fun x ↦ match x with | .inl j => j = i | .inr p => p.1 = i
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint block := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    simp only [block, Finset.mem_filter] at hxi hxj
    rcases x with k | ⟨k, a⟩ <;> exact hxi.2.symm.trans hxj.2
  have hbiUnion : (Finset.univ : Finset (Fin n)).biUnion block = F := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, block, Finset.mem_filter]
    rcases x with i | ⟨i, a⟩ <;> exact ⟨fun ⟨_, hxF, _⟩ ↦ hxF, fun hxF ↦ ⟨i, hxF, rfl⟩⟩
  have hsum : ∑ i : Fin n, (block i).card = F.card := by
    rw [← Finset.card_biUnion hdisj, hbiUnion]
  have hblock_mem : ∀ (i : Fin n), Sum.inl i ∉ C → ∀ a : Fin m, Sum.inr (i, a) ∈ block i := by
    intro i hi a
    have hadj := (emptyBisectorGraph_knCoronaBot_adj hn (Sum.inl i) (Sum.inr (i, a))).mpr
      (Or.inl ⟨i, a, rfl, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ((hC hadj).resolve_left hi), rfl⟩
  have hblock_ge1 : ∀ i : Fin n, 1 ≤ (block i).card := fun i ↦ by
    by_cases hi : Sum.inl i ∈ C
    · exact Finset.card_pos.mpr ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hi, rfl⟩⟩
    · exact Finset.card_pos.mpr ⟨Sum.inr (i, ⟨0, by omega⟩), hblock_mem i hi ⟨0, by omega⟩⟩
  have hn_le : n ≤ C.ncard := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (block i).card := Finset.sum_le_sum fun i _ ↦ hblock_ge1 i
      _ = C.ncard := hsum.trans hFC
  refine ⟨hn_le, fun hle ↦ ?_⟩
  have hall_inl : ∀ i : Fin n, Sum.inl i ∈ C := by
    intro i₀
    by_contra hi₀
    let fib : Finset (Fin n ⊕ (Fin n × Fin m)) :=
      Finset.univ.map ⟨fun a : Fin m ↦ Sum.inr (i₀, a),
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    have hsub : fib ⊆ block i₀ := by
      intro x hx
      simp only [fib, Finset.mem_map, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx; exact hblock_mem i₀ hi₀ a
    have hge2 : 2 ≤ (block i₀).card :=
      hm.trans ((by simp [fib] : m = fib.card).trans_le (Finset.card_le_card hsub))
    have hsum_gt : n + 1 ≤ ∑ i : Fin n, (block i).card := by
      have hi₀_mem : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
      rw [← Finset.add_sum_erase _ _ hi₀_mem]
      have herase : n - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, (block i).card := by
        calc n - 1 = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp [Finset.card_erase_of_mem hi₀_mem]
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, (block i).card :=
            Finset.sum_le_sum fun i _ ↦ hblock_ge1 i
      omega
    rw [hsum, hFC] at hsum_gt; omega
  have hrange_sub : Set.range Sum.inl ⊆ C := by rintro _ ⟨i, rfl⟩; exact hall_inl i
  have hrange_ncard : (Set.range Sum.inl : Set (Fin n ⊕ (Fin n × Fin m))).ncard = n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_univ, Nat.card_fin]
  exact (Set.eq_of_subset_of_ncard_le hrange_sub (hle.trans_eq hrange_ncard.symm)
    (Set.toFinite C)).symm

/-- Tightness of `equidistantDim_corona_le_equidistantDim_mul_add_card` on $G = K_n \odot N_m$:
for `3 ≤ n`, `2 ≤ m`, and any finite graph `H : SimpleGraph W` with `n + 1 < Nat.card W`,
`(G.corona H).equidistantDim = G.equidistantDim * Nat.card W + Nat.card V(G)`. -/
theorem equidistantDim_knCoronaNm_corona [Finite W] {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    {H : SimpleGraph W} (hW : n + 1 < Nat.card W) :
    let G := (⊤ : SimpleGraph (Fin n)).corona (⊥ : SimpleGraph (Fin m))
    (G.corona H).equidistantDim =
      G.equidistantDim * (Nat.card W : ℕ∞) +
        (Nat.card (Fin n ⊕ (Fin n × Fin m)) : ℕ∞) := by
  intro G
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hWpos : 0 < Nat.card W := by omega
  have : Nonempty W := (Nat.card_pos_iff.mp hWpos).1
  have hG : G.Connected := connected_top.corona (⊥ : SimpleGraph (Fin m))
  have hGdim : G.equidistantDim = (n : ℕ∞) := equidistantDim_knCoronaNm hn (by omega)
  have hub := equidistantDim_corona_le_equidistantDim_mul_add_card hG H
  refine le_antisymm hub ?_
  obtain ⟨S, hS_deq, hS_card, hS_unif⟩ :=
    exists_optimal_fiber_uniform_distanceEqualizerSet hG H
  let U : Set (Fin n ⊕ (Fin n × Fin m)) := fiberSupport W (S : Set _)
  let L : Set (Fin n ⊕ (Fin n × Fin m)) := baseSlice W (S : Set _)
  have hU_vc : G.emptyBisectorGraph.IsVertexCover U :=
    isVertexCover_fiberSupport_of_isDistanceEqualizerSet hG hS_deq
  have hL_vc : G.emptyBisectorGraph.IsVertexCover L :=
    isVertexCover_baseSlice_of_isDistanceEqualizerSet hG hS_deq
  have hSeq : (S : Set _) = coronaLiftPair W U L := eq_coronaLiftPair_of_fiber_uniform hS_unif
  have hfwd : IsForwardEqualizedPair G U L :=
    (isDistanceEqualizerSet_coronaLiftPair_iff hG hU_vc hL_vc).mp (hSeq ▸ hS_deq)
  obtain ⟨hU_ge, hU_uniq⟩ := ncard_ge_and_eq_range_inl_of_isVertexCover_knCoronaNm hn hm hU_vc
  have hS_ncard : S.card = U.ncard * Nat.card W + L.ncard :=
    (Set.ncard_coe_finset S).symm.trans (ncard_eq_of_fiber_uniform hS_unif)
  have hub_nat : S.card ≤ n * Nat.card W + Nat.card (Fin n ⊕ (Fin n × Fin m)) := by
    have hcast : (S.card : ℕ∞) ≤
        ((n * Nat.card W + Nat.card (Fin n ⊕ (Fin n × Fin m)) : ℕ) : ℕ∞) := by
      push_cast; rw [hS_card, ← hGdim]; exact hub
    exact_mod_cast hcast
  have hie : (U ∪ L).ncard + (U ∩ L).ncard = U.ncard + L.ncard :=
    Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [(isForwardEqualizedPair_iff.mp hfwd).1, Set.ncard_univ] at hie
  have hU_le_n : U.ncard ≤ n := by
    by_contra hgt
    have hmul : (n + 1) * 1 ≤ (Nat.card W - 1) * (U.ncard - n) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexpand : U.ncard * Nat.card W =
        n * Nat.card W + (U.ncard - n) * (Nat.card W - 1) + (U.ncard - n) := by
      have hw1 : Nat.card W = (Nat.card W - 1) + 1 := by omega
      have hu1 : U.ncard = n + (U.ncard - n) := by omega
      nth_rw 1 [hu1]; rw [add_mul]; nth_rw 2 [hw1]; rw [mul_add, mul_one, add_assoc]
    rw [mul_comm (Nat.card W - 1)] at hmul; omega
  have hU_eq : U = Set.range Sum.inl := hU_uniq hU_le_n
  have hL_univ : L = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hUL := (isForwardEqualizedPair_iff.mp hfwd).1
    rcases x with i | p
    · by_contra hiL
      obtain ⟨j, hj_ne_i, -⟩ := exists_fin_ne_pair hn i i
      let a₀ : Fin m := ⟨0, by omega⟩
      have hv_not_U : (Sum.inr (j, a₀) : Fin n ⊕ (Fin n × Fin m)) ∉ U := by rw [hU_eq]; simp
      have hv_mem_L : (Sum.inr (j, a₀) : Fin n ⊕ (Fin n × Fin m)) ∈ L :=
        ((Set.mem_union _ _ _).mp (hUL.symm ▸ Set.mem_univ _)).resolve_left hv_not_U
      have hu_mem_U : (Sum.inl i : Fin n ⊕ (Fin n × Fin m)) ∈ U := hU_eq ▸ ⟨i, rfl⟩
      obtain ⟨w, hw⟩ := (isForwardEqualizedPair_iff.mp hfwd).2 ⟨hu_mem_U, hiL⟩
        ⟨hv_mem_L, hv_not_U⟩
      rcases w with r | ⟨r, b⟩
      · rw [edist_corona_inl_inl, edist_corona_inl_inr] at hw
        by_cases hri : r = i
        · subst hri; rw [edist_self, edist_top_of_ne hj_ne_i.symm] at hw; norm_num at hw
        · rw [edist_top_of_ne hri] at hw
          by_cases hrj : r = j
          · subst hrj; rw [edist_self] at hw; norm_num at hw
          · rw [edist_top_of_ne hrj] at hw; norm_num at hw
      · by_cases hrj : r = j
        · subst hrj
          rw [edist_corona_inr_inl, edist_top_of_ne hj_ne_i, edist_corona_inr_inr_same] at hw
          by_cases hba : b = a₀
          · subst hba; norm_num at hw
          · rw [edist_bot_of_ne hba] at hw; norm_num at hw
        · rw [edist_corona_inr_inl, edist_corona_inr_inr_of_ne _ _ hrj,
            edist_top_of_ne hrj] at hw
          by_cases hri : r = i
          · subst hri; norm_num at hw
          · rw [edist_top_of_ne hri] at hw; norm_num at hw
    · have hp_not_U : (Sum.inr p : Fin n ⊕ (Fin n × Fin m)) ∉ U := by rw [hU_eq]; simp
      exact ((Set.mem_union _ _ _).mp (hUL.symm ▸ Set.mem_univ _)).resolve_left hp_not_U
  have hU_card_eq : U.ncard = n := le_antisymm hU_le_n hU_ge
  have hL_card_eq : L.ncard = Nat.card (Fin n ⊕ (Fin n × Fin m)) := by
    rw [hL_univ, Set.ncard_univ]
  rw [← hS_card, hS_ncard, hU_card_eq, hL_card_eq, hGdim]
  push_cast; exact le_rfl

end TightnessAndCoronaBound

/-! ### 3. Base Graphs with a Vertex of Eccentricity at Most `2` -/

section EccentricityAtMostTwo

variable {V W : Type*}

private lemma connected_of_eccent_le_two {G : SimpleGraph V} {u : V}
    (hu : G.eccent u ≤ 2) : G.Connected := by
  have : Nonempty V := ⟨u⟩
  have hreach : ∀ v : V, G.Reachable u v := fun v ↦
    edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤) (edist_le_eccent.trans hu))
  exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩

private lemma edist_eq_two_of_eccent_le_two {G : SimpleGraph V} {u v : V}
    (hu : G.eccent u ≤ 2) (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : G.edist u v = 2 := by
  have hle : G.edist u v ≤ 2 := edist_le_eccent.trans hu
  have hpos : 1 ≤ G.edist u v := Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne)
  have hne1 : G.edist u v ≠ 1 := mt edist_eq_one_iff_adj.mp hnadj
  have hgt1 : 1 < G.edist u v := lt_of_le_of_ne hpos (Ne.symm hne1)
  exact le_antisymm hle (le_of_eq_of_le one_add_one_eq_two.symm (Order.add_one_le_of_lt hgt1))

private lemma bisector_nonempty_of_eccent_le_two_of_not_adj {G : SimpleGraph V} {u w : V}
    (hu : G.eccent u ≤ 2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (G.bisector u w).Nonempty := by
  obtain ⟨_, _, x, hux, hwx⟩ := edist_eq_two_iff.mp (edist_eq_two_of_eccent_le_two hu huw hnadj)
  refine ⟨x, ?_⟩
  rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr hux.symm, edist_eq_one_iff_adj.mpr hwx.symm]

/-- If `u` has eccentricity at most `2` in `G`, then `G.neighborSet u` and `(G.neighborSet u)ᶜ`
form a bipartition of `G.emptyBisectorGraph`. -/
theorem isBipartiteWith_emptyBisectorGraph_of_eccent_le_two {G : SimpleGraph V} {u : V}
    (hu : G.eccent u ≤ 2) :
    G.emptyBisectorGraph.IsBipartiteWith (G.neighborSet u) (G.neighborSet u)ᶜ := by
  refine ⟨disjoint_compl_right, fun v w hadj ↦ ?_⟩
  obtain ⟨hvw, hbis⟩ := emptyBisectorGraph_adj.mp hadj
  by_cases hv : v ∈ G.neighborSet u <;> by_cases hw : w ∈ G.neighborSet u
  · exact (isIndepSet_emptyBisectorGraph_neighborSet G u hv hw hvw hadj).elim
  · exact Or.inl ⟨hv, hw⟩
  · exact Or.inr ⟨hv, hw⟩
  · exfalso
    by_cases hvu : v = u
    · subst hvu
      exact (bisector_nonempty_of_eccent_le_two_of_not_adj hu hvw hw).ne_empty hbis
    · by_cases hwu : w = u
      · subst hwu
        rw [bisector_comm] at hbis
        exact (bisector_nonempty_of_eccent_le_two_of_not_adj hu hvw.symm hv).ne_empty hbis
      · have hmem : u ∈ G.bisector v w := by
          rw [mem_bisector_iff, edist_eq_two_of_eccent_le_two hu (Ne.symm hvu) hv,
            edist_eq_two_of_eccent_le_two hu (Ne.symm hwu) hw]
        rw [hbis] at hmem; exact Set.notMem_empty u hmem

private lemma isVertexCover_and_forwardEqualized_of_eccent_le_two {G : SimpleGraph V} {u : V}
    (hu : G.eccent u ≤ 2) :
    G.emptyBisectorGraph.IsVertexCover (G.neighborSet u)ᶜ ∧
      G.emptyBisectorGraph.IsVertexCover (G.neighborSet u) ∧
      IsForwardEqualizedPair G (G.neighborSet u)ᶜ (G.neighborSet u) := by
  have hB := isBipartiteWith_emptyBisectorGraph_of_eccent_le_two hu
  have hU_vc : G.emptyBisectorGraph.IsVertexCover (G.neighborSet u)ᶜ := fun x y hxy ↦
    (hB.mem_of_adj hxy).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)
  have hL_vc : G.emptyBisectorGraph.IsVertexCover (G.neighborSet u) := fun x y hxy ↦
    (hB.mem_of_adj hxy).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  refine ⟨hU_vc, hL_vc, isForwardEqualizedPair_iff.mpr
    ⟨Set.compl_union_self _, fun y x hy hx ↦ ?_⟩⟩
  by_cases hxy : G.Adj x y
  · refine ⟨x, ?_⟩
    rw [edist_eq_one_iff_adj.mpr hxy, edist_self, zero_add]
  · have huy : u ≠ y := fun h ↦ hxy (h ▸ hx.1.symm)
    refine ⟨u, ?_⟩
    rw [edist_eq_two_of_eccent_le_two hu huy hy.1, edist_eq_one_iff_adj.mpr hx.1,
      one_add_one_eq_two]

/-- If `u` has eccentricity at most `2` in `G` and `W` is nonempty, then
`coronaLiftPair W (G.neighborSet u)ᶜ (G.neighborSet u)` is a distance-equalizer set of
`G.corona H`. -/
theorem isDistanceEqualizerSet_corona_of_eccent_le_two [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {u : V} (hu : G.eccent u ≤ 2) :
    (G.corona H).IsDistanceEqualizerSet
      (coronaLiftPair W (G.neighborSet u)ᶜ (G.neighborSet u)) := by
  obtain ⟨hU_vc, hL_vc, hfwd⟩ := isVertexCover_and_forwardEqualized_of_eccent_le_two hu
  exact (isDistanceEqualizerSet_coronaLiftPair_iff (connected_of_eccent_le_two hu)
    hU_vc hL_vc).mpr hfwd

/-- If `G` contains a vertex `u` of eccentricity at most `2`, then `betaStar G = 0`. -/
theorem betaStar_eq_zero_of_eccent_le_two {G : SimpleGraph V} {u : V}
    (hu : G.eccent u ≤ 2) : betaStar G = 0 := by
  obtain ⟨hU_vc, hL_vc, hfwd⟩ := isVertexCover_and_forwardEqualized_of_eccent_le_two hu
  have hle := betaStar_le_ncard_inter hU_vc hL_vc hfwd
  rw [Set.compl_inter_self, Set.ncard_empty] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- If `G` contains a vertex `u` of eccentricity at most `2` and `H` is a single-vertex graph
(`Nat.card W = 1`), then `(G.corona H).equidistantDim = Nat.card V`. -/
theorem equidistantDim_corona_unit_of_eccent_le_two [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hW : Nat.card W = 1) {u : V} (hu : G.eccent u ≤ 2) :
    (G.corona H).equidistantDim = (Nat.card V : ℕ∞) := by
  have hWpos : 0 < Nat.card W := by omega
  have : Nonempty W := (Nat.card_pos_iff.mp hWpos).1
  exact (equidistantDim_corona_eq_card_iff (connected_of_eccent_le_two hu)).mpr
    (Or.inr ⟨hW, betaStar_eq_zero_of_eccent_le_two hu⟩)

/-- Specialization of `equidistantDim_corona_unit_of_eccent_le_two` to any nonempty subsingleton
fiber type `W` (such as `Unit` or `Fin 1`). -/
theorem equidistantDim_corona_subsingleton_of_eccent_le_two [Finite V] [Subsingleton W]
    [Nonempty W] {G : SimpleGraph V} (H : SimpleGraph W) {u : V} (hu : G.eccent u ≤ 2) :
    (G.corona H).equidistantDim = (Nat.card V : ℕ∞) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Unique W := ⟨⟨w₀⟩, fun w ↦ Subsingleton.elim w w₀⟩
  exact equidistantDim_corona_unit_of_eccent_le_two Nat.card_unique hu

/-- If `G` contains a vertex of eccentricity at most `2`, then `G.emptyBisectorGraph` is
bipartite. -/
theorem isBipartite_emptyBisectorGraph_of_eccent_le_two {G : SimpleGraph V} {u : V}
    (hu : G.eccent u ≤ 2) : G.emptyBisectorGraph.IsBipartite :=
  (isBipartiteWith_emptyBisectorGraph_of_eccent_le_two hu).isBipartite

/-- If `u` has eccentricity at most `2` in a finite graph `G` and `W` is finite and nonempty, then
`(G.corona H).equidistantDim ≤ (Fintype.card V - G.degree u) * Nat.card W + G.degree u`. -/
theorem equidistantDim_corona_le_of_eccent_le_two [Fintype V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (H : SimpleGraph W) {u : V}
    (hu : G.eccent u ≤ 2) :
    (G.corona H).equidistantDim ≤
      ((Fintype.card V - G.degree u : ℕ) : ℕ∞) * (Nat.card W : ℕ∞) + (G.degree u : ℕ∞) := by
  classical
  have hdeq := isDistanceEqualizerSet_corona_of_eccent_le_two (H := H) hu
  have hset_L : G.neighborSet u = (G.neighborFinset u : Set V) := (G.coe_neighborFinset u).symm
  have hL_enc : (G.neighborSet u).encard = (G.degree u : ℕ∞) :=
    (congrArg Set.encard hset_L).trans
      ((Set.encard_coe_eq_coe_finsetCard _).trans (by rw [card_neighborFinset_eq_degree]))
  have hset_U : ((G.neighborSet u)ᶜ : Set V) = (((G.neighborFinset u)ᶜ : Finset V) : Set V) :=
    (congrArg Compl.compl hset_L).trans (Finset.coe_compl _).symm
  have hU_enc : ((G.neighborSet u)ᶜ : Set V).encard =
      ((Fintype.card V - G.degree u : ℕ) : ℕ∞) :=
    (congrArg Set.encard hset_U).trans ((Set.encard_coe_eq_coe_finsetCard _).trans
      (by rw [Finset.card_compl, card_neighborFinset_eq_degree]))
  calc (G.corona H).equidistantDim
      ≤ (coronaLiftPair W (G.neighborSet u)ᶜ (G.neighborSet u)).encard := hdeq.equidistantDim_le
    _ = ((G.neighborSet u)ᶜ : Set V).encard * (Nat.card W : ℕ∞) +
          (G.neighborSet u).encard := encard_coronaLiftPair _ _
    _ = ((Fintype.card V - G.degree u : ℕ) : ℕ∞) * (Nat.card W : ℕ∞) + (G.degree u : ℕ∞) := by
          rw [hU_enc, hL_enc]

/-- If `G` contains a vertex `u` with `G.eccent u ≤ 2` and
`G.degree u = G.emptyBisectorGraph.indepNum`, then `(G.corona H).equidistantDim` attains the
lower bound `G.emptyBisectorGraph.vertexCoverNum * Nat.card W + G.emptyBisectorGraph.indepNum`. -/
theorem equidistantDim_corona_eq_of_eccent_le_two_of_degree_eq_indepNum [Fintype V]
    [Finite W] [Nonempty W] {G : SimpleGraph V} [DecidableRel G.Adj] (H : SimpleGraph W)
    {u : V} (hu : G.eccent u ≤ 2) (hdeg : G.degree u = G.emptyBisectorGraph.indepNum) :
    (G.corona H).equidistantDim =
      G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
        (G.emptyBisectorGraph.indepNum : ℕ∞) := by
  refine le_antisymm ?_ (lower_bound_without_betaStar (connected_of_eccent_le_two hu) H)
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  rw [Nat.card_eq_fintype_card] at hgallai
  have hsub : Fintype.card V - G.degree u = G.emptyBisectorGraph.vertexCoverNum.toNat := by omega
  calc (G.corona H).equidistantDim
      ≤ ((Fintype.card V - G.degree u : ℕ) : ℕ∞) * (Nat.card W : ℕ∞) + (G.degree u : ℕ∞) :=
        equidistantDim_corona_le_of_eccent_le_two H hu
    _ = G.emptyBisectorGraph.vertexCoverNum * (Nat.card W : ℕ∞) +
          (G.emptyBisectorGraph.indepNum : ℕ∞) := by
        rw [hsub, ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, hdeg]

end EccentricityAtMostTwo

/-! ### 4. Base Graphs with a Universal Vertex (`G.maxDegree = Fintype.card V - 1`) -/

section UniversalVertexBase

variable {V W : Type*}

private lemma exists_isUniversal_of_maxDegree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (hmax : G.maxDegree = Fintype.card V - 1) :
    ∃ u : V, G.IsUniversal u ∧ G.degree u = Fintype.card V - 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu_deg⟩ := G.exists_maximal_degree_vertex
  have hdeg : G.degree u = Fintype.card V - 1 := hu_deg.symm.trans hmax
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
    Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u v).mp hv |>.ne', Finset.mem_univ v⟩
  have hcard_eq : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      card_neighborFinset_eq_degree, hdeg]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq
  refine ⟨u, fun v huv ↦ ?_, hdeg⟩
  exact (G.mem_neighborFinset u v).mp (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)

/-- Every graph `G` on `2 ≤ Fintype.card V` vertices satisfying
`G.maxDegree = Fintype.card V - 1` has minimum degree `1 ≤ G.minDegree`. -/
theorem one_le_minDegree_of_maxDegree_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (hmax : G.maxDegree = Fintype.card V - 1) :
    1 ≤ G.minDegree := by
  obtain ⟨u, hu, hdeg_u⟩ := exists_isUniversal_of_maxDegree_eq_card_sub_one hV hmax
  have : Nonempty V := ⟨u⟩
  refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
  by_cases hvu : v = u
  · subst hvu; omega
  · rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr (hu (Ne.symm hvu)).symm⟩

/-- When `2 ≤ Fintype.card V`, `G.maxDegree = Fintype.card V - 1`, and `2 ≤ G.minDegree`, the
corona equidistant dimension `(G.corona H).equidistantDim` equals `Fintype.card V`. -/
theorem equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_two_le_minDegree [Fintype V]
    [Finite W] [Nonempty W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hmax : G.maxDegree = Fintype.card V - 1)
    (hmin : 2 ≤ G.minDegree) (H : SimpleGraph W) :
    (G.corona H).equidistantDim = (Fintype.card V : ℕ∞) := by
  classical
  obtain ⟨u, hu, -⟩ := exists_isUniversal_of_maxDegree_eq_card_sub_one hV hmax
  have hu_ecc : G.eccent u ≤ 2 := ((eccent_le_one_iff u).mpr hu).trans (by decide)
  have hG : G.Connected := connected_of_eccent_le_two hu_ecc
  have hexists_common : ∀ {v : V}, v ≠ u → (G.bisector u v).Nonempty := by
    intro v _
    have hdeg_v : 2 ≤ (G.neighborFinset v).card :=
      (hmin.trans (G.minDegree_le_degree v)).trans_eq (G.card_neighborFinset_eq_degree v).symm
    have herase_pos : 0 < ((G.neighborFinset v).erase u).card := by
      by_cases humem : u ∈ G.neighborFinset v
      · rw [Finset.card_erase_of_mem humem]; omega
      · rw [Finset.erase_eq_of_notMem humem]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
    obtain ⟨hwu, hwv⟩ := Finset.mem_erase.mp hw
    refine ⟨w, ?_⟩
    rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr (hu (Ne.symm hwu)).symm,
      edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v w).mp hwv).symm]
  have hbot : G.emptyBisectorGraph = ⊥ := by
    rw [eq_bot_iff_forall_not_adj]
    intro x y hadj
    obtain ⟨hxy, hbis⟩ := emptyBisectorGraph_adj.mp hadj
    by_cases hxu : x = u
    · subst hxu; exact (hexists_common (Ne.symm hxy)).ne_empty hbis
    · by_cases hyu : y = u
      · subst hyu; rw [bisector_comm] at hbis; exact (hexists_common hxy).ne_empty hbis
      · have hmem : u ∈ G.bisector x y := by
          rw [mem_bisector_iff, edist_eq_one_iff_adj.mpr (hu (Ne.symm hxu)),
            edist_eq_one_iff_adj.mpr (hu (Ne.symm hyu))]
        rw [hbis] at hmem; exact Set.notMem_empty u hmem
  have heq := (equidistantDim_corona_eq_card_iff hG (H := H)).mpr
    (Or.inl (vertexCoverNum_eq_zero.mpr hbot))
  rwa [Nat.card_eq_fintype_card] at heq

/-- When `2 ≤ Fintype.card V`, `G.maxDegree = Fintype.card V - 1`, and `G.minDegree = 1`, the
corona equidistant dimension `(G.corona H).equidistantDim` equals
`Nat.card W + (Fintype.card V - 1)`. -/
theorem equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_minDegree_eq_one [Fintype V]
    [Finite W] [Nonempty W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (hmax : G.maxDegree = Fintype.card V - 1)
    (hmin : G.minDegree = 1) (H : SimpleGraph W) :
    (G.corona H).equidistantDim =
      (Nat.card W : ℕ∞) + ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨u, hu, hdeg_u⟩ := exists_isUniversal_of_maxDegree_eq_card_sub_one hV hmax
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hu_ecc : G.eccent u ≤ 2 := ((eccent_le_one_iff u).mpr hu).trans (by decide)
  obtain ⟨v, hvu, hdeg_v⟩ : ∃ v : V, v ≠ u ∧ G.degree v = 1 := by
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    by_cases hv₀u : v₀ = u
    · subst hv₀u
      have hcard2 : Fintype.card V = 2 := by omega
      obtain ⟨v', hv'⟩ := exists_ne v₀
      exact ⟨v', hv', le_antisymm ((G.degree_le_maxDegree v').trans (by omega))
        (hmin ▸ G.minDegree_le_degree v')⟩
    · exact ⟨v₀, hv₀u, hv₀.symm.trans hmin⟩
  have hneigh_v : G.neighborFinset v = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨(G.mem_neighborFinset v u).mpr
      (hu (Ne.symm hvu)).symm, fun w hw ↦ ?_⟩
    have hcard1 : (G.neighborFinset v).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree, hdeg_v]
    exact Finset.card_le_one.mp hcard1 w hw u
      ((G.mem_neighborFinset v u).mpr (hu (Ne.symm hvu)).symm)
  have hadj_uv : G.emptyBisectorGraph.Adj u v := by
    refine emptyBisectorGraph_adj.mpr ⟨Ne.symm hvu,
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    rw [mem_bisector_iff] at hw
    by_cases hwu : w = u
    · subst hwu
      rw [edist_self, edist_eq_one_iff_adj.mpr (hu (Ne.symm hvu))] at hw
      exact zero_ne_one hw
    · by_cases hwv : w = v
      · subst hwv
        rw [edist_eq_one_iff_adj.mpr (hu (Ne.symm hvu)).symm, edist_self] at hw
        exact one_ne_zero hw
      · rw [edist_eq_one_iff_adj.mpr (hu (Ne.symm hwu)).symm] at hw
        have hadj_vw : G.Adj v w := (edist_eq_one_iff_adj.mp hw.symm).symm
        exact hwu (Finset.mem_singleton.mp (hneigh_v ▸ (G.mem_neighborFinset v w).mpr hadj_vw))
  have hne_bot : G.emptyBisectorGraph ≠ ⊥ := fun hbot ↦ by simp [hbot] at hadj_uv
  have hvc_pos : 1 ≤ G.emptyBisectorGraph.vertexCoverNum.toNat := by
    by_contra h0
    have htoNat0 : G.emptyBisectorGraph.vertexCoverNum.toNat = 0 := by omega
    have hvc0 : G.emptyBisectorGraph.vertexCoverNum = 0 := by
      rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, htoNat0, Nat.cast_zero]
    exact hne_bot (vertexCoverNum_eq_zero.mp hvc0)
  have hgallai := toNat_vertexCoverNum_add_indepNum_eq_card G.emptyBisectorGraph
  rw [Nat.card_eq_fintype_card] at hgallai
  have hind_ge : Fintype.card V - 1 ≤ G.emptyBisectorGraph.indepNum :=
    hdeg_u ▸ degree_le_indepNum_emptyBisectorGraph G u
  have hind_eq : G.emptyBisectorGraph.indepNum = Fintype.card V - 1 := by omega
  have hvc_toNat : G.emptyBisectorGraph.vertexCoverNum.toNat = 1 := by omega
  have hvc_eq : G.emptyBisectorGraph.vertexCoverNum = 1 := by
    rw [← ENat.natCast_toNat vertexCoverNum_ne_top_of_finite, hvc_toNat, Nat.cast_one]
  rw [equidistantDim_corona_eq_of_eccent_le_two_of_degree_eq_indepNum H hu_ecc
    (hdeg_u.trans hind_eq.symm), hvc_eq, one_mul, hind_eq]

/-- Dichotomy for the equidistant dimension of `G.corona H` when `G` has a universal vertex
(`2 ≤ Fintype.card V` and `G.maxDegree = Fintype.card V - 1`): equal to `Fintype.card V` when
`2 ≤ G.minDegree`, and `Nat.card W + (Fintype.card V - 1)` otherwise (`G.minDegree = 1`). -/
theorem equidistantDim_corona_of_maxDegree_eq_card_sub_one [Fintype V] [Finite W]
    [Nonempty W] {G : SimpleGraph V} [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hmax : G.maxDegree = Fintype.card V - 1) (H : SimpleGraph W) :
    (G.corona H).equidistantDim =
      if 2 ≤ G.minDegree then (Fintype.card V : ℕ∞)
      else (Nat.card W : ℕ∞) + ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  split_ifs with hmin
  · exact equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_two_le_minDegree hV hmax hmin H
  · have hge1 := one_le_minDegree_of_maxDegree_eq_card_sub_one hV hmax
    exact equidistantDim_corona_of_maxDegree_eq_card_sub_one_of_minDegree_eq_one hV hmax
      (by omega) H

end UniversalVertexBase

end Papers.arxiv_2602_23884
