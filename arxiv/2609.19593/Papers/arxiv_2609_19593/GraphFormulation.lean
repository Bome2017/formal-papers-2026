module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daichi Kawashima, Noriyoshi Sukegawa,
   "Condorcet-type properties of the linear ordering problem with ties", arXiv:2609.19593 (v1),
   https://arxiv.org/abs/2609.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2609_19593.Preliminaries

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Graph Formulation of the Linear Ordering Problem with Ties

This module formalizes Section 4 (*"Graph formulation"*, ) and
Appendix A (*"Proofs for the graph representation"*, ) of Daichi
Kawashima and Noriyoshi Sukegawa, *"Condorcet-type properties of the linear ordering problem with
ties"* (`arXiv:2609.19593v1`):

1. **Unicycle-free directed graphs (Section 4.1, Definition 4)**:
   - `IsUnicycle D C`: a directed cycle `C` in `D` whose reverse `C.reverse` is not a directed
     cycle in `D` (equivalently, `C` is not a directed cycle in `D.reverse`).
   - `IsUnicycleFree D`: a directed graph containing no unicycle.
   - `IsDirectedCycle.toSCC_eq`: all vertices on any directed cycle belong to the same strongly
     connected component.
   - `isUnicycleFree_iff_forall_toSCC_eq_adj_symm`: a directed graph is unicycle-free if and only
     if its adjacency relation is symmetric within every strongly connected component.
2. **Parsimonious extensions (Section 4.1, Definition 5, Observation 2, Figure 4, & Appendix A)**:
   - `IsLinearExtension D π` and `IsParsimoniousExtension D π`.
   - `IsLinearExtension.eq_of_toSCC_eq`: any linear extension assigns equal ranks to vertices in
     the same strongly connected component.
   - `exists_isParsimoniousExtension_iff_isUnicycleFree`: Observation 2
     (, proved in Appendix A )
     stating that a directed graph on a finite vertex set admits a parsimonious extension if and
     only if it is unicycle-free.
   - `fig4aDigraph`, `fig4bDigraph`, `fig4cDigraph`: the three concrete 3-vertex examples from
     Figure 4.
3. **Feasible arc sets, the weighted unicycle-free graph problem (`WUCF`), and Lemma 1
   (Section 4.2, Definitions 6–7 & Lemma 1)**:
   - `addedArcs G F` ($\mathrm{add}(F) = F \setminus A$) and `IsFeasibleArcSet G F`
     (, conditions (F1)–(F3)).
   - Arc preference `ArcPrefers F x y` ($x \succ_F y$), arc tie `ArcTied F x y` ($x \sim_F y$),
     pairwise contribution `wucfPairContrib W F x y`, objective `wucfObjective W F` ($g_W(F)$), and
     optimality `IsOptimalWUCF G W F`.
   - Associated arc set `arcSetOfRanking W π` ($F_\pi$) and Lemma 1:
     `isParsimoniousExtension_arcSetOfRanking`, `isFeasibleArcSet_arcSetOfRanking`,
     `IsFeasibleArcSet.exists_isParsimoniousExtension`, the exact objective identities
     `loptObjective_eq_wucfObjective_add_inactive`,
     `loptObjective_parsimonious_eq_wucfObjective_add_inactive`,
     `loptObjective_eq_wucfObjective`, `wucfObjective_eq_loptObjective`, and the optimality
     equivalences `isOptimalLOPT_iff_isOptimalWUCF`, `isOptimalLOPT_of_isOptimalWUCF`, and
     `exists_isOptimalWUCF`.

## Main declarations

- `Papers.arxiv_2609_19593.IsUnicycle`, `isDirectedCycle_reverse_iff`,
  `isUnicycle_iff_not_reverse_isDirectedCycle`, `IsUnicycleFree`,
  `IsDirectedCycle.toSCC_eq`, `isUnicycleFree_iff_forall_toSCC_eq_adj_symm`
- `Papers.arxiv_2609_19593.IsLinearExtension`, `IsParsimoniousExtension`,
  `IsLinearExtension.le_of_reflTransGen`, `IsLinearExtension.eq_of_toSCC_eq`,
  `exists_isParsimoniousExtension_iff_isUnicycleFree`
- `Papers.arxiv_2609_19593.fig4aDigraph`, `fig4aRanking`, `isParsimoniousExtension_fig4a`,
  `isUnicycleFree_fig4aDigraph`, `fig4bDigraph`, `fig4bRanking`, `isParsimoniousExtension_fig4b`,
  `isUnicycleFree_fig4bDigraph`, `fig4cDigraph`, `isUnicycle_fig4cDigraph`,
  `not_isUnicycleFree_fig4cDigraph`, `not_exists_isParsimoniousExtension_fig4cDigraph`
- `Papers.arxiv_2609_19593.addedArcs`, `IsFeasibleArcSet`, `IsFeasibleArcSet.isLoopless`,
  `IsFeasibleArcSet.not_adj_of_not_adj`, `IsFeasibleArcSet.exists_isParsimoniousExtension`
- `Papers.arxiv_2609_19593.ArcPrefers`, `ArcTied`, `wucfPairContrib`, `wucfObjective`,
  `IsOptimalWUCF`, `arcSetOfRanking`
- `Papers.arxiv_2609_19593.isParsimoniousExtension_arcSetOfRanking`,
  `isFeasibleArcSet_arcSetOfRanking`, `inactiveWeightSum`,
  `loptObjective_eq_wucfObjective_add_inactive`,
  `loptObjective_parsimonious_eq_wucfObjective_add_inactive`,
  `loptObjective_eq_wucfObjective`, `wucfObjective_eq_loptObjective`,
  `isOptimalLOPT_iff_isOptimalWUCF`, `isOptimalLOPT_of_isOptimalWUCF`, `exists_isOptimalWUCF`

## Source correspondence

- `final_KS_v2.tex`, Section 4:
  - Section 4.1, Definition 4 (lines 700–709): `IsUnicycle`, `IsUnicycleFree`,
    `isUnicycleFree_iff_forall_toSCC_eq_adj_symm`.
  - Section 4.1, Definition 5 (, lines 711–715):
    `IsLinearExtension`, `IsParsimoniousExtension`.
  - Section 4.1, Observation 2 (, lines 717–719) & Appendix A
    (, lines 1254–1300):
    `exists_isParsimoniousExtension_iff_isUnicycleFree`.
  - Section 4.1, Figure 4 (, lines 721–789):
    `fig4aDigraph`, `fig4bDigraph`, `fig4cDigraph` and their parsimonious-extension / unicycle
    properties.
  - Section 4.2, Definition 6 (, lines 803–819):
    `addedArcs`, `IsFeasibleArcSet`, `IsFeasibleArcSet.not_adj_of_not_adj`.
  - Section 4.2, Definition 7 (lines 821–850):
    `ArcPrefers`, `ArcTied`, `wucfPairContrib`, `wucfObjective`, `IsOptimalWUCF`.
  - Section 4.2, Lemma 1 (, lines 855–954):
    `arcSetOfRanking`, `isParsimoniousExtension_arcSetOfRanking`,
    `isFeasibleArcSet_arcSetOfRanking`, `loptObjective_eq_wucfObjective`,
    `wucfObjective_eq_loptObjective`, `isOptimalLOPT_iff_isOptimalWUCF`,
    `isOptimalLOPT_of_isOptimalWUCF`, `exists_isOptimalWUCF`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2609_19593

/-! ### 1. Unicycle-free directed graphs (Section 4.1, Definition 4) -/

/-- The reverse list `C.reverse` is a directed cycle in `D` if and only if `C` is a directed cycle
in the converse digraph `D.reverse`. -/
theorem isDirectedCycle_reverse_iff {V : Type*} (D : Digraph V) (C : List V) :
    D.IsDirectedCycle C.reverse ↔ D.reverse.IsDirectedCycle C := by
  constructor
  · rintro ⟨hr, hnd, hchain, hclose⟩
    have hne : C ≠ [] := List.reverse_ne_nil_iff.mp hr
    refine ⟨hne, List.nodup_reverse.mp hnd, List.isChain_reverse.mp hchain, ?_⟩
    rw [List.getLast_reverse, List.head_reverse] at hclose
    exact hclose
  · rintro ⟨hne, hnd, hchain, hclose⟩
    have hr : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    refine ⟨hr, List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr hchain, ?_⟩
    rw [List.getLast_reverse, List.head_reverse]
    exact hclose

/-- A list `C : List V` is a *unicycle* in a directed graph `D` if `C` is a directed cycle in `D`
whose reverse `C.reverse` is not a directed cycle in `D`. -/
def IsUnicycle {V : Type*} (D : Digraph V) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ ¬ D.IsDirectedCycle C.reverse

/-- Definitional unfolding of `IsUnicycle`. -/
lemma isUnicycle_def {V : Type*} (D : Digraph V) (C : List V) :
    IsUnicycle D C = (D.IsDirectedCycle C ∧ ¬ D.IsDirectedCycle C.reverse) := rfl

/-- Characterization of `IsUnicycle` via the converse digraph `D.reverse`. -/
theorem isUnicycle_iff_not_reverse_isDirectedCycle {V : Type*} (D : Digraph V) (C : List V) :
    IsUnicycle D C ↔ D.IsDirectedCycle C ∧ ¬ D.reverse.IsDirectedCycle C := by
  rw [IsUnicycle, isDirectedCycle_reverse_iff]

/-- A directed graph `D` is *unicycle-free* if it contains no unicycle. -/
def IsUnicycleFree {V : Type*} (D : Digraph V) : Prop :=
  ∀ C : List V, ¬ IsUnicycle D C

/-- Definitional unfolding of `IsUnicycleFree`. -/
lemma isUnicycleFree_def {V : Type*} (D : Digraph V) :
    IsUnicycleFree D = ∀ C : List V, ¬ IsUnicycle D C := rfl

private lemma reflTransGen_head_and_getLast_of_isChain {V : Type*} {D : Digraph V} {P : List V}
    (hne : P ≠ []) (hchain : P.IsChain D.Adj) :
    ∀ x ∈ P, ReflTransGen D.Adj (P.head hne) x ∧ ReflTransGen D.Adj x (P.getLast hne) := by
  induction P with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨.refl, .refl⟩
    | cons b t' =>
      rw [List.isChain_cons_cons] at hchain
      rcases hchain with ⟨hab, ht⟩
      have hne' : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hih := ih hne' ht
      intro x hx
      rw [List.head_cons, List.getLast_cons hne']
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact ⟨.refl, .head hab (hih b (List.mem_cons_self ..)).2⟩
      · exact ⟨.head hab (hih x hxt).1, (hih x hxt).2⟩

/-- All vertices on a directed cycle `C` in `D` belong to the same strongly connected component of
`D`. -/
theorem IsDirectedCycle.toSCC_eq {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    D.toSCC x = D.toSCC y := by
  have hreach := reflTransGen_head_and_getLast_of_isChain hC.ne_nil hC.isChain
  have hclose : ReflTransGen D.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil) :=
    .single hC.adj_getLast_head
  have hx_head : D.toSCC x = D.toSCC (C.head hC.ne_nil) :=
    Digraph.toSCC_eq_iff.mpr ⟨(hreach x hx).2.trans hclose, (hreach x hx).1⟩
  have hy_head : D.toSCC y = D.toSCC (C.head hC.ne_nil) :=
    Digraph.toSCC_eq_iff.mpr ⟨(hreach y hy).2.trans hclose, (hreach y hy).1⟩
  exact hx_head.trans hy_head.symm

private lemma exists_isDirectedPathFromTo_of_reflTransGen {V : Type*} {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) :
    ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  induction h with
  | refl =>
    exact ⟨[u], D.isDirectedPath_singleton u, rfl, rfl⟩
  | @tail w z _ hwz ih =>
    rcases ih with ⟨P, hP⟩
    by_cases hz : z ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      refine ⟨P.take (i + 1), hP.1.take (by omega), ?_, ?_⟩
      · rw [List.head?_take, ite_eq_right (by omega), hP.2.1]
      · rw [List.getLast?_take, ite_eq_right (by omega)]
        have hi' : i < P.length := hi
        simp [List.getElem?_eq_getElem hi']
    · have hw : w ∈ P := List.mem_of_getLast? hP.2.2
      have hwz_ne : w ≠ z := fun heq ↦ hz (heq ▸ hw)
      have hQ : D.IsDirectedPathFromTo [w, z] w z := by
        refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
        · simp [hwz_ne]
        · simp [hwz]
      have hdisj : List.Disjoint P [w, z].tail := by
        intro x hxP hxQ
        simp only [List.tail_cons, List.mem_singleton] at hxQ
        exact hz (hxQ ▸ hxP)
      exact ⟨P ++ [z], hP.append_tail hQ hdisj⟩

/-- A directed graph `D` is unicycle-free if and only if for every pair of vertices `x, y` in the
same strongly connected component of `D`, every arc `D.Adj x y` is accompanied by its reverse arc
`D.Adj y x`. -/
theorem isUnicycleFree_iff_forall_toSCC_eq_adj_symm {V : Type*} (D : Digraph V) :
    IsUnicycleFree D ↔ ∀ x y : V, D.toSCC x = D.toSCC y → D.Adj x y → D.Adj y x := by
  constructor
  · intro huf x y hscc hxy
    by_contra hyx
    have hyx_reach : ReflTransGen D.Adj y x := (Digraph.toSCC_eq_iff.mp hscc).2
    obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hyx_reach
    have hhead : P.head hP.1.ne_nil = y := by
      simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1
    have hlast : P.getLast hP.1.ne_nil = x := by
      simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2
    have hC : D.IsDirectedCycle P :=
      ⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, by rw [hlast, hhead]; exact hxy⟩
    have hnot_rev : ¬ D.reverse.IsDirectedCycle P := by
      intro hrev
      have hadj := hrev.adj_getLast_head
      rw [Digraph.reverse_adj, hhead, hlast] at hadj
      exact hyx hadj
    exact huf P ((isUnicycle_iff_not_reverse_isDirectedCycle D P).mpr ⟨hC, hnot_rev⟩)
  · intro hsym C ⟨hC, hnot_rev⟩
    apply hnot_rev
    rw [isDirectedCycle_reverse_iff]
    refine ⟨hC.ne_nil, hC.nodup, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hadj : D.Adj C[i] C[i + 1] := List.isChain_iff_getElem.mp hC.isChain i hi
      have hscc : D.toSCC C[i] = D.toSCC C[i + 1] :=
        IsDirectedCycle.toSCC_eq hC (List.getElem_mem (by omega)) (List.getElem_mem hi)
      exact hsym C[i] C[i + 1] hscc hadj
    · have hscc : D.toSCC (C.getLast hC.ne_nil) = D.toSCC (C.head hC.ne_nil) :=
        IsDirectedCycle.toSCC_eq hC (List.getLast_mem hC.ne_nil) (List.head_mem hC.ne_nil)
      exact hsym _ _ hscc hC.adj_getLast_head

/-! ### 2. Parsimonious extensions (Definition 5, Observation 2, Figure 4, & Appendix A) -/

/-- A ranking with ties $\pi$ is a *linear extension* of a directed graph $D = (V, A)$ if
$\pi(x) \le \pi(y)$ for every arc $(x, y) \in A$. -/
def IsLinearExtension {V : Type*} [Fintype V]
    (D : Digraph V) (π : RankingWithTies V) : Prop :=
  ∀ x y : V, D.Adj x y → π x ≤ π y

/-- Definitional unfolding of `IsLinearExtension`. -/
lemma isLinearExtension_def {V : Type*} [Fintype V]
    (D : Digraph V) (π : RankingWithTies V) :
    IsLinearExtension D π = ∀ x y : V, D.Adj x y → π x ≤ π y := rfl

/-- A linear extension $\pi$ preserves directed reachability: if $x$ reaches $y$ in $D$, then
$\pi(x) \le \pi(y)$. -/
theorem IsLinearExtension.le_of_reflTransGen {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsLinearExtension D π)
    {x y : V} (h : ReflTransGen D.Adj x y) : π x ≤ π y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (hπ _ _ hxy)

/-- Every linear extension $\pi$ of $D$ assigns the same rank $\pi(x) = \pi(y)$ to any two vertices
$x, y$ in the same strongly connected component of $D$. -/
theorem IsLinearExtension.eq_of_toSCC_eq {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsLinearExtension D π)
    {x y : V} (hscc : D.toSCC x = D.toSCC y) : π x = π y := by
  obtain ⟨hxy, hyx⟩ := Digraph.toSCC_eq_iff.mp hscc
  exact Nat.le_antisymm (hπ.le_of_reflTransGen hxy) (hπ.le_of_reflTransGen hyx)

/-- A ranking with ties $\pi$ is a *parsimonious extension* of a directed graph $D = (V, A)$ if
$\pi$ is a linear extension of $D$ and $\pi(x) < \pi(y)$ whenever $(x, y) \in A$ and
$(y, x) \notin A$. -/
def IsParsimoniousExtension {V : Type*} [Fintype V]
    (D : Digraph V) (π : RankingWithTies V) : Prop :=
  IsLinearExtension D π ∧ ∀ x y : V, D.Adj x y → ¬ D.Adj y x → π x < π y

/-- Definitional unfolding of `IsParsimoniousExtension`. -/
lemma isParsimoniousExtension_def {V : Type*} [Fintype V]
    (D : Digraph V) (π : RankingWithTies V) :
    IsParsimoniousExtension D π =
      (IsLinearExtension D π ∧ ∀ x y : V, D.Adj x y → ¬ D.Adj y x → π x < π y) := rfl

/-- Extract `IsLinearExtension D π` from `IsParsimoniousExtension D π`. -/
theorem IsParsimoniousExtension.isLinearExtension {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsParsimoniousExtension D π) :
    IsLinearExtension D π := hπ.1

/-- Under a parsimonious extension $\pi$ of $D$, any pair of vertices in the same strongly connected
component of $D$ is tied ($\pi(x) = \pi(y)$). -/
theorem IsParsimoniousExtension.eq_of_toSCC_eq {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsParsimoniousExtension D π)
    {x y : V} (hscc : D.toSCC x = D.toSCC y) : π x = π y :=
  hπ.1.eq_of_toSCC_eq hscc

/-- Under a parsimonious extension $\pi$ of $D$, if $(x, y) \in A$ and $(y, x) \in A$, then
$\pi(x) = \pi(y)$. -/
theorem IsParsimoniousExtension.eq_of_adj_of_adj {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsParsimoniousExtension D π)
    {x y : V} (hxy : D.Adj x y) (hyx : D.Adj y x) : π x = π y :=
  Nat.le_antisymm (hπ.1 x y hxy) (hπ.1 y x hyx)

/-- Under a parsimonious extension $\pi$ of $D$, if $(x, y) \in A$ and $(y, x) \notin A$, then
$\pi(x) < \pi(y)$. -/
theorem IsParsimoniousExtension.lt_of_adj_of_not_adj {V : Type*} [Fintype V]
    {D : Digraph V} {π : RankingWithTies V} (hπ : IsParsimoniousExtension D π)
    {x y : V} (hxy : D.Adj x y) (hyx : ¬ D.Adj y x) : π x < π y :=
  hπ.2 x y hxy hyx

/-- A directed graph $D$ on a finite vertex set $V$ admits a parsimonious extension if and only if
$D$ is unicycle-free. -/
theorem exists_isParsimoniousExtension_iff_isUnicycleFree {V : Type*} [Fintype V]
    (D : Digraph V) :
    (∃ π : RankingWithTies V, IsParsimoniousExtension D π) ↔ IsUnicycleFree D := by
  rw [isUnicycleFree_iff_forall_toSCC_eq_adj_symm]
  constructor
  · rintro ⟨π, hlin, hpars⟩ x y hscc hxy
    by_contra hyx
    have heq : π x = π y := hlin.eq_of_toSCC_eq hscc
    have hlt : π x < π y := hpars x y hxy hyx
    exact heq.not_lt hlt
  · intro hsym
    classical
    let : Fintype D.SCC := Fintype.ofFinite D.SCC
    obtain ⟨e, he⟩ :=
      (Digraph.isAcyclic_iff_exists_equiv_fin (D := D.condensation)).mp D.isAcyclic_condensation
    let π : RankingWithTies V := RankingWithTies.ofScore fun x ↦ (e (D.toSCC x)).1
    refine ⟨π, fun x y hxy ↦ ?_, fun x y hxy hyx ↦ ?_⟩
    · simp only [π, RankingWithTies.ofScore_le_iff]
      by_cases hscc : D.toSCC x = D.toSCC y
      · rw [hscc]
      · exact (he ⟨hscc, x, y, rfl, rfl, hxy⟩).le
    · simp only [π, RankingWithTies.ofScore_lt_iff]
      have hscc : D.toSCC x ≠ D.toSCC y := fun h ↦ hyx (hsym x y h hxy)
      exact he ⟨hscc, x, y, rfl, rfl, hxy⟩

/-! ### 3. Figure 4 examples -/

/-- Three-vertex directed graph on `Fin 3` ($a = 0, b = 1, c = 2$) with strict arcs
$(a, b), (a, c)$ and opposite arcs $(b, c), (c, b)$. -/
def fig4aDigraph : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 1), (0, 2), (1, 2), (2, 1)}

@[simp]
theorem fig4aDigraph_adj (x y : Fin 3) :
    fig4aDigraph.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  simp [fig4aDigraph, Digraph.ofArcSet_adj, Prod.mk.injEq]

/-- The ranking $a \succ b \sim c$ on `Fin 3`. -/
def fig4aRanking : RankingWithTies (Fin 3) :=
  RankingWithTies.ofScore ![0, 1, 1]

/-- The ranking $a \succ b \sim c$ is a parsimonious extension of `fig4aDigraph`. -/
theorem isParsimoniousExtension_fig4a :
    IsParsimoniousExtension fig4aDigraph fig4aRanking := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · simp only [fig4aRanking, RankingWithTies.ofScore_le_iff, RankingWithTies.ofScore_lt_iff,
      fig4aDigraph_adj]
    fin_cases x <;> fin_cases y <;> decide

/-- The directed graph `fig4aDigraph` is unicycle-free. -/
theorem isUnicycleFree_fig4aDigraph : IsUnicycleFree fig4aDigraph :=
  (exists_isParsimoniousExtension_iff_isUnicycleFree fig4aDigraph).mp
    ⟨fig4aRanking, isParsimoniousExtension_fig4a⟩

/-- Three-vertex directed graph on `Fin 3` ($a = 0, b = 1, c = 2$) with opposite arcs between
all three pairs. -/
def fig4bDigraph : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)}

@[simp]
theorem fig4bDigraph_adj (x y : Fin 3) :
    fig4bDigraph.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨
        (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  simp [fig4bDigraph, Digraph.ofArcSet_adj, Prod.mk.injEq]

/-- The all-tied ranking $a \sim b \sim c$ on `Fin 3`. -/
def fig4bRanking : RankingWithTies (Fin 3) :=
  RankingWithTies.ofScore ![0, 0, 0]

/-- The ranking $a \sim b \sim c$ is a parsimonious extension of `fig4bDigraph`. -/
theorem isParsimoniousExtension_fig4b :
    IsParsimoniousExtension fig4bDigraph fig4bRanking := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · simp only [fig4bRanking, RankingWithTies.ofScore_le_iff, RankingWithTies.ofScore_lt_iff,
      fig4bDigraph_adj]
    fin_cases x <;> fin_cases y <;> decide

/-- The directed graph `fig4bDigraph` is unicycle-free. -/
theorem isUnicycleFree_fig4bDigraph : IsUnicycleFree fig4bDigraph :=
  (exists_isParsimoniousExtension_iff_isUnicycleFree fig4bDigraph).mp
    ⟨fig4bRanking, isParsimoniousExtension_fig4b⟩

/-- Three-vertex directed graph on `Fin 3` ($a = 0, b = 1, c = 2$) with opposite arcs between
$\{a, b\}$ and $\{b, c\}$ and a single directed arc $(a, c)$. -/
def fig4cDigraph : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 1), (1, 0), (0, 2), (1, 2), (2, 1)}

@[simp]
theorem fig4cDigraph_adj (x y : Fin 3) :
    fig4cDigraph.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨
        (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  simp [fig4cDigraph, Digraph.ofArcSet_adj, Prod.mk.injEq]

/-- In `fig4cDigraph`, the cycle $(a, c, b, a)$ (`[0, 2, 1]`) is a unicycle. -/
theorem isUnicycle_fig4cDigraph : IsUnicycle fig4cDigraph [0, 2, 1] := by
  refine ⟨⟨by decide, by decide, by simp [fig4cDigraph_adj], by simp [fig4cDigraph_adj]⟩, ?_⟩
  rintro ⟨_, _, hchain, _⟩
  simp [fig4cDigraph_adj] at hchain

/-- The directed graph `fig4cDigraph` is not unicycle-free. -/
theorem not_isUnicycleFree_fig4cDigraph : ¬ IsUnicycleFree fig4cDigraph :=
  fun h ↦ h [0, 2, 1] isUnicycle_fig4cDigraph

/-- The directed graph `fig4cDigraph` admits no parsimonious extension. -/
theorem not_exists_isParsimoniousExtension_fig4cDigraph :
    ¬ ∃ π : RankingWithTies (Fin 3), IsParsimoniousExtension fig4cDigraph π := by
  rw [exists_isParsimoniousExtension_iff_isUnicycleFree]
  exact not_isUnicycleFree_fig4cDigraph

/-! ### 4. Feasible arc sets, `WUCF`, and Lemma 1 (Section 4.2) -/

/-- The digraph $\mathrm{add}(F) = F \setminus A$ of arcs added to obtain $F$ from $G = (V, A)$. -/
def addedArcs {V : Type*} (G F : Digraph V) : Digraph V := F \ G

/-- Definitional unfolding of `addedArcs`. -/
lemma addedArcs_def {V : Type*} (G F : Digraph V) : addedArcs G F = F \ G := rfl

/-- An arc $(x, y)$ belongs to `addedArcs G F` if and only if $(x, y) \in F$ and $(x, y) \notin G$.
-/
@[simp, grind =]
theorem addedArcs_adj {V : Type*} (G F : Digraph V) (x y : V) :
    (addedArcs G F).Adj x y ↔ F.Adj x y ∧ ¬ G.Adj x y := .rfl

/-- An arc set $F$ (represented as a `Digraph V`) is *feasible* for $G = (V, A)$ if:
- $(V, F)$ is unicycle-free (`unicycleFree`),
- for every $(x, y) \in \mathrm{add}(F)$, $(y, x) \in A$ (`add_reverse_mem`), and
- for every pair of distinct vertices $x \neq y$, if $(x, y) \in A$ or $(y, x) \in A$, then
  $(x, y) \in F$ or $(y, x) \in F$ (`total_on_support`). -/
structure IsFeasibleArcSet {V : Type*} (G F : Digraph V) : Prop where
  /-- $(V, F)$ is unicycle-free. -/
  unicycleFree : IsUnicycleFree F
  /-- Every added arc $(x, y) \in F \setminus A$ has its reverse $(y, x)$ in $A$. -/
  add_reverse_mem : ∀ ⦃x y : V⦄, (addedArcs G F).Adj x y → G.Adj y x
  /-- Every pair of distinct vertices joined in $G$ is joined in at least one direction in $F$. -/
  total_on_support : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ∨ G.Adj y x) → (F.Adj x y ∨ F.Adj y x)

/-- Every arc $(x, y) \in F$ of a feasible arc set satisfies $(x, y) \in A$ or $(y, x) \in A$. -/
theorem IsFeasibleArcSet.adj_or_adj_of_adj {V : Type*} {G F : Digraph V}
    (hF : IsFeasibleArcSet G F) {x y : V} (h : F.Adj x y) :
    G.Adj x y ∨ G.Adj y x := by
  by_cases hG : G.Adj x y
  · exact .inl hG
  · exact .inr (hF.add_reverse_mem ⟨h, hG⟩)

/-- If $G$ is loopless, then every feasible arc set $F$ for $G$ is loopless. -/
theorem IsFeasibleArcSet.isLoopless {V : Type*} {G F : Digraph V}
    (hF : IsFeasibleArcSet G F) (hG : G.IsLoopless) : F.IsLoopless := by
  intro x hx
  rcases hF.adj_or_adj_of_adj hx with h | h <;> exact hG x h

/-- If neither $(x, y)$ nor $(y, x)$ belongs to $G$, then neither $(x, y)$ nor $(y, x)$ belongs to
any feasible arc set $F$. -/
theorem IsFeasibleArcSet.not_adj_of_not_adj {V : Type*} {G F : Digraph V}
    (hF : IsFeasibleArcSet G F) {x y : V} (hxy : ¬ G.Adj x y) (hyx : ¬ G.Adj y x) :
    ¬ F.Adj x y ∧ ¬ F.Adj y x :=
  ⟨fun h ↦ hyx (hF.add_reverse_mem ⟨h, hxy⟩), fun h ↦ hxy (hF.add_reverse_mem ⟨h, hyx⟩)⟩

/-- Every feasible arc set $F$ on a finite vertex set admits a parsimonious extension. -/
theorem IsFeasibleArcSet.exists_isParsimoniousExtension {V : Type*} [Fintype V]
    {G F : Digraph V} (hF : IsFeasibleArcSet G F) :
    ∃ π : RankingWithTies V, IsParsimoniousExtension F π :=
  (exists_isParsimoniousExtension_iff_isUnicycleFree F).mpr hF.unicycleFree

/-- Strict arc preference $x \succ_F y$, meaning $(x, y) \in F$ and $(y, x) \notin F$. -/
def ArcPrefers {V : Type*} (F : Digraph V) (x y : V) : Prop :=
  F.Adj x y ∧ ¬ F.Adj y x

/-- Arc tie $x \sim_F y$, meaning $(x, y) \in F$ and $(y, x) \in F$. -/
def ArcTied {V : Type*} (F : Digraph V) (x y : V) : Prop :=
  F.Adj x y ∧ F.Adj y x

lemma arcPrefers_def {V : Type*} (F : Digraph V) (x y : V) :
    ArcPrefers F x y = (F.Adj x y ∧ ¬ F.Adj y x) := rfl

lemma arcTied_def {V : Type*} (F : Digraph V) (x y : V) :
    ArcTied F x y = (F.Adj x y ∧ F.Adj y x) := rfl

@[simp, grind =]
theorem arcPrefers_iff {V : Type*} {F : Digraph V} {x y : V} :
    ArcPrefers F x y ↔ F.Adj x y ∧ ¬ F.Adj y x := .rfl

@[simp, grind =]
theorem arcTied_iff {V : Type*} {F : Digraph V} {x y : V} :
    ArcTied F x y ↔ F.Adj x y ∧ F.Adj y x := .rfl

theorem arcTied_symm {V : Type*} {F : Digraph V} {x y : V} (h : ArcTied F x y) :
    ArcTied F y x := ⟨h.2, h.1⟩

theorem arcTied_comm {V : Type*} (F : Digraph V) (x y : V) :
    ArcTied F x y ↔ ArcTied F y x := and_comm

/-- The contribution of an unordered candidate pair $\{x, y\}$ to the $\texttt{WUCF}$ objective
$g_W(F)$:
$$w^\succ_{xy} \mathbf{1}[x \succ_F y] + w^\succ_{yx} \mathbf{1}[y \succ_F x] +
w^\sim_{xy} \mathbf{1}[x \sim_F y].$$ -/
noncomputable def wucfPairContrib {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) (x y : V) : ℝ := by
  classical
  exact
    (if ArcPrefers F x y then W.wStrict x y else 0) +
      (if ArcPrefers F y x then W.wStrict y x else 0) +
      (if ArcTied F x y then W.wTie x y else 0)

theorem wucfPairContrib_symm {V : Type*}
    (W : LOPTWeights V) (F : Digraph V) (x y : V) :
    wucfPairContrib W F x y = wucfPairContrib W F y x := by
  classical
  simp only [wucfPairContrib, W.wTie_symm x y, arcTied_comm F x y]
  ring

theorem wucfPairContrib_of_arcPrefers {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} {x y : V} (h : ArcPrefers F x y) :
    wucfPairContrib W F x y = W.wStrict x y := by
  classical
  simp [wucfPairContrib, h.1, h.2]

theorem wucfPairContrib_of_arcPrefers_rev {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} {x y : V} (h : ArcPrefers F y x) :
    wucfPairContrib W F x y = W.wStrict y x := by
  rw [wucfPairContrib_symm]
  exact wucfPairContrib_of_arcPrefers W h

theorem wucfPairContrib_of_arcTied {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} {x y : V} (h : ArcTied F x y) :
    wucfPairContrib W F x y = W.wTie x y := by
  classical
  simp [wucfPairContrib, h.1, h.2]

theorem wucfPairContrib_of_not_adj {V : Type*}
    (W : LOPTWeights V) {F : Digraph V} {x y : V} (hxy : ¬ F.Adj x y) (hyx : ¬ F.Adj y x) :
    wucfPairContrib W F x y = 0 := by
  classical
  simp [wucfPairContrib, hxy, hyx]

/-- The objective function
$$g_W(F) = \sum_{\{x, y\} \in \mathcal{U}}
(w^\succ_{xy} \mathbf{1}[x \succ_F y] + w^\succ_{yx} \mathbf{1}[y \succ_F x] +
w^\sim_{xy} \mathbf{1}[x \sim_F y])$$
of the weighted unicycle-free graph problem $\texttt{WUCF}(G, W)$. -/
noncomputable def wucfObjective {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (F : Digraph V) : ℝ :=
  ∑ e ∈ unorderedPairs V,
    Sym2.lift ⟨wucfPairContrib W F, wucfPairContrib_symm W F⟩ e

/-- Definitional unfolding of `wucfObjective`. -/
lemma wucfObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (F : Digraph V) :
    wucfObjective W F =
      ∑ e ∈ unorderedPairs V,
        Sym2.lift ⟨wucfPairContrib W F, wucfPairContrib_symm W F⟩ e := rfl

/-- An arc set $F$ is optimal for $\texttt{WUCF}(G, W)$ if $F$ is feasible for $G$ and maximizes
$g_W(F)$ over all feasible arc sets for $G$. -/
def IsOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (W : LOPTWeights V) (F : Digraph V) : Prop :=
  IsFeasibleArcSet G F ∧
    ∀ F' : Digraph V, IsFeasibleArcSet G F' → wucfObjective W F' ≤ wucfObjective W F

/-- Definitional unfolding of `IsOptimalWUCF`. -/
lemma isOptimalWUCF_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (W : LOPTWeights V) (F : Digraph V) :
    IsOptimalWUCF G W F =
      (IsFeasibleArcSet G F ∧
        ∀ F' : Digraph V, IsFeasibleArcSet G F' → wucfObjective W F' ≤ wucfObjective W F) := rfl

/-- The arc set $F_\pi$ associated with a ranking with ties $\pi$ and weights $W$:
$$F_\pi = \{(x, y) : x \neq y,\ \pi(x) \le \pi(y),\ (x, y) \in B_W \text{ or } (y, x) \in B_W\}.$$
-/
def arcSetOfRanking {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) : Digraph V where
  Adj x y :=
    x ≠ y ∧ π x ≤ π y ∧
      ((extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x)

/-- Definitional unfolding of `arcSetOfRanking` adjacency. -/
@[simp, grind =]
theorem arcSetOfRanking_adj {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) (x y : V) :
    (arcSetOfRanking W π).Adj x y ↔
      x ≠ y ∧ π x ≤ π y ∧
        ((extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x) := .rfl

/-- Every ranking with ties $\pi$ is a parsimonious extension of its associated arc set $F_\pi$. -/
theorem isParsimoniousExtension_arcSetOfRanking {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    IsParsimoniousExtension (arcSetOfRanking W π) π := by
  refine ⟨fun x y hxy ↦ hxy.2.1, fun x y hxy hyx ↦ ?_⟩
  rcases hxy with ⟨hne, hle, hB⟩
  refine lt_of_le_of_ne hle fun heq ↦ hyx ⟨hne.symm, heq.symm.le, hB.symm⟩

/-- For every ranking with ties $\pi$, the associated arc set $F_\pi$ is unicycle-free. -/
theorem isUnicycleFree_arcSetOfRanking {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    IsUnicycleFree (arcSetOfRanking W π) :=
  (exists_isParsimoniousExtension_iff_isUnicycleFree (arcSetOfRanking W π)).mp
    ⟨π, isParsimoniousExtension_arcSetOfRanking W π⟩

/-- For every ranking with ties $\pi$, the arc set $F_\pi$ is feasible for the extended majority
graph $H_W$. -/
theorem isFeasibleArcSet_arcSetOfRanking {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    IsFeasibleArcSet (extendedMajorityGraph W) (arcSetOfRanking W π) where
  unicycleFree := isUnicycleFree_arcSetOfRanking W π
  add_reverse_mem x y h := h.1.2.2.resolve_left h.2
  total_on_support x y hne hB := by
    rcases Nat.le_total (π x) (π y) with hle | hle
    · exact .inl ⟨hne, hle, hB⟩
    · exact .inr ⟨hne.symm, hle, hB.symm⟩

/-- The constant contribution to `loptObjective W` from unordered pairs $\{x, y\} \in \mathcal{U}$
having neither $(x, y)$ nor $(y, x)$ in $B_W$ (for which all three weights
$w^\succ_{xy} = w^\succ_{yx} = w^\sim_{xy}$ coincide, and vanish whenever $W$ is normalized). -/
noncomputable def inactiveWeightSum {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) : ℝ := by
  classical
  exact
    ∑ e ∈ unorderedPairs V,
      Sym2.lift
        ⟨fun x y ↦
          if ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x then
            W.wTie x y
          else 0,
          fun x y ↦ by simp only [and_comm, W.wTie_symm x y]⟩ e

/-- When $W$ is normalized, `inactiveWeightSum W = 0`. -/
theorem inactiveWeightSum_eq_zero_of_isNormalized {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (hW : W.IsNormalized) :
    inactiveWeightSum W = 0 := by
  classical
  unfold inactiveWeightSum
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := mk_mem_unorderedPairs.mp he
    change (if ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x then
        W.wTie x y else 0) = 0
    split_ifs with hnot
    · exact (weights_eq_zero_of_not_adj_of_isNormalized hW hxy hnot.1 hnot.2).2.2
    · rfl

private lemma loptPairContrib_eq_wucfPairContrib_arcSetOfRanking_add {V : Type*} [Fintype V]
    (W : LOPTWeights V) (π : RankingWithTies V) {x y : V} (hxy : x ≠ y) :
    loptPairContrib W π x y =
      wucfPairContrib W (arcSetOfRanking W π) x y +
        by
          classical
          exact if ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x then
            W.wTie x y
          else 0 := by
  classical
  by_cases hB : (extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x
  · have hnot : ¬ (¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x) := by
      tauto
    rw [ite_eq_right hnot, add_zero]
    rcases π.prefers_or_tied_or_prefers x y with h | h | h
    · have hpref : ArcPrefers (arcSetOfRanking W π) x y :=
        ⟨⟨hxy, h.le, hB⟩, fun hyx ↦ h.not_ge hyx.2.1⟩
      rw [loptPairContrib_of_prefers W h, wucfPairContrib_of_arcPrefers W hpref]
    · have htied : ArcTied (arcSetOfRanking W π) x y :=
        ⟨⟨hxy, h.le, hB⟩, ⟨hxy.symm, h.symm.le, hB.symm⟩⟩
      rw [loptPairContrib_of_tied W h, wucfPairContrib_of_arcTied W htied]
    · have hpref : ArcPrefers (arcSetOfRanking W π) y x :=
        ⟨⟨hxy.symm, h.le, hB.symm⟩, fun hxy' ↦ h.not_ge hxy'.2.1⟩
      rw [loptPairContrib_of_prefers_rev W h, wucfPairContrib_of_arcPrefers_rev W hpref]
  · have hnot : ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x :=
      not_or.mp hB
    rw [ite_eq_left hnot]
    have hnoF : ¬ (arcSetOfRanking W π).Adj x y ∧ ¬ (arcSetOfRanking W π).Adj y x :=
      ⟨fun h ↦ hB h.2.2, fun h ↦ hB h.2.2.symm⟩
    rw [wucfPairContrib_of_not_adj W hnoF.1 hnoF.2, zero_add]
    obtain ⟨h1, h2⟩ := (not_adj_and_not_adj_iff W hxy).mp hnot
    rcases π.prefers_or_tied_or_prefers x y with h | h | h
    · rw [loptPairContrib_of_prefers W h, h1, h2]
    · rw [loptPairContrib_of_tied W h]
    · rw [loptPairContrib_of_prefers_rev W h, h2]

private lemma loptPairContrib_parsimonious_eq_wucfPairContrib_add {V : Type*} [Fintype V]
    (W : LOPTWeights V) {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    {π_F : RankingWithTies V} (hπ : IsParsimoniousExtension F π_F) {x y : V} (hxy : x ≠ y) :
    loptPairContrib W π_F x y =
      wucfPairContrib W F x y +
        by
          classical
          exact if ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x then
            W.wTie x y
          else 0 := by
  classical
  by_cases hB : (extendedMajorityGraph W).Adj x y ∨ (extendedMajorityGraph W).Adj y x
  · have hnot : ¬ (¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x) := by
      tauto
    rw [ite_eq_right hnot, add_zero]
    have htot : F.Adj x y ∨ F.Adj y x := hF.total_on_support hxy hB
    by_cases hFxy : F.Adj x y
    · by_cases hFyx : F.Adj y x
      · have htied : π_F.Tied x y := hπ.eq_of_adj_of_adj hFxy hFyx
        rw [loptPairContrib_of_tied W htied, wucfPairContrib_of_arcTied W ⟨hFxy, hFyx⟩]
      · have hpref : π_F.Prefers x y := hπ.lt_of_adj_of_not_adj hFxy hFyx
        rw [loptPairContrib_of_prefers W hpref, wucfPairContrib_of_arcPrefers W ⟨hFxy, hFyx⟩]
    · have hFyx : F.Adj y x := htot.resolve_left hFxy
      have hpref : π_F.Prefers y x := hπ.lt_of_adj_of_not_adj hFyx hFxy
      rw [loptPairContrib_of_prefers_rev W hpref,
        wucfPairContrib_of_arcPrefers_rev W ⟨hFyx, hFxy⟩]
  · have hnot : ¬ (extendedMajorityGraph W).Adj x y ∧ ¬ (extendedMajorityGraph W).Adj y x :=
      not_or.mp hB
    rw [ite_eq_left hnot]
    have hnoF := hF.not_adj_of_not_adj hnot.1 hnot.2
    rw [wucfPairContrib_of_not_adj W hnoF.1 hnoF.2, zero_add]
    obtain ⟨h1, h2⟩ := (not_adj_and_not_adj_iff W hxy).mp hnot
    rcases π_F.prefers_or_tied_or_prefers x y with h | h | h
    · rw [loptPairContrib_of_prefers W h, h1, h2]
    · rw [loptPairContrib_of_tied W h]
    · rw [loptPairContrib_of_prefers_rev W h, h2]

/-- For arbitrary weights $W$ and every ranking with ties $\pi$,
$f^{\texttt{LOPT}}_W(\pi) = g_W(F_\pi) + \mathrm{inactiveWeightSum}(W)$. -/
theorem loptObjective_eq_wucfObjective_add_inactive {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    loptObjective W π = wucfObjective W (arcSetOfRanking W π) + inactiveWeightSum W := by
  classical
  rw [loptObjective_def, wucfObjective_def]
  unfold inactiveWeightSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    exact loptPairContrib_eq_wucfPairContrib_arcSetOfRanking_add W π (mk_mem_unorderedPairs.mp he)

/-- For arbitrary weights $W$, every feasible arc set $F$ for $H_W$, and every parsimonious
extension $\pi_F$ of $F$,
$f^{\texttt{LOPT}}_W(\pi_F) = g_W(F) + \mathrm{inactiveWeightSum}(W)$. -/
theorem loptObjective_parsimonious_eq_wucfObjective_add_inactive
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) {F : Digraph V} (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    {π_F : RankingWithTies V} (hπ : IsParsimoniousExtension F π_F) :
    loptObjective W π_F = wucfObjective W F + inactiveWeightSum W := by
  classical
  rw [loptObjective_def, wucfObjective_def]
  unfold inactiveWeightSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    exact loptPairContrib_parsimonious_eq_wucfPairContrib_add W hF hπ (mk_mem_unorderedPairs.mp he)

/-- For a normalized instance $W$ and every ranking with ties $\pi$,
$f^{\texttt{LOPT}}_W(\pi) = g_W(F_\pi)$. -/
theorem loptObjective_eq_wucfObjective {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (hW : W.IsNormalized) (π : RankingWithTies V) :
    loptObjective W π = wucfObjective W (arcSetOfRanking W π) := by
  rw [loptObjective_eq_wucfObjective_add_inactive,
    inactiveWeightSum_eq_zero_of_isNormalized hW, add_zero]

/-- For a normalized instance $W$, every feasible arc set $F$ for $H_W$, and every parsimonious
extension $\pi_F$ of $F$, $g_W(F) = f^{\texttt{LOPT}}_W(\pi_F)$. -/
theorem wucfObjective_eq_loptObjective {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} (hW : W.IsNormalized) {F : Digraph V}
    (hF : IsFeasibleArcSet (extendedMajorityGraph W) F)
    {π_F : RankingWithTies V} (hπ : IsParsimoniousExtension F π_F) :
    wucfObjective W F = loptObjective W π_F := by
  rw [loptObjective_parsimonious_eq_wucfObjective_add_inactive W hF hπ,
    inactiveWeightSum_eq_zero_of_isNormalized hW, add_zero]

/-- A ranking with ties $\pi$ is optimal for $\texttt{LOPT}(W)$ if and only if $F_\pi$ is optimal
for $\texttt{WUCF}(H_W, W)$. -/
theorem isOptimalLOPT_iff_isOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) (π : RankingWithTies V) :
    IsOptimalLOPT W π ↔ IsOptimalWUCF (extendedMajorityGraph W) W (arcSetOfRanking W π) := by
  constructor
  · intro hopt
    refine ⟨isFeasibleArcSet_arcSetOfRanking W π, fun F' hF' ↦ ?_⟩
    obtain ⟨π_F', hπ_F'⟩ := hF'.exists_isParsimoniousExtension
    have hle := hopt π_F'
    rw [loptObjective_parsimonious_eq_wucfObjective_add_inactive W hF' hπ_F',
      loptObjective_eq_wucfObjective_add_inactive W π] at hle
    linarith
  · rintro ⟨_, hmax⟩ σ
    have hle := hmax (arcSetOfRanking W σ) (isFeasibleArcSet_arcSetOfRanking W σ)
    rw [loptObjective_eq_wucfObjective_add_inactive W σ,
      loptObjective_eq_wucfObjective_add_inactive W π]
    linarith

/-- If $F$ is optimal for $\texttt{WUCF}(H_W, W)$, then every parsimonious extension $\pi_F$ of $F$
is optimal for $\texttt{LOPT}(W)$. -/
theorem isOptimalLOPT_of_isOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    {W : LOPTWeights V} {F : Digraph V} (hF : IsOptimalWUCF (extendedMajorityGraph W) W F)
    {π_F : RankingWithTies V} (hπ : IsParsimoniousExtension F π_F) :
    IsOptimalLOPT W π_F := by
  intro σ
  have hle := hF.2 (arcSetOfRanking W σ) (isFeasibleArcSet_arcSetOfRanking W σ)
  rw [loptObjective_eq_wucfObjective_add_inactive W σ,
    loptObjective_parsimonious_eq_wucfObjective_add_inactive W hF.1 hπ]
  linarith

/-- Every instance $\texttt{WUCF}(H_W, W)$ admits at least one optimal feasible arc set. -/
theorem exists_isOptimalWUCF {V : Type*} [Fintype V] [DecidableEq V]
    (W : LOPTWeights V) :
    ∃ F : Digraph V, IsOptimalWUCF (extendedMajorityGraph W) W F := by
  obtain ⟨π, hπ⟩ := exists_isOptimalLOPT W
  exact ⟨arcSetOfRanking W π, (isOptimalLOPT_iff_isOptimalWUCF W π).mp hπ⟩

end Papers.arxiv_2609_19593
