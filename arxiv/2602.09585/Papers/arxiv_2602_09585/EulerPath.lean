module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Euler Paths on Higher-Order Line Graphs and Characterization of `EG_0`

This module formalizes the structural characterization of graphs `G` for which `L(G)` has no Euler
path while `L^2(G)` has an Euler path, and the resulting characterization of `EG_0` as the unique
connected graph `H` for which `L^2(H)` has no Euler path while `L^3(H)` has an Euler path,
from Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Euler path & critical edge lemmas**: `proposition_hasEulerPath_iff_two_odd`,
  `observation_odd_degree_lineGraph_iff_critical`, `observation_criticalEdge_lineGraph_iff`,
  `observation_critical_and_nonCritical_adj`, `lemma_always_critical`, `lemma_claw_critical`,
  `observation_four_oddVertices_of_not_hasEulerPath_lineGraph`.
- **Two-critical-edge case analysis**: `lemma_share_odd`, `lemma_share_even`,
  `lemma_matching_edges`.
- **Main classification theorem**: `theorem_euler_eg0`.

## Source correspondence

- `Euler_trail.tex`: `prop:two-odd`, `obs:odd-critical`, `obs:critical-and-non-critical`,
  `lemma:always-critical`, `lem:claw-critical`, `obs:4-ov`, `lem:share-odd`, `lem:share-even`,
  `lem:matching-edges`, `thm:euler-EG1`.

## Formalization Notes

None in this module; the boundary subcases in `lem:share-odd` and `lem:matching-edges` where an
auxiliary neighbor could coincide with a hub vertex are resolved explicitly via
`lemma_always_critical`.
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

section EulerPathTools

universe u v

variable {V : Type u}

private lemma odd_add_sub_two_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odd (a + b - 2) ↔ (Odd a ↔ Even b) := by
  rw [← Nat.odd_add, show a + b = (a + b - 2) + 2 by omega]; simp [Nat.odd_add]

private lemma one_le_deg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 1 ≤ G.degree u := by
  classical rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, by simp [h]⟩

private lemma degree_lineGraph_edge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    G.lineGraph.degree ⟨s(u, v), hadj⟩ = G.degree u + G.degree v - 2 := by
  classical
  let eu : {w : V // w ∈ G.neighborFinset u \ {v}} → G.edgeSet := fun w ↦
    ⟨s(u, w.1), (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w.2).1⟩
  let ev : {w : V // w ∈ G.neighborFinset v \ {u}} → G.edgeSet := fun w ↦
    ⟨s(v, w.1), (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w.2).1⟩
  let f := Sum.elim eu ev
  have hneq_u : ∀ w, eu w ≠ ⟨s(u, v), hadj⟩ := fun w h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w.2).2 h2
    · exact ((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w.2).1).ne h2.symm
  have hneq_v : ∀ w, ev w ≠ ⟨s(u, v), hadj⟩ := fun w h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hadj.ne h1.symm
    · exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w.2).2 h2
  have hinj : Function.Injective f := by
    rintro (w₁ | w₁) (w₂ | w₂) hab <;>
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg Sum.inl (Subtype.ext h2)
    · exact (((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w₁.2).1).ne h2.symm).elim
    · exact (hadj.ne h1).elim
    · exact (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w₁.2).2 h2).elim
    · exact (hadj.ne h1.symm).elim
    · exact (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp w₂.2).2 h1.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h2)
    · exact (((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp w₁.2).1).ne h2.symm).elim
  have hmem : ∀ s, f s ∈ G.lineGraph.neighborFinset ⟨s(u, v), hadj⟩ := by
    rintro (w | w) <;> rw [mem_neighborFinset, lineGraph_adj_iff_exists]
    · exact ⟨(hneq_u w).symm, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w.1⟩
    · exact ⟨(hneq_v w).symm, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v w.1⟩
  have hsurj : ∀ e ∈ G.lineGraph.neighborFinset ⟨s(u, v), hadj⟩, e ∈ Set.range f := by
    rintro ⟨e₀, he₀⟩ he
    obtain ⟨hne, z, hzuv, hze⟩ := lineGraph_adj_iff_exists.mp ((mem_neighborFinset _ _ _).mp he)
    induction e₀ using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he₀
      rcases Sym2.mem_iff.mp hzuv with rfl | rfl <;> rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact ⟨Sum.inl ⟨b, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he₀,
          Finset.notMem_singleton.mpr fun h ↦ hne (Subtype.ext (by simp [h]))⟩⟩, rfl⟩
      · exact ⟨Sum.inl ⟨a, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he₀.symm,
          Finset.notMem_singleton.mpr fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap]))⟩⟩,
          Subtype.ext Sym2.eq_swap⟩
      · exact ⟨Sum.inr ⟨b, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he₀,
          Finset.notMem_singleton.mpr fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap]))⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨a, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr he₀.symm,
          Finset.notMem_singleton.mpr fun h ↦ hne (Subtype.ext (by simp [h]))⟩⟩,
          Subtype.ext Sym2.eq_swap⟩
  have hcard : (G.lineGraph.neighborFinset ⟨s(u, v), hadj⟩).card =
      Fintype.card ({w : V // w ∈ G.neighborFinset u \ {v}} ⊕
        {w : V // w ∈ G.neighborFinset v \ {u}}) :=
    (Finset.card_bij (fun s _ ↦ f s) (fun s _ ↦ hmem s) (fun _ _ _ _ h ↦ hinj h)
      fun e he ↦ by obtain ⟨s, rfl⟩ := hsurj e he; exact ⟨s, Finset.mem_univ s, rfl⟩).symm
  rw [← card_neighborFinset_eq_degree, hcard, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj)),
    Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj.symm)),
    Finset.card_singleton, Finset.card_singleton,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have := one_le_deg hadj; have := one_le_deg hadj.symm; omega

private lemma lineGraph_adj_of_common_vertex {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    G.lineGraph.Adj ⟨s(u, v), huv⟩ ⟨s(u, w), huw⟩ :=
  lineGraph_adj_iff_exists.mpr ⟨fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
    (fun h' ↦ hvw h'.2) fun h' ↦ huv.ne h'.2.symm, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩

/-- **Euler path characterization** (`prop:two-odd`): a finite connected graph has an Euler path
if and only if it has exactly two odd-degree vertices. -/
theorem proposition_hasEulerPath_iff_two_odd [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    HasEulerPath G ↔ (oddVertices G).card = 2 := by
  rw [hasEulerPath_iff_card_oddVertices_eq_two]; exact and_iff_right hconn

/-- **Odd-degree vertices of `L(G)`** (`obs:odd-critical`, Part 1): a vertex `e` of `L(G)` has odd
degree if and only if `e` is a critical edge of `G`. -/
theorem observation_odd_degree_lineGraph_iff_critical [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G.edgeSet) :
    e ∈ oddVertices G.lineGraph ↔ IsCriticalEdge G e.1 := by
  rw [mem_oddVertices_iff]
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he₀
    rw [degree_lineGraph_edge G he₀, isCriticalEdge_mk_iff, and_iff_right he₀]
    exact odd_add_sub_two_iff (one_le_deg he₀) (one_le_deg he₀.symm)

/-- **Critical edges of `L(G)`** (`obs:odd-critical`, Part 2): an edge `e₁ e₂` of `L(G)` is
critical if and only if `e₁` and `e₂` are adjacent in `L(G)` and one is critical in `G` while the
other is non-critical in `G`. -/
theorem observation_criticalEdge_lineGraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e₁ e₂ : G.edgeSet) :
    IsCriticalEdge G.lineGraph s(e₁, e₂) ↔
      G.lineGraph.Adj e₁ e₂ ∧ (IsCriticalEdge G e₁.1 ↔ IsNonCriticalEdge G e₂.1) := by
  rw [isCriticalEdge_mk_iff]
  refine and_congr_right fun _ ↦ ?_
  have h1 : Odd (G.lineGraph.degree e₁) ↔ IsCriticalEdge G e₁.1 := by
    simpa [mem_oddVertices_iff] using observation_odd_degree_lineGraph_iff_critical e₁
  have h2' : Odd (G.lineGraph.degree e₂) ↔ IsCriticalEdge G e₂.1 := by
    simpa [mem_oddVertices_iff] using observation_odd_degree_lineGraph_iff_critical e₂
  rw [h1, isNonCriticalEdge_def, and_iff_right e₂.2]
  simp only [← Nat.not_even_iff_odd] at h2'; tauto

/-- **Critical and non-critical adjacent edges** (`obs:critical-and-non-critical`): if `u v` is a
critical edge and `u w` is a non-critical edge incident on `u`, then `v ≠ w` and the edge between
them in `L(G)` is critical. -/
theorem observation_critical_and_nonCritical_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w)
    (hcrit : IsCriticalEdge G s(u, v)) (hnoncrit : IsNonCriticalEdge G s(u, w)) :
    v ≠ w ∧ IsCriticalEdge G.lineGraph s(⟨s(u, v), huv⟩, ⟨s(u, w), huw⟩) := by
  have hvw : v ≠ w := fun h ↦ hnoncrit.2 (h ▸ hcrit)
  refine ⟨hvw, (observation_criticalEdge_lineGraph_iff _ _).mpr
    ⟨lineGraph_adj_of_common_vertex huv huw hvw, by simp only [hcrit, hnoncrit]⟩⟩

/-- **Always-critical incident edge** (`lemma:always-critical`): if `v` is incident to a critical
edge `v v_c`, a non-critical edge `v v_{nc}`, and a third distinct edge `v u`, then `v u` is
incident to a critical edge in `L(G)`. -/
theorem lemma_always_critical [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v vc vnc u : V}
    (hvc : G.Adj v vc) (hvnc : G.Adj v vnc) (hu : G.Adj v u)
    (hcrit : IsCriticalEdge G s(v, vc)) (hnoncrit : IsNonCriticalEdge G s(v, vnc))
    (huc : u ≠ vc) (hunc : u ≠ vnc) :
    ∃ y : G.edgeSet, IsCriticalEdge G.lineGraph s(⟨s(v, u), hu⟩, y) := by
  by_cases hucrit : IsCriticalEdge G s(v, u)
  · exact ⟨⟨s(v, vnc), hvnc⟩, (observation_criticalEdge_lineGraph_iff _ _).mpr
      ⟨lineGraph_adj_of_common_vertex hu hvnc hunc, by simp [hucrit, hnoncrit]⟩⟩
  · refine ⟨⟨s(v, vc), hvc⟩, ?_⟩
    rw [Sym2.eq_swap]
    exact (observation_criticalEdge_lineGraph_iff _ _).mpr
      ⟨lineGraph_adj_of_common_vertex hvc hu huc.symm,
        by simp [hcrit, show IsNonCriticalEdge G s(v, u) from ⟨hu, hucrit⟩]⟩

private lemma exists_critical_edge_of_triangle_critical_leg [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b) (hcrit : IsCriticalEdge G s(v, a)) :
    ∃ y : G.edgeSet, IsCriticalEdge G.lineGraph s(⟨s(a, b), hab⟩, y) := by
  have hpva := (isCriticalEdge_mk_iff.mp hcrit).2
  by_cases hcab : IsCriticalEdge G s(a, b)
  · have hpab := (isCriticalEdge_mk_iff.mp hcab).2
    have hnc : IsNonCriticalEdge G s(b, v) := isNonCriticalEdge_mk_iff.mpr
      ⟨hvb.symm, by simp only [← Nat.not_even_iff_odd] at hpva hpab ⊢; tauto⟩
    have hcba : IsCriticalEdge G s(b, a) := by rw [Sym2.eq_swap]; exact hcab
    have hswap : (⟨s(a, b), hab⟩ : G.edgeSet) = ⟨s(b, a), hab.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [hswap]
    exact ⟨⟨s(b, v), hvb.symm⟩,
      (observation_critical_and_nonCritical_adj hab.symm hvb.symm hcba hnc).2⟩
  · have hcav : IsCriticalEdge G s(a, v) := by rw [Sym2.eq_swap]; exact hcrit
    refine ⟨⟨s(a, v), hva.symm⟩, ?_⟩
    rw [Sym2.eq_swap]
    exact (observation_critical_and_nonCritical_adj hva.symm hab hcav ⟨hab, hcab⟩).2

/-- **Claw-critical lemma** (`lem:claw-critical`): if `v` has three pairwise distinct neighbors
`u₁, u₂, u₃` with `v u₁` and `v u₂` critical and an edge `e` of `G` connects two of
`{u₁, u₂, u₃}`, then `e` is incident to a critical edge in `L(G)`. -/
theorem lemma_claw_critical [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ : V}
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hvu₃ : G.Adj v u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hcrit₁ : IsCriticalEdge G s(v, u₁)) (hcrit₂ : IsCriticalEdge G s(v, u₂))
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hend : ∀ z ∈ e, z = u₁ ∨ z = u₂ ∨ z = u₃) :
    ∃ y : G.edgeSet, IsCriticalEdge G.lineGraph s(⟨e, he⟩, y) := by
  induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he
    have ha := hend a (Sym2.mem_mk_left a b); have hb := hend b (Sym2.mem_mk_right a b)
    have hleg : ∀ z, z = u₁ ∨ z = u₂ ∨ z = u₃ → G.Adj v z := by
      rintro z (rfl | rfl | rfl) <;> assumption
    rcases ha with rfl | rfl | rfl
    · exact exists_critical_edge_of_triangle_critical_leg hvu₁ (hleg b hb) he hcrit₁
    · exact exists_critical_edge_of_triangle_critical_leg hvu₂ (hleg b hb) he hcrit₂
    · have hswap : (⟨s(a, b), he⟩ : G.edgeSet) = ⟨s(b, a), he.symm⟩ := Subtype.ext Sym2.eq_swap
      rw [hswap]
      rcases hb with rfl | rfl | hb3
      · exact exists_critical_edge_of_triangle_critical_leg hvu₁ hvu₃ he.symm hcrit₁
      · exact exists_critical_edge_of_triangle_critical_leg hvu₂ hvu₃ he.symm hcrit₂
      · exact (he.ne hb3.symm).elim

private lemma not_isClawFree_of_two_critical_and_third [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ : V}
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hvu₃ : G.Adj v u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hcrit₁ : IsCriticalEdge G s(v, u₁)) (hcrit₂ : IsCriticalEdge G s(v, u₂))
    (hno : ∀ {a b : V} (hab : G.Adj a b),
      (a = u₁ ∨ a = u₂ ∨ a = u₃) → (b = u₁ ∨ b = u₂ ∨ b = u₃) →
      ∀ y : G.edgeSet, ¬ IsCriticalEdge G.lineGraph s(⟨s(a, b), hab⟩, y)) : ¬ G.IsClawFree := by
  intro hcf; rw [isClawFree_iff] at hcf
  refine hcf v {u₁, u₂, u₃} ?_ ⟨?_, by simp [Finset.card_insert_of_notMem, h12, h13, h23]⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [mem_neighborSet]
  · intro a ha b hb _ hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    obtain ⟨y, hy⟩ := lemma_claw_critical hvu₁ hvu₂ hvu₃ h12 h13 h23 hcrit₁ hcrit₂
      (e := s(a, b)) hadj (fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
    exact hno hadj ha hb y hy

private lemma card_criticalEdges_eq_card_oddVertices_lineGraph {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    (criticalEdges H).card = (oddVertices H.lineGraph).card :=
  Finset.card_bij (fun c hc ↦ (⟨c, (mem_criticalEdges_iff.mp hc).1⟩ : H.edgeSet))
    (fun c hc ↦ (observation_odd_degree_lineGraph_iff_critical
      ⟨c, (mem_criticalEdges_iff.mp hc).1⟩).mpr (mem_criticalEdges_iff.mp hc))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun e he ↦ ⟨e.1, mem_criticalEdges_iff.mpr
      ((observation_odd_degree_lineGraph_iff_critical e).mp he), Subtype.ext rfl⟩)

/-- **Four odd vertices in `L(G)`** (`obs:4-ov`): if `G` is connected, `L(G)` has no Euler path,
and `L^2(G)` has an Euler path, then `|ov(L^2(G))| = 2`, `4 ≤ |ov(L(G))|`, and `L(G)` has
exactly two critical edges. -/
theorem observation_four_oddVertices_of_not_hasEulerPath_lineGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn1 : ¬ HasEulerPath G.lineGraph)
    (h2 : HasEulerPath (iterLineGraph G 2)) :
    (oddVertices (iterLineGraph G 2)).card = 2 ∧
      4 ≤ (oddVertices G.lineGraph).card ∧ (criticalEdges G.lineGraph).card = 2 := by
  classical
  have h2_lg : HasEulerPath G.lineGraph.lineGraph := h2
  have hcard2 : (oddVertices (iterLineGraph G 2)).card = 2 :=
    (hasEulerPath_iff_card_oddVertices_eq_two.mp h2).2
  have hcrit_card : (criticalEdges G.lineGraph).card = 2 :=
    (card_criticalEdges_eq_card_oddVertices_lineGraph G.lineGraph).trans
      (hasEulerPath_iff_card_oddVertices_eq_two.mp h2_lg).2
  have hne_E : Nonempty G.edgeSet := by
    obtain ⟨⟨e₀, _⟩⟩ := (hasEulerPath_iff_card_oddVertices_eq_two.mp h2).1.nonempty
    induction e₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hne_two : (oddVertices G.lineGraph).card ≠ 2 := fun h ↦
    hn1 (hasEulerPath_iff_card_oddVertices_eq_two.mpr ⟨@connected_lineGraph V G hconn hne_E, h⟩)
  have hpos : 1 ≤ (oddVertices G.lineGraph).card := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (criticalEdges G.lineGraph).card)
    have hc' := mem_criticalEdges_iff.mp hc
    induction c using Sym2.ind with | _ a b =>
      rw [isCriticalEdge_mk_iff, ← Nat.not_even_iff_odd] at hc'
      by_cases ha : Even (G.lineGraph.degree a)
      · exact Finset.card_pos.mpr ⟨b, mem_oddVertices_iff.mpr (Nat.not_even_iff_odd.mp
          fun hb ↦ absurd (hc'.2.mpr hb) (not_not.mpr ha))⟩
      · exact Finset.card_pos.mpr ⟨a, mem_oddVertices_iff.mpr (Nat.not_even_iff_odd.mp ha)⟩
  have heven : Even (oddVertices G.lineGraph).card := by
    convert SimpleGraph.even_card_odd_degree_vertices G.lineGraph using 2
    ext v; simp [oddVertices_def]
  rcases heven with ⟨k, hk⟩
  exact ⟨hcard2, by omega, hcrit_card⟩

private lemma four_le_card_criticalEdges_of_not_hasEulerPath_lineGraph [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn1 : ¬ HasEulerPath G.lineGraph)
    (h2 : HasEulerPath (iterLineGraph G 2)) : 4 ≤ (criticalEdges G).card := by
  classical
  rw [card_criticalEdges_eq_card_oddVertices_lineGraph G]
  exact (observation_four_oddVertices_of_not_hasEulerPath_lineGraph G hconn hn1 h2).2.1

private lemma criticalEdge_lineGraph_eq_or_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (criticalEdges G.lineGraph).card = 2)
    {c₁ c₂ : Sym2 G.edgeSet} (hc₁ : IsCriticalEdge G.lineGraph c₁)
    (hc₂ : IsCriticalEdge G.lineGraph c₂) (hne : c₁ ≠ c₂)
    {c : Sym2 G.edgeSet} (hc : IsCriticalEdge G.lineGraph c) : c = c₁ ∨ c = c₂ := by
  classical
  have hsub : ({c₁, c₂} : Finset (Sym2 G.edgeSet)) ⊆ criticalEdges G.lineGraph := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_criticalEdges_iff.mpr hc₁
    · exact (Finset.mem_singleton.mp hx) ▸ mem_criticalEdges_iff.mpr hc₂
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
  have hm := mem_criticalEdges_iff.mpr hc
  rw [← heq] at hm; simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

private lemma mem_of_isCriticalEdge_lineGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : (criticalEdges G.lineGraph).card = 2)
    {c₁ c₂ : Sym2 G.edgeSet} (hc₁ : IsCriticalEdge G.lineGraph c₁)
    (hc₂ : IsCriticalEdge G.lineGraph c₂) (hne : c₁ ≠ c₂)
    {e y : G.edgeSet} (hc : IsCriticalEdge G.lineGraph s(e, y)) :
    e ∈ c₁ ∨ e ∈ c₂ := by
  rcases criticalEdge_lineGraph_eq_or_eq hcard hc₁ hc₂ hne hc with h | h
  · left; rw [← h]; exact Sym2.mem_mk_left e y
  · right; rw [← h]; exact Sym2.mem_mk_left e y

private lemma exists_adj_notMem_of_card_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {S : Finset V} (h : S.card < G.degree v) : ∃ u : V, G.Adj v u ∧ u ∉ S := by
  classical
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨u, hu1, hu2⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨u, (mem_neighborFinset _ _ _).mp hu1, hu2⟩

private lemma exists_fourth_neighbor_of_even_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v v₁ v₂ v₃ : V}
    (heven : Even (G.degree v)) (h1 : G.Adj v v₁) (h2 : G.Adj v v₂) (h3 : G.Adj v v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ∃ u : V, G.Adj v u ∧ u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃ := by
  classical
  have hsub : ({v₁, v₂, v₃} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [mem_neighborFinset]
  have hcard3 : ({v₁, v₂, v₃} : Finset V).card = 3 := by
    simp [Finset.card_insert_of_notMem, h12, h13, h23]
  have hle : 3 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
  obtain ⟨u, hu1, hu2⟩ := exists_adj_notMem_of_card_lt (G := G) (v := v) (S := {v₁, v₂, v₃})
    (by rw [hcard3]; rcases heven with ⟨k, hk⟩; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu2
  exact ⟨u, hu1, hu2.1, hu2.2.1, hu2.2.2⟩

private lemma exists_third_neighbor_of_odd_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v v₁ v₂ : V}
    (hodd : Odd (G.degree v)) (h1 : G.Adj v v₁) (h2 : G.Adj v v₂) (h12 : v₁ ≠ v₂) :
    ∃ u : V, G.Adj v u ∧ u ≠ v₁ ∧ u ≠ v₂ := by
  classical
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa [mem_neighborFinset]
  have hle : 2 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair h12]; exact Finset.card_le_card hsub
  obtain ⟨u, hu1, hu2⟩ := exists_adj_notMem_of_card_lt (G := G) (v := v) (S := {v₁, v₂})
    (by rw [Finset.card_pair h12]; rcases hodd with ⟨k, hk⟩; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu2
  exact ⟨u, hu1, hu2.1, hu2.2⟩

private lemma exists_second_neighbor_of_even_degree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v v₁ : V}
    (heven : Even (G.degree v)) (h1 : G.Adj v v₁) : ∃ u : V, G.Adj v u ∧ u ≠ v₁ := by
  classical
  have hle := one_le_deg h1
  obtain ⟨u, hu1, hu2⟩ := exists_adj_notMem_of_card_lt (G := G) (v := v) (S := {v₁})
    (by simp; rcases heven with ⟨k, hk⟩; omega)
  exact ⟨u, hu1, Finset.notMem_singleton.mp hu2⟩

private lemma exists_two_other_neighbors_of_odd_degree_gt_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v v₁ : V}
    (hodd : Odd (G.degree v)) (hgt : 1 < G.degree v) (h1 : G.Adj v v₁) :
    ∃ w₁ w₂ : V, G.Adj v w₁ ∧ G.Adj v w₂ ∧ v₁ ≠ w₁ ∧ v₁ ≠ w₂ ∧ w₁ ≠ w₂ := by
  classical
  obtain ⟨w₁, hw₁adj, hw₁ne⟩ := exists_adj_notMem_of_card_lt (G := G) (v := v) (S := {v₁})
    (by simpa using hgt)
  have hv₁w₁ : v₁ ≠ w₁ := (Finset.notMem_singleton.mp hw₁ne).symm
  obtain ⟨w₂, hw₂adj, hw₂v₁, hw₂w₁⟩ :=
    exists_third_neighbor_of_odd_degree hodd h1 hw₁adj hv₁w₁
  exact ⟨w₁, w₂, hw₁adj, hw₂adj, hv₁w₁, hw₂v₁.symm, hw₂w₁.symm⟩

private lemma notMem_support_isPath_of_degree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b d : V}
    {p : G.Walk a b} (hp : p.IsPath) (hd : G.degree d = 1) (ha : a ≠ d) (hb : b ≠ d) :
    d ∉ p.support := by
  classical
  intro hmem
  obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hi0 : i ≠ 0 := fun h0 ↦ ha (by simpa [h0] using hget)
  have hilen : i ≠ p.length := fun hl ↦ hb (by simpa [hl] using hget)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hadj_prev : G.Adj d (p.getVert j) :=
    hget ▸ (p.adj_getVert_succ (by omega : j < p.length)).symm
  have hadj_next : G.Adj d (p.getVert (j + 2)) :=
    hget ▸ p.adj_getVert_succ (by omega : j + 1 < p.length)
  have hne : p.getVert j ≠ p.getVert (j + 2) := fun heq ↦ by
    have := hp.getVert_injOn (by omega : j ≤ p.length) (by omega : j + 2 ≤ p.length) heq; omega
  have hsub : ({p.getVert j, p.getVert (j + 2)} : Finset V) ⊆ G.neighborFinset d := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa [mem_neighborFinset]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree, hd] at hcard; omega

private lemma not_odd_of_even {n : ℕ} (h : Even n) : ¬ Odd n :=
  Nat.not_odd_iff_even.mpr h

private lemma isCriticalEdge_mk_of_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p q : V} {hpq : G.Adj p q} {e : G.edgeSet}
    (h : (⟨s(p, q), hpq⟩ : G.edgeSet) = e) (hc : IsCriticalEdge G e.1) :
    IsCriticalEdge G s(p, q) := by
  have hv : s(p, q) = e.1 := congrArg Subtype.val h; rwa [hv]

private lemma criticalEdge_lineGraph_of_adj_nonCritical [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b q : V}
    (hab : G.Adj a b) (hbq : G.Adj b q)
    (hcrit : IsCriticalEdge G s(a, b)) (hnc : IsNonCriticalEdge G s(b, q)) :
    IsCriticalEdge G.lineGraph s(⟨s(b, q), hbq⟩, ⟨s(a, b), hab⟩) := by
  have hc' : IsCriticalEdge G s(b, a) := by rw [Sym2.eq_swap]; exact hcrit
  have hcl := (observation_critical_and_nonCritical_adj hab.symm hbq hc' hnc).2
  have hswap : (⟨s(b, a), hab.symm⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
  rwa [hswap, Sym2.eq_swap] at hcl

private lemma adj_iff_pair_of_crit_nonCrit [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v vc vnc : V}
    (hvc : G.Adj v vc) (hvnc : G.Adj v vnc)
    (hcrit : IsCriticalEdge G s(v, vc)) (hnc : IsNonCriticalEdge G s(v, vnc))
    (hno : ∀ {z : V} (hz : G.Adj v z), z ≠ vc → z ≠ vnc →
      ∀ w : G.edgeSet, ¬ IsCriticalEdge G.lineGraph s(⟨s(v, z), hz⟩, w)) (z : V) :
    G.Adj v z ↔ z = vc ∨ z = vnc := by
  refine ⟨fun hz ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
  by_contra h; push Not at h
  obtain ⟨w, hw⟩ := lemma_always_critical hvc hvnc hz hcrit hnc h.1 h.2
  exact hno hz h.1 h.2 w hw

private lemma claw_of_odd_deg_gt_one_even_nbrs [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v₀ : V}
    (hu_odd : Odd (G.degree u)) (hgt : 1 < G.degree u) (hv₀ : G.Adj u v₀)
    (hev : ∀ {q : V}, G.Adj u q → Even (G.degree q))
    (hno : ∀ {p q : V} (hpq : G.Adj p q), G.Adj u p → G.Adj u q →
      Even (G.degree p) → Even (G.degree q) → ¬ IsCriticalEdge G s(p, q) →
      ∀ z : G.edgeSet, ¬ IsCriticalEdge G.lineGraph s(⟨s(p, q), hpq⟩, z)) :
    ¬ G.IsClawFree := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hvw₁, hvw₂, hw₁₂⟩ :=
    exists_two_other_neighbors_of_odd_degree_gt_one hu_odd hgt hv₀
  have hc₀ : IsCriticalEdge G s(u, v₀) :=
    isCriticalEdge_mk_iff.mpr ⟨hv₀, ⟨fun _ ↦ hev hv₀, fun _ ↦ hu_odd⟩⟩
  have hc₁ : IsCriticalEdge G s(u, w₁) :=
    isCriticalEdge_mk_iff.mpr ⟨hw₁, ⟨fun _ ↦ hev hw₁, fun _ ↦ hu_odd⟩⟩
  refine not_isClawFree_of_two_critical_and_third hv₀ hw₁ hw₂ hvw₁ hvw₂ hw₁₂ hc₀ hc₁
    fun {p q} hpq hp hq z hcl ↦ ?_
  have hp_adj : G.Adj u p := by rcases hp with rfl | rfl | rfl <;> assumption
  have hq_adj : G.Adj u q := by rcases hq with rfl | rfl | rfl <;> assumption
  have hnc_pq : ¬ IsCriticalEdge G s(p, q) := fun hc ↦
    not_odd_of_even (hev hp_adj) ((isCriticalEdge_mk_iff.mp hc).2.mpr (hev hq_adj))
  exact hno hpq hp_adj hq_adj (hev hp_adj) (hev hq_adj) hnc_pq z hcl

private lemma exists_pair_of_share_criticalEdges_lineGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : (criticalEdges G.lineGraph).card = 2)
    {a : G.edgeSet} (ha : ∀ c ∈ criticalEdges G.lineGraph, a ∈ c) :
    ∃ x y : G.edgeSet, x ≠ y ∧ IsCriticalEdge G.lineGraph s(a, x) ∧
      IsCriticalEdge G.lineGraph s(a, y) ∧
      (∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) → e = a ∨ e = x ∨ e = y) := by
  classical
  obtain ⟨c₁, c₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcard
  have hc₁_mem : c₁ ∈ criticalEdges G.lineGraph := by simp [hpair]
  have hc₂_mem : c₂ ∈ criticalEdges G.lineGraph := by simp [hpair]
  have hex : ∀ {c}, c ∈ criticalEdges G.lineGraph → ∃ z, c = s(a, z) := fun {c} hc ↦ by
    induction c using Sym2.ind with | _ p q =>
      rcases Sym2.mem_iff.mp (ha _ hc) with rfl | rfl
      · exact ⟨q, rfl⟩
      · exact ⟨p, Sym2.eq_swap⟩
  obtain ⟨x, rfl⟩ := hex hc₁_mem; obtain ⟨y, rfl⟩ := hex hc₂_mem
  have hc1 := mem_criticalEdges_iff.mp hc₁_mem; have hc2 := mem_criticalEdges_iff.mp hc₂_mem
  refine ⟨x, y, fun h ↦ hne12 (by rw [h]), hc1, hc2, fun hz ↦ ?_⟩
  rcases mem_of_isCriticalEdge_lineGraph hcard hc1 hc2 hne12 hz with hm | hm
  · exact (Sym2.mem_iff.mp hm).elim .inl (.inr ∘ .inl)
  · exact (Sym2.mem_iff.mp hm).elim .inl (.inr ∘ .inr)

private lemma lineGraph_adj_mk_cases {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {e : G.edgeSet} (hadj : G.lineGraph.Adj ⟨s(u, v), huv⟩ e) :
    (∃ (w : V) (huw : G.Adj u w), w ≠ v ∧ e = ⟨s(u, w), huw⟩) ∨
    (∃ (w : V) (hvw : G.Adj v w), w ≠ u ∧ e = ⟨s(v, w), hvw⟩) := by
  obtain ⟨hne, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp hadj
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he₀
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hz2 with rfl | rfl
    · exact .inl ⟨b, he₀, fun h ↦ hne (by subst h; rfl), rfl⟩
    · exact .inl ⟨a, he₀.symm, fun h ↦ hne (by subst h; exact Subtype.ext Sym2.eq_swap),
        Subtype.ext Sym2.eq_swap⟩
    · exact .inr ⟨b, he₀, fun h ↦ hne (by subst h; exact Subtype.ext Sym2.eq_swap), rfl⟩
    · exact .inr ⟨a, he₀.symm, fun h ↦ hne (by subst h; rfl), Subtype.ext Sym2.eq_swap⟩

private lemma exists_odd_even_of_isCriticalEdge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G.edgeSet) (hc : IsCriticalEdge G e.1) :
    ∃ (v va : V) (hva : G.Adj v va), Odd (G.degree v) ∧ Even (G.degree va) ∧
      e = ⟨s(v, va), hva⟩ := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ u w =>
    rw [mem_edgeSet] at he₀
    have hpar := (isCriticalEdge_mk_iff.mp hc).2
    by_cases hu : Odd (G.degree u)
    · exact ⟨u, w, he₀, hu, hpar.mp hu, rfl⟩
    · exact ⟨w, u, he₀.symm,
        by by_contra hnw; exact hu (hpar.mpr (Nat.not_odd_iff_even.mp hnw)),
        Nat.not_odd_iff_even.mp hu, Subtype.ext Sym2.eq_swap⟩

private lemma false_of_deadEnd_and_extra_criticalEdge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcardG : 4 ≤ (criticalEdges G).card) (D : Set V) (S : Finset (Sym2 V)) {v vnc : V}
    (hv : v ∉ D) (hvnc : G.Adj v vnc) (hnc_v : IsNonCriticalEdge G s(v, vnc))
    (hcardS : S.card ≤ 2) (hD_crit : ∀ z₁ z₂ : V, G.Adj z₁ z₂ → z₁ ∈ D → s(z₁, z₂) ∈ S)
    (hS_mem : ∀ x y : V, s(x, y) ∈ S → x ∈ D ∨ y ∈ D)
    (hD : ∀ (x y : V) (p : G.Walk x y), p.IsPath → x ∉ D → y ∉ D → ∀ w ∈ p.support, w ∉ D)
    (hno : ∀ a b c : V, G.Adj a b → G.Adj a c →
      IsCriticalEdge G s(a, b) → s(a, b) ∉ S → IsNonCriticalEdge G s(a, c) → False) : False := by
  classical
  obtain ⟨e', he'_mem, he'_notS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : S.card < (criticalEdges G).card)
  have he'_crit : IsCriticalEdge G e' := mem_criticalEdges_iff.mp he'_mem
  obtain ⟨z₁, z₂, hz, _, _, he'_eq⟩ := exists_odd_even_of_isCriticalEdge ⟨e', he'_crit.1⟩ he'_crit
  have he'_val : e' = s(z₁, z₂) := congrArg Subtype.val he'_eq
  rw [he'_val] at he'_crit he'_notS
  have hz₁ : z₁ ∉ D := fun h ↦ he'_notS (hD_crit z₁ z₂ hz h)
  let q := (hconn v z₁).some
  let p : G.Walk v z₁ := q.toPath.1
  have hpD : ∀ i ≤ p.length, p.getVert i ∉ D := fun i _ ↦
    hD v z₁ p q.toPath.2 hv hz₁ (p.getVert i) (p.getVert_mem_support i)
  let P : ℕ → Prop := fun i ↦ i ≤ p.length ∧ ∃ w : V, G.Adj (p.getVert i) w ∧
    IsCriticalEdge G s(p.getVert i, w) ∧ s(p.getVert i, w) ∉ S
  have hex : ∃ i, P i := ⟨p.length, le_rfl, z₂, by simpa using hz,
    by simpa using he'_crit, by simpa using he'_notS⟩
  let i := Nat.find hex
  have hi : P i := Nat.find_spec hex
  rcases eq_or_ne i 0 with hi0 | hipos
  · rcases hi with ⟨_, w, hw_adj, hw_crit, hw_S⟩
    have hv0 : p.getVert i = v := by simp [hi0]
    rw [hv0] at hw_adj hw_crit hw_S
    exact hno v w vnc hw_adj hvnc hw_crit hw_S hnc_v
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hipos
    have hnot : ¬ P j := Nat.find_min hex (by omega)
    rcases hi with ⟨hile, w, hw_adj, hw_crit, hw_S⟩
    rw [hj] at hile hw_adj hw_crit hw_S
    have hadj_step : G.Adj (p.getVert j) (p.getVert (j + 1)) :=
      p.adj_getVert_succ (by omega : j < p.length)
    have hstep_notCrit : ¬ IsCriticalEdge G s(p.getVert j, p.getVert (j + 1)) := fun hc ↦
      hnot ⟨by omega, p.getVert (j + 1), hadj_step, hc, fun hm ↦
        (hS_mem _ _ hm).elim (hpD j (by omega)) (hpD _ hile)⟩
    have hstep_nc : IsNonCriticalEdge G s(p.getVert (j + 1), p.getVert j) := by
      rw [Sym2.eq_swap]; exact ⟨hadj_step, hstep_notCrit⟩
    exact hno (p.getVert (j + 1)) w (p.getVert j) hw_adj hadj_step.symm hw_crit hw_S hstep_nc

private lemma exists_same_parity_of_isNonCriticalEdge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G.edgeSet) (hnc : IsNonCriticalEdge G e.1) :
    (∃ (v v' : V) (hv : G.Adj v v'), Odd (G.degree v) ∧ Odd (G.degree v') ∧
        e = ⟨s(v, v'), hv⟩) ∨
      (∃ (v v' : V) (hv : G.Adj v v'), Even (G.degree v) ∧ Even (G.degree v') ∧
        e = ⟨s(v, v'), hv⟩) := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ u w =>
    rw [mem_edgeSet] at he₀
    have hpar := (isNonCriticalEdge_mk_iff.mp hnc).2
    by_cases hu : Odd (G.degree u)
    · exact .inl ⟨u, w, he₀, hu, hpar.mp hu, rfl⟩
    · exact .inr ⟨u, w, he₀, Nat.not_odd_iff_even.mp hu,
        Nat.not_odd_iff_even.mp (mt hpar.mpr hu), rfl⟩

private lemma neighborFinset_eq_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hle : ¬ 2 < G.degree v) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (mem_neighborFinset _ _ _).mpr ha
    · exact (Finset.mem_singleton.mp hr) ▸ (mem_neighborFinset _ _ _).mpr hb
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_eq_degree, Finset.card_pair hab]; omega)).symm

private lemma share_odd_case_two_false [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v va vx vy : V}
    (hva : G.Adj v va) (hvx : G.Adj v vx) (hvy : G.Adj va vy)
    (hv_odd : Odd (G.degree v)) (hva_even : Even (G.degree va)) (hvx_ne : vx ≠ va)
    (ha_crit : IsCriticalEdge G s(v, va)) (hx_nc : IsNonCriticalEdge G s(v, vx))
    (hmem_axy : ∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
      e = ⟨s(v, va), hva⟩ ∨ e = ⟨s(v, vx), hvx⟩ ∨ e = ⟨s(va, vy), hvy⟩) : False := by
  obtain ⟨u, hu_adj, hu_va, hu_vx⟩ :=
    exists_third_neighbor_of_odd_degree hv_odd hva hvx hvx_ne.symm
  obtain ⟨z, hz⟩ := lemma_always_critical hva hvx hu_adj ha_crit hx_nc hu_va hu_vx
  rcases hmem_axy hz with heq | heq | heq <;>
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | exact hu_va h2 | exact hu_vx h2 | exact hu_adj.ne h2.symm
          | exact not_odd_of_even (h1 ▸ hva_even) hv_odd

/-- **Shared odd endpoint** (`lem:share-odd`): if `G` is connected, `L(G)` has no Euler path,
`L^2(G)` has an Euler path, and the two critical edges of `L(G)` share an odd-degree vertex of
`L(G)`, then `G` contains an induced claw (`¬ G.IsClawFree`) and hence is not the line graph of any
graph `H`. -/
theorem lemma_share_odd [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn1 : ¬ HasEulerPath G.lineGraph)
    (h2 : HasEulerPath (iterLineGraph G 2))
    (hshare : ∃ a ∈ oddVertices G.lineGraph, ∀ c ∈ criticalEdges G.lineGraph, a ∈ c) :
    ¬ G.IsClawFree ∧ ∀ {W : Type v} (H : SimpleGraph W), IsEmpty (H.lineGraph ≃g G) := by
  have hncf : ¬ G.IsClawFree := by
    have hcard := (observation_four_oddVertices_of_not_hasEulerPath_lineGraph G hconn hn1 h2).2.2
    have hcardG := four_le_card_criticalEdges_of_not_hasEulerPath_lineGraph G hconn hn1 h2
    obtain ⟨a, ha_odd, ha_all⟩ := hshare
    have ha_crit := (observation_odd_degree_lineGraph_iff_critical a).mp ha_odd
    obtain ⟨x, y, hxy, hc1, hc2, hmem_axy⟩ :=
      exists_pair_of_share_criticalEdges_lineGraph hcard ha_all
    have hx_info := (observation_criticalEdge_lineGraph_iff a x).mp hc1
    have hy_info := (observation_criticalEdge_lineGraph_iff a y).mp hc2
    have hx_nc : IsNonCriticalEdge G x.1 := hx_info.2.mp ha_crit
    have hy_nc : IsNonCriticalEdge G y.1 := hy_info.2.mp ha_crit
    obtain ⟨v, va, hva, hv_odd, hva_even, rfl⟩ := exists_odd_even_of_isCriticalEdge a ha_crit
    rcases lineGraph_adj_mk_cases hva hx_info.1 with
        ⟨vx, hvx, hvx_va, rfl⟩ | ⟨vx, hvx, hvx_v, rfl⟩ <;>
      rcases lineGraph_adj_mk_cases hva hy_info.1 with
        ⟨vy, hvy, hvy_va, rfl⟩ | ⟨vy, hvy, hvy_v, rfl⟩
    · have hvx_odd : Odd (G.degree vx) := (isNonCriticalEdge_mk_iff.mp hx_nc).2.mp hv_odd
      have hvy_odd : Odd (G.degree vy) := (isNonCriticalEdge_mk_iff.mp hy_nc).2.mp hv_odd
      have hva_nbr_not_axy : ∀ {q : V} (hq : G.Adj va q), q ≠ v →
          (⟨s(va, q), hq⟩ : G.edgeSet) ≠ ⟨s(v, va), hva⟩ ∧
          (⟨s(va, q), hq⟩ : G.edgeSet) ≠ ⟨s(v, vx), hvx⟩ ∧
          (⟨s(va, q), hq⟩ : G.edgeSet) ≠ ⟨s(v, vy), hvy⟩ := fun {q} hq hqv ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact hva.ne h1.symm | exact hqv h2
      have hva_nbr_odd : ∀ {q : V}, G.Adj va q → Odd (G.degree q) := fun {q} hq ↦ by
        by_cases hqv : q = v
        · exact hqv ▸ hv_odd
        · by_contra hno_odd
          have hq_nc : IsNonCriticalEdge G s(va, q) := isNonCriticalEdge_mk_iff.mpr
            ⟨hq, ⟨fun h ↦ absurd h (not_odd_of_even hva_even), fun h ↦ absurd h hno_odd⟩⟩
          have h3 := hva_nbr_not_axy hq hqv
          rcases hmem_axy (criticalEdge_lineGraph_of_adj_nonCritical hva hq ha_crit hq_nc) with
            h | h | h
          · exact h3.1 h
          · exact h3.2.1 h
          · exact h3.2.2 h
      have hva_nbr_crit : ∀ {q : V}, G.Adj va q → IsCriticalEdge G s(va, q) := fun {q} hq ↦
        isCriticalEdge_mk_iff.mpr ⟨hq, ⟨fun h ↦ absurd h (not_odd_of_even hva_even),
          fun h ↦ absurd (hva_nbr_odd hq) (not_odd_of_even h)⟩⟩
      have hq_nbr_even : ∀ {q q' : V}, G.Adj va q → q ≠ v → G.Adj q q' → Even (G.degree q') :=
        fun {q q'} hq hqv hqq' ↦ by
          by_contra hno_even
          have hqq'_nc : IsNonCriticalEdge G s(q, q') := isNonCriticalEdge_mk_iff.mpr
            ⟨hqq', ⟨fun _ ↦ Nat.not_even_iff_odd.mp hno_even, fun _ ↦ hva_nbr_odd hq⟩⟩
          have hcl := criticalEdge_lineGraph_of_adj_nonCritical hq hqq' (hva_nbr_crit hq) hqq'_nc
          rw [Sym2.eq_swap] at hcl
          have h3 := hva_nbr_not_axy hq hqv
          rcases hmem_axy hcl with h | h | h
          · exact h3.1 h
          · exact h3.2.1 h
          · exact h3.2.2 h
      obtain ⟨u, hu_adj, hu_v⟩ := exists_second_neighbor_of_even_degree hva_even hva.symm
      by_cases hdva : 2 < G.degree va
      · obtain ⟨w, hw_adj, hw_not⟩ := exists_adj_notMem_of_card_lt (G := G) (v := va)
          ((Finset.card_pair hu_v.symm).symm ▸ hdva)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        refine not_isClawFree_of_two_critical_and_third hva.symm hu_adj hw_adj
          hu_v.symm (Ne.symm hw_not.1) (Ne.symm hw_not.2)
          (hva_nbr_crit hva.symm) (hva_nbr_crit hu_adj) fun {p q} _ hp hq _ hcl ↦ ?_
        have hn_vxy : ∀ {z : V}, G.Adj v z → ∀ r, r = v ∨ r = u ∨ r = w → r ≠ z := by
          rintro z hvz r (rfl | rfl | rfl)
          · exact hvz.ne
          · intro rfl; exact not_odd_of_even (hq_nbr_even hu_adj hu_v hvz.symm) hv_odd
          · intro rfl; exact not_odd_of_even (hq_nbr_even hw_adj hw_not.1 hvz.symm) hv_odd
        have hnot_va : ∀ r : V, r = v ∨ r = u ∨ r = w → r ≠ va := by
          rintro r (rfl | rfl | rfl) <;>
            first | exact hva.ne | exact hu_adj.ne.symm | exact hw_adj.ne.symm
        rcases hmem_axy hcl with h | h | h <;>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact hnot_va q hq h2 | exact hnot_va p hp h1
                | exact hn_vxy hvx q hq h2 | exact hn_vxy hvx p hp h1
                | exact hn_vxy hvy q hq h2 | exact hn_vxy hvy p hp h1
      · by_cases hdu : 1 < G.degree u
        · refine claw_of_odd_deg_gt_one_even_nbrs (hva_nbr_odd hu_adj) hdu hu_adj.symm
            (hq_nbr_even hu_adj hu_v) fun {p q} _ _ _ hp_ev hq_ev _ _ hcl ↦ ?_
          rcases hmem_axy hcl with h | h | h <;>
            rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
            first | (subst h1; exact not_odd_of_even hp_ev hv_odd)
                  | (subst h2; exact not_odd_of_even hq_ev hv_odd)
        · exfalso
          have hnbr_va := neighborFinset_eq_pair hva.symm hu_adj hu_v.symm hdva
          have hdeg_u : G.degree u = 1 := by
            have := one_le_deg hu_adj.symm; rcases hva_nbr_odd hu_adj with ⟨k, hk⟩; omega
          let D : Set V := {va, u}
          let S : Finset (Sym2 V) := {s(v, va), s(va, u)}
          refine false_of_deadEnd_and_extra_criticalEdge hconn hcardG D S
            (fun h ↦ h.elim (fun h' ↦ hva.ne h') fun h' ↦ hu_v h'.symm) hvx hx_nc
            ((Finset.card_insert_le _ _).trans (by simp)) ?_ ?_ ?_ ?_
          · rintro z₁ z₂ hz (rfl | rfl)
            · rcases Finset.mem_insert.mp (hnbr_va ▸ (mem_neighborFinset _ _ _).mpr hz) with
                rfl | hz₂u
              · simp [S, Sym2.eq_swap]
              · simp [S, Finset.mem_singleton.mp hz₂u]
            · obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_u
              rw [(huniq z₂ hz).trans (huniq va hu_adj.symm).symm]; simp [S, Sym2.eq_swap]
          · intro q₁ q₂ hm
            simp only [S, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
            rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [D]
          · intro p₁ p₂ p hp hp₁ hp₂ w hw
            have hu_ns : u ∉ p.support := notMem_support_isPath_of_degree_eq_one hp hdeg_u
              (fun h ↦ hp₁ (by simp [D, h])) (fun h ↦ hp₂ (by simp [D, h]))
            rintro (rfl | rfl)
            · obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
              have hi0 : i ≠ 0 := fun h0 ↦ hp₁ (by simp [D, ← hget, h0])
              have hil : i ≠ p.length := fun hl ↦ hp₂ (by simp [D, ← hget, hl])
              obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              have hprev : p.getVert j ∈ ({v, u} : Finset V) := by
                rw [← hnbr_va, mem_neighborFinset, ← hget]
                exact (p.adj_getVert_succ (by omega : j < p.length)).symm
              have hnext : p.getVert (j + 2) ∈ ({v, u} : Finset V) := by
                rw [← hnbr_va, mem_neighborFinset, ← hget]
                exact p.adj_getVert_succ (by omega : j + 1 < p.length)
              have hne_pn : p.getVert j ≠ p.getVert (j + 2) := fun heq ↦ by
                have := hp.getVert_injOn (by omega : j ≤ p.length) (by omega : j + 2 ≤ p.length) heq
                omega
              rcases Finset.mem_insert.mp hprev with hpv | hpu
              · rcases Finset.mem_insert.mp hnext with hnv | hnu
                · exact hne_pn (hpv.trans hnv.symm)
                · exact hu_ns (Finset.mem_singleton.mp hnu ▸ p.getVert_mem_support (j + 2))
              · exact hu_ns (Finset.mem_singleton.mp hpu ▸ p.getVert_mem_support j)
            · exact hu_ns hw
          · intro r₁ r₂ r₃ hr₁₂ hr₁₃ hrcrit hrnotS hrnc
            rcases hmem_axy (observation_critical_and_nonCritical_adj hr₁₂ hr₁₃ hrcrit hrnc).2 with
              h | h | h
            · rw [show s(r₁, r₂) = s(v, va) from congrArg Subtype.val h] at hrnotS
              exact hrnotS (Finset.mem_insert_self _ _)
            · exact hx_nc.2 (isCriticalEdge_mk_of_eq h.symm hrcrit)
            · exact hy_nc.2 (isCriticalEdge_mk_of_eq h.symm hrcrit)
    · exact (share_odd_case_two_false hva hvx hvy hv_odd hva_even hvx_va ha_crit hx_nc
        hmem_axy).elim
    · exact (share_odd_case_two_false hva hvy hvx hv_odd hva_even hvy_va ha_crit hy_nc fun hz ↦
        (hmem_axy hz).elim .inl fun h ↦ h.elim (.inr ∘ .inr) (.inr ∘ .inl)).elim
    · exfalso
      obtain ⟨u, hu_adj, hu_v, hu_vx, hu_vy⟩ :=
        exists_fourth_neighbor_of_even_degree hva_even hva.symm hvx hvy
          hvx_v.symm hvy_v.symm (fun h ↦ hxy (by subst h; rfl))
      have hc_va : IsCriticalEdge G s(va, v) := by rw [Sym2.eq_swap]; exact ha_crit
      obtain ⟨z, hz⟩ := lemma_always_critical hva.symm hvx hu_adj hc_va hx_nc hu_v hu_vx
      rcases hmem_axy hz with h | h | h <;>
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact hva.ne h1.symm | exact hu_v h2 | exact hu_vx h2
              | exact hu_vy h2 | exact hu_adj.ne h2.symm
  exact ⟨hncf, fun H ↦ ⟨fun φ ↦ hncf (φ.isClawFree_iff.mp (isClawFree_lineGraph H))⟩⟩

private def eg0L1Graph : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
    (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) ∨ (i = 3 ∧ j = 4) ∨ (j = 3 ∧ i = 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelEg0L1GraphAdj : DecidableRel eg0L1Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
    (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2) ∨ (i = 3 ∧ j = 4) ∨ (j = 3 ∧ i = 4)))

private noncomputable def eg0L1GraphIsoLineGraph : eg0L1Graph ≃g eg0Graph.lineGraph := by
  let f : Fin 5 → eg0Graph.edgeSet
    | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(0, 3), by decide⟩
    | 3 => ⟨s(1, 4), by decide⟩ | 4 => ⟨s(4, 5), by decide⟩
  refine ⟨Equiv.ofBijective f ⟨by decide, (by decide : ∀ e : eg0Graph.edgeSet, ∃ i, f i = e)⟩,
    fun {i j} ↦ ?_⟩
  change eg0Graph.lineGraph.Adj (f i) (f j) ↔ eg0L1Graph.Adj i j; revert i j; decide

private lemma iso_eg0Graph_of_lineGraph_iso {W : Type v} {H : SimpleGraph W}
    (hH : H.Connected) (φ : H.lineGraph ≃g eg0Graph.lineGraph) :
    Nonempty (H ≃g eg0Graph) := by
  classical
  let ψ : eg0L1Graph ≃g H.lineGraph := eg0L1GraphIsoLineGraph.trans φ.symm
  let a := ψ 0; let b := ψ 1; let c := ψ 2; let d := ψ 3; let f := ψ 4
  have hadj_iff : ∀ i j : Fin 5, H.lineGraph.Adj (ψ i) (ψ j) ↔ eg0L1Graph.Adj i j :=
    fun _ _ ↦ ψ.map_rel_iff
  have had : H.lineGraph.Adj a d := (hadj_iff 0 3).mpr (by decide)
  have hab : H.lineGraph.Adj a b := (hadj_iff 0 1).mpr (by decide)
  have hac : H.lineGraph.Adj a c := (hadj_iff 0 2).mpr (by decide)
  have hdf : H.lineGraph.Adj d f := (hadj_iff 3 4).mpr (by decide)
  obtain ⟨_, w₁, hw₁a, hw₁d⟩ := lineGraph_adj_iff_exists.mp had
  obtain ⟨w₀, hw₀₁, ha_eq⟩ : ∃ (w₀ : W) (h : H.Adj w₀ w₁), a = ⟨s(w₀, w₁), h⟩ := by
    rcases a with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ p q =>
      rw [mem_edgeSet] at he₀; rcases Sym2.mem_iff.mp hw₁a with rfl | rfl
      · exact ⟨q, he₀.symm, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨p, he₀, rfl⟩
  obtain ⟨w₄, hw₁₄, hd_eq⟩ : ∃ (w₄ : W) (h : H.Adj w₁ w₄), d = ⟨s(w₁, w₄), h⟩ := by
    rcases d with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ p q =>
      rw [mem_edgeSet] at he₀; rcases Sym2.mem_iff.mp hw₁d with rfl | rfl
      · exact ⟨q, he₀, rfl⟩
      · exact ⟨p, he₀.symm, Subtype.ext Sym2.eq_swap⟩
  have hw₁_d : w₁ ∈ (ψ 3).1 := by change w₁ ∈ d.1; rw [hd_eq]; exact Sym2.mem_mk_left _ _
  have hw₁_a : w₁ ∈ (ψ 0).1 := by change w₁ ∈ a.1; rw [ha_eq]; exact Sym2.mem_mk_right _ _
  have hw₁_nb : w₁ ∉ b.1 := fun hm ↦ (mt (hadj_iff 1 3).mp (by decide))
    (lineGraph_adj_iff_exists.mpr ⟨ψ.injective.ne (by decide), w₁, hm, hw₁_d⟩)
  have hw₁_nc : w₁ ∉ c.1 := fun hm ↦ (mt (hadj_iff 2 3).mp (by decide))
    (lineGraph_adj_iff_exists.mpr ⟨ψ.injective.ne (by decide), w₁, hm, hw₁_d⟩)
  have hw₁_nf : w₁ ∉ f.1 := fun hm ↦ (mt (hadj_iff 0 4).mp (by decide))
    (lineGraph_adj_iff_exists.mpr ⟨ψ.injective.ne (by decide), w₁, hw₁_a, hm⟩)
  obtain ⟨w₂, hw₀₂, hb_eq⟩ : ∃ (w₂ : W) (h : H.Adj w₀ w₂), b = ⟨s(w₀, w₂), h⟩ :=
    (lineGraph_adj_mk_cases hw₀₁ (ha_eq ▸ hab)).elim (fun ⟨w₂, h, _, heq⟩ ↦ ⟨w₂, h, heq⟩)
      fun ⟨_, _, _, heq⟩ ↦ (hw₁_nb (heq ▸ Sym2.mem_mk_left _ _)).elim
  obtain ⟨w₃, hw₀₃, hc_eq⟩ : ∃ (w₃ : W) (h : H.Adj w₀ w₃), c = ⟨s(w₀, w₃), h⟩ :=
    (lineGraph_adj_mk_cases hw₀₁ (ha_eq ▸ hac)).elim (fun ⟨w₃, h, _, heq⟩ ↦ ⟨w₃, h, heq⟩)
      fun ⟨_, _, _, heq⟩ ↦ (hw₁_nc (heq ▸ Sym2.mem_mk_left _ _)).elim
  obtain ⟨w₅, hw₄₅, hf_eq⟩ : ∃ (w₅ : W) (h : H.Adj w₄ w₅), f = ⟨s(w₄, w₅), h⟩ :=
    (lineGraph_adj_mk_cases hw₁₄ (hd_eq ▸ hdf)).elim
      (fun ⟨_, _, _, heq⟩ ↦ (hw₁_nf (heq ▸ Sym2.mem_mk_left _ _)).elim)
      fun ⟨w₅, h, _, heq⟩ ↦ ⟨w₅, h, heq⟩
  let g : Fin 6 → W | 0 => w₀ | 1 => w₁ | 2 => w₂ | 3 => w₃ | 4 => w₄ | 5 => w₅
  let edgeIdx : Fin 5 → Fin 6 × Fin 6
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 4) | 4 => (4, 5)
  have hψ_val : ∀ k : Fin 5, (ψ k).1 = s(g (edgeIdx k).1, g (edgeIdx k).2) := by
    intro k; fin_cases k <;>
      first | exact congrArg Subtype.val ha_eq | exact congrArg Subtype.val hb_eq
            | exact congrArg Subtype.val hc_eq | exact congrArg Subtype.val hd_eq
            | exact congrArg Subtype.val hf_eq
  have hadj_k : ∀ k : Fin 5, g (edgeIdx k).1 ≠ g (edgeIdx k).2 := fun k ↦ by
    have h := (ψ k).2; rw [hψ_val k, mem_edgeSet] at h; exact h.ne
  have hstar : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → (edgeIdx k₁).1 = (edgeIdx k₂).1 →
      g (edgeIdx k₁).2 ≠ g (edgeIdx k₂).2 := fun k₁ k₂ hk h1 h2 ↦
    ψ.injective.ne hk (Subtype.ext ((hψ_val k₁).trans (by rw [h1, h2]; exact (hψ_val k₂).symm)))
  have hdisj_k : ∀ (k₁ k₂ : Fin 5) (i j : Fin 6), k₁ ≠ k₂ → ¬ eg0L1Graph.Adj k₁ k₂ →
      (i = (edgeIdx k₁).1 ∨ i = (edgeIdx k₁).2) →
      (j = (edgeIdx k₂).1 ∨ j = (edgeIdx k₂).2) → g i ≠ g j := by
    intro k₁ k₂ i j hk hn hi hj heq
    refine hn ((hadj_iff k₁ k₂).mp (lineGraph_adj_iff_exists.mpr ⟨ψ.injective.ne hk, g i, ?_, ?_⟩))
    · rw [hψ_val k₁, Sym2.mem_iff]; rcases hi with rfl | rfl <;> simp
    · rw [hψ_val k₂, heq, Sym2.mem_iff]; rcases hj with rfl | rfl <;> simp
  have hinj_lt : ∀ i j : Fin 6, i < j → g i ≠ g j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · exact hadj_k 0
    · exact hadj_k 1
    · exact hadj_k 2
    · exact hdisj_k 1 3 0 4 (by decide) (by decide) (.inl rfl) (.inr rfl)
    · exact hdisj_k 1 4 0 5 (by decide) (by decide) (.inl rfl) (.inr rfl)
    · exact hstar 0 1 (by decide) rfl
    · exact hstar 0 2 (by decide) rfl
    · exact hadj_k 3
    · exact hdisj_k 0 4 1 5 (by decide) (by decide) (.inr rfl) (.inr rfl)
    · exact hstar 1 2 (by decide) rfl
    · exact hdisj_k 1 3 2 4 (by decide) (by decide) (.inr rfl) (.inr rfl)
    · exact hdisj_k 1 4 2 5 (by decide) (by decide) (.inr rfl) (.inr rfl)
    · exact hdisj_k 2 3 3 4 (by decide) (by decide) (.inr rfl) (.inr rfl)
    · exact hdisj_k 2 4 3 5 (by decide) (by decide) (.inr rfl) (.inr rfl)
    · exact hadj_k 4
  have hinj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ hinj_lt i j h hij) fun h ↦ hinj_lt j i h hij.symm
  have hend_range : ∀ {x y : W}, H.Adj x y → y ∈ Set.range g := fun {x y} hxy ↦ by
    obtain ⟨k, hk⟩ := ψ.surjective ⟨s(x, y), hxy⟩
    have hm : y ∈ s(g (edgeIdx k).1, g (edgeIdx k).2) :=
      (hψ_val k).symm.trans (congrArg Subtype.val hk) ▸ Sym2.mem_mk_right x y
    rcases Sym2.mem_iff.mp hm with rfl | rfl <;> exact ⟨_, rfl⟩
  have hsurj : Function.Surjective g := fun z ↦ by
    have hwalk : ∀ {u v : W}, H.Walk u v → u ∈ Set.range g → v ∈ Set.range g := by
      intro u v p; induction p with
      | nil => exact id
      | @cons _ _ _ hxy _ ih => exact fun _ ↦ ih (hend_range hxy)
    exact hwalk (hH (g 0) z).some ⟨0, rfl⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun {i j} ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := ψ.surjective ⟨s(g i, g j), hij⟩
    have hpair : s(g i, g j) = s(g (edgeIdx k).1, g (edgeIdx k).2) :=
      (congrArg Subtype.val hk).symm.trans (hψ_val k)
    simp only [Sym2.eq_iff, hinj.eq_iff] at hpair
    fin_cases k <;> rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first | exact hw₀₁ | exact hw₀₁.symm | exact hw₀₂ | exact hw₀₂.symm
            | exact hw₀₃ | exact hw₀₃.symm | exact hw₁₄ | exact hw₁₄.symm
            | exact hw₄₅ | exact hw₄₅.symm

private lemma iso_eg0L1Graph_of_five_verts {G : SimpleGraph V} (hconn : G.Connected)
    {vxy v v' u u' : V} (hn0 : ∀ z, G.Adj vxy z ↔ z = v ∨ z = v' ∨ z = u)
    (hn1 : ∀ z, G.Adj v z ↔ z = vxy ∨ z = v') (hn2 : ∀ z, G.Adj v' z ↔ z = vxy ∨ z = v)
    (hn3 : ∀ z, G.Adj u z ↔ z = vxy ∨ z = u') (hn4 : ∀ z, G.Adj u' z ↔ z = u)
    (h01 : vxy ≠ v) (h02 : vxy ≠ v') (h03 : vxy ≠ u) (h04 : vxy ≠ u')
    (h12 : v ≠ v') (h13 : v ≠ u) (h14 : v ≠ u')
    (h23 : v' ≠ u) (h24 : v' ≠ u') (h34 : u ≠ u') : Nonempty (G ≃g eg0L1Graph) := by
  classical
  let g : Fin 5 → V | 0 => vxy | 1 => v | 2 => v' | 3 => u | 4 => u'
  have hinj : Function.Injective g := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [g] at h <;>
      first | rfl | exact (h01 h).elim | exact (h02 h).elim | exact (h03 h).elim
            | exact (h04 h).elim | exact (h12 h).elim | exact (h13 h).elim | exact (h14 h).elim
            | exact (h23 h).elim | exact (h24 h).elim | exact (h34 h).elim
            | exact (h01 h.symm).elim | exact (h02 h.symm).elim | exact (h03 h.symm).elim
            | exact (h04 h.symm).elim | exact (h12 h.symm).elim | exact (h13 h.symm).elim
            | exact (h14 h.symm).elim | exact (h23 h.symm).elim | exact (h24 h.symm).elim
            | exact (h34 h.symm).elim
  have hstep : ∀ {i : Fin 5} {z : V}, G.Adj (g i) z → z ∈ Set.range g := by
    intro i z hadj; fin_cases i
    · rcases (hn0 z).mp hadj with rfl | rfl | rfl <;>
        first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · rcases (hn1 z).mp hadj with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩
    · rcases (hn2 z).mp hadj with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
    · rcases (hn3 z).mp hadj with rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩
    · rw [(hn4 z).mp hadj]; exact ⟨3, rfl⟩
  have hsurj : Function.Surjective g := fun z ↦ by
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ Set.range g → b ∈ Set.range g := by
      intro a b p; induction p with
      | nil => exact id
      | @cons _ _ _ hxy _ ih => rintro ⟨i, rfl⟩; exact ih (hstep hxy)
    exact hwalk (hconn (g 0) z).some ⟨0, rfl⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun {i j} ↦ ?_⟩⟩
  change G.Adj (g i) (g j) ↔ eg0L1Graph.Adj i j
  fin_cases i
  · change G.Adj vxy _ ↔ _; rw [hn0]; change (_ = g 1 ∨ _ = g 2 ∨ _ = g 3) ↔ _
    simp only [hinj.eq_iff]; revert j; decide
  · change G.Adj v _ ↔ _; rw [hn1]; change (_ = g 0 ∨ _ = g 2) ↔ _
    simp only [hinj.eq_iff]; revert j; decide
  · change G.Adj v' _ ↔ _; rw [hn2]; change (_ = g 0 ∨ _ = g 1) ↔ _
    simp only [hinj.eq_iff]; revert j; decide
  · change G.Adj u _ ↔ _; rw [hn3]; change (_ = g 0 ∨ _ = g 4) ↔ _
    simp only [hinj.eq_iff]; revert j; decide
  · change G.Adj u' _ ↔ _; rw [hn4]; change _ = g 3 ↔ _; simp only [hinj.eq_iff]; revert j; decide

private lemma share_even_case_iv_claw [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u₀ u₁ vy : V} (hu₀₁ : G.Adj u₀ u₁) (hz : G.Adj u₀ z)
    (hz_odd : Odd (G.degree z)) (hz_ev : ∀ {q}, G.Adj z q → Even (G.degree q))
    (hnbr_u₁ : ∀ q, G.Adj u₁ q ↔ q = vy ∨ q = u₀) (hzvy : z ≠ vy) (hgt : 1 < G.degree z)
    (ex ey : G.edgeSet) (hcx : IsCriticalEdge G ex.1) (hcy : IsCriticalEdge G ey.1)
    (hmem : ∀ {e w : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, w) →
      e = ⟨s(u₀, u₁), hu₀₁⟩ ∨ e = ex ∨ e = ey) : ¬ G.IsClawFree := by
  refine claw_of_odd_deg_gt_one_even_nbrs hz_odd hgt hz.symm hz_ev
    fun {p q} _ hp hq _ _ hnc_pq _ hcl ↦ ?_
  have hnu₁ : ∀ r, G.Adj z r → r ≠ u₁ := fun r hr hru₁ ↦ by
    rcases (hnbr_u₁ z).mp (hru₁ ▸ hr.symm) with h1 | h1
    · exact hzvy h1
    · exact hz.ne (h1 ▸ rfl)
  rcases hmem hcl with h | h | h
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hnu₁ q hq h2
    · exact hnu₁ p hp h1
  · exact hnc_pq (isCriticalEdge_mk_of_eq h hcx)
  · exact hnc_pq (isCriticalEdge_mk_of_eq h hcy)

private lemma share_even_opp_even [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcardG : 4 ≤ (criticalEdges G).card) {v v' vx vy : V}
    (hvv' : G.Adj v v') (hvx : G.Adj v vx) (hvy : G.Adj v' vy)
    (hv_even : Even (G.degree v)) (hv'_even : Even (G.degree v'))
    (ha_nc : IsNonCriticalEdge G s(v, v'))
    (hx_crit : IsCriticalEdge G s(v, vx)) (hy_crit : IsCriticalEdge G s(v', vy))
    (hmem_axy : ∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
      e = ⟨s(v, v'), hvv'⟩ ∨ e = ⟨s(v, vx), hvx⟩ ∨ e = ⟨s(v', vy), hvy⟩) :
    ¬ G.IsClawFree ∨ Nonempty (G ≃g eg0Graph.lineGraph) := by
  have hvx_odd : Odd (G.degree vx) := by
    by_contra hno; exact not_odd_of_even hv_even
      ((isCriticalEdge_mk_iff.mp hx_crit).2.mpr (Nat.not_odd_iff_even.mp hno))
  have hvy_odd : Odd (G.degree vy) := by
    by_contra hno; exact not_odd_of_even hv'_even
      ((isCriticalEdge_mk_iff.mp hy_crit).2.mpr (Nat.not_odd_iff_even.mp hno))
  have hnbr_v : ∀ z, G.Adj v z ↔ z = vx ∨ z = v' :=
    adj_iff_pair_of_crit_nonCrit hvx hvv' hx_crit ha_nc fun hz h1 h2 _ hw ↦ by
      rcases hmem_axy hw with h | h | h <;>
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        first | exact h2 e2 | exact h1 e2 | exact hz.ne e2.symm | exact hvv'.ne e1
  have hnbr_v' : ∀ z, G.Adj v' z ↔ z = vy ∨ z = v :=
    adj_iff_pair_of_crit_nonCrit hvy hvv'.symm hy_crit
      (by rw [Sym2.eq_swap]; exact ha_nc) fun hz h1 h2 _ hw ↦ by
      rcases hmem_axy hw with h | h | h <;>
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        first | exact h2 e2 | exact h1 e2 | exact hz.ne e2.symm | exact hvv'.ne e1.symm
  have hodd_nbr_ev : ∀ {p r q : V}, G.Adj p r → IsCriticalEdge G s(p, r) →
      Odd (G.degree r) → G.Adj r q → Even (G.degree q) := fun {p r q} hpr hcr hr_odd hq ↦ by
    by_contra hno
    have hnc_q : IsNonCriticalEdge G s(r, q) :=
      isNonCriticalEdge_mk_iff.mpr ⟨hq, ⟨fun _ ↦ Nat.not_even_iff_odd.mp hno, fun _ ↦ hr_odd⟩⟩
    rcases hmem_axy (criticalEdge_lineGraph_of_adj_nonCritical hpr hq hcr hnc_q) with h | h | h
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact not_odd_of_even (h1 ▸ hv_even) hr_odd
      · exact not_odd_of_even (h1 ▸ hv'_even) hr_odd
    · exact hnc_q.2 (isCriticalEdge_mk_of_eq h hx_crit)
    · exact hnc_q.2 (isCriticalEdge_mk_of_eq h hy_crit)
  have hvx_nbr_even : ∀ {q : V}, G.Adj vx q → Even (G.degree q) := hodd_nbr_ev hvx hx_crit hvx_odd
  have hvy_nbr_even : ∀ {q : V}, G.Adj vy q → Even (G.degree q) := hodd_nbr_ev hvy hy_crit hvy_odd
  by_cases hvxy : vx ≠ vy
  · left
    by_cases hdx : 1 < G.degree vx
    · exact share_even_case_iv_claw hvv' hvx hvx_odd hvx_nbr_even hnbr_v' hvxy hdx
        ⟨s(v, vx), hvx⟩ ⟨s(v', vy), hvy⟩ hx_crit hy_crit hmem_axy
    · by_cases hdy : 1 < G.degree vy
      · refine share_even_case_iv_claw hvv'.symm hvy hvy_odd hvy_nbr_even hnbr_v hvxy.symm hdy
          ⟨s(v, vx), hvx⟩ ⟨s(v', vy), hvy⟩ hx_crit hy_crit fun hz ↦ ?_
        have hswap : (⟨s(v', v), hvv'.symm⟩ : G.edgeSet) = ⟨s(v, v'), hvv'⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hmem_axy hz
      · exfalso
        have hdeg_vx : G.degree vx = 1 := by
          have := one_le_deg hvx.symm; rcases hvx_odd with ⟨k, hk⟩; omega
        have hdeg_vy : G.degree vy = 1 := by
          have := one_le_deg hvy.symm; rcases hvy_odd with ⟨k, hk⟩; omega
        obtain ⟨_, -, huniq_x⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_vx
        obtain ⟨_, -, huniq_y⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_vy
        have hnbr_vx : ∀ q, G.Adj vx q → q = v := fun q hq ↦
          (huniq_x q hq).trans (huniq_x v hvx.symm).symm
        have hnbr_vy : ∀ q, G.Adj vy q → q = v' := fun q hq ↦
          (huniq_y q hq).trans (huniq_y v' hvy.symm).symm
        have hsub_edges : criticalEdges G ⊆ {s(v, vx), s(v, v'), s(v', vy)} := fun e he ↦ by
          have heG := (mem_criticalEdges_iff.mp he).1
          induction e using Sym2.ind with | _ p q =>
            rw [mem_edgeSet] at heG
            have hstep4 : ∀ {a b : V}, a ∈ ({vx, v, v', vy} : Set V) → G.Adj a b →
                b ∈ ({vx, v, v', vy} : Set V) ∧
                  s(a, b) ∈ ({s(v, vx), s(v, v'), s(v', vy)} : Finset (Sym2 V)) := by
              rintro a b (rfl | rfl | rfl | rfl) hr
              · rw [hnbr_vx b hr]; simp [Sym2.eq_swap]
              · rcases (hnbr_v b).mp hr with rfl | rfl <;> simp [Sym2.eq_swap]
              · rcases (hnbr_v' b).mp hr with rfl | rfl <;> simp [Sym2.eq_swap]
              · rw [hnbr_vy b hr]; simp [Sym2.eq_swap]
            have hclosed : ∀ {a b : V}, G.Walk a b →
                a ∈ ({vx, v, v', vy} : Set V) → b ∈ ({vx, v, v', vy} : Set V) := by
              intro a b w; induction w with
              | nil => exact id
              | cons hr _ ih => exact fun ha ↦ ih (hstep4 ha hr).1
            exact (hstep4 (hclosed (hconn v p).some (by simp)) heG).2
        have hle3 := (Finset.card_le_card hsub_edges).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _))
        simp only [Finset.card_singleton] at hle3; omega
  · push Not at hvxy; subst hvxy
    obtain ⟨u, hu_adj, hu_v, hu_v'⟩ :=
      exists_third_neighbor_of_odd_degree hvx_odd hvx.symm hvy.symm hvv'.ne
    have hu_even : Even (G.degree u) := hvx_nbr_even hu_adj
    have hu_crit : IsCriticalEdge G s(vx, u) :=
      isCriticalEdge_mk_iff.mpr ⟨hu_adj, ⟨fun _ ↦ hu_even, fun _ ↦ hvx_odd⟩⟩
    have hu_nbr_odd : ∀ {q : V}, G.Adj u q → Odd (G.degree q) := fun {q} hq ↦ by
      by_contra hno
      have hnc_uq : IsNonCriticalEdge G s(u, q) := isNonCriticalEdge_mk_iff.mpr
        ⟨hq, ⟨fun h ↦ absurd h (not_odd_of_even hu_even), fun h ↦ absurd h hno⟩⟩
      have hcl := criticalEdge_lineGraph_of_adj_nonCritical hu_adj hq hu_crit hnc_uq
      rw [Sym2.eq_swap] at hcl
      rcases hmem_axy hcl with h | h | h <;>
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        first | exact hu_v h2 | exact hu_v' h2 | exact hu_adj.ne h2.symm
    obtain ⟨u', hu'_adj, hu'_vx⟩ := exists_second_neighbor_of_even_degree hu_even hu_adj.symm
    have hu'_odd : Odd (G.degree u') := hu_nbr_odd hu'_adj
    have hu'_v : u' ≠ v := fun h ↦ not_odd_of_even (h ▸ hv_even) hu'_odd
    have hu'_v' : u' ≠ v' := fun h ↦ not_odd_of_even (h ▸ hv'_even) hu'_odd
    have huu'_crit : IsCriticalEdge G s(u, u') := isCriticalEdge_mk_iff.mpr
      ⟨hu'_adj, ⟨fun h ↦ absurd h (not_odd_of_even hu_even),
        fun h ↦ absurd hu'_odd (not_odd_of_even h)⟩⟩
    have hu'_nbr_even : ∀ {q : V}, G.Adj u' q → Even (G.degree q) :=
      hodd_nbr_ev hu'_adj huu'_crit hu'_odd
    have hcard3 : ({v, v', u} : Finset V).card = 3 := by
      simp [Finset.card_insert_of_notMem, hvv'.ne, hu_v.symm, hu_v'.symm]
    by_cases hdvx : 3 < G.degree vx
    · left
      obtain ⟨w, hw_adj, hw_not⟩ := exists_adj_notMem_of_card_lt (G := G) (v := vx)
        (hcard3.symm ▸ hdvx)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
      have hc_vxv : IsCriticalEdge G s(vx, v) := by rw [Sym2.eq_swap]; exact hx_crit
      refine not_isClawFree_of_two_critical_and_third hvx.symm hu_adj hw_adj
        hu_v.symm (Ne.symm hw_not.1) (Ne.symm hw_not.2.2) hc_vxv hu_crit
        fun {p q} _ hp hq _ hcl ↦ ?_
      have hev_pq : ∀ r, r = v ∨ r = u ∨ r = w → Even (G.degree r) ∧ r ≠ v' := by
        rintro r (rfl | rfl | rfl)
        · exact ⟨hv_even, hvv'.ne⟩
        · exact ⟨hu_even, hu_v'⟩
        · exact ⟨hvx_nbr_even hw_adj, hw_not.2.1⟩
      have hnc_pq : ¬ IsCriticalEdge G s(p, q) := fun hc ↦
        not_odd_of_even (hev_pq p hp).1 ((isCriticalEdge_mk_iff.mp hc).2.mpr (hev_pq q hq).1)
      rcases hmem_axy hcl with h | h | h
      · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hev_pq q hq).2 h2
        · exact (hev_pq p hp).2 h1
      · exact hnc_pq (isCriticalEdge_mk_of_eq h hx_crit)
      · exact hnc_pq (isCriticalEdge_mk_of_eq h hy_crit)
    · by_cases hdu : 2 < G.degree u
      · left
        obtain ⟨w, hw_adj, hw_not⟩ := exists_adj_notMem_of_card_lt (G := G) (v := u)
          ((Finset.card_pair hu'_vx.symm).symm ▸ hdu)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        have hc_uvx : IsCriticalEdge G s(u, vx) := by rw [Sym2.eq_swap]; exact hu_crit
        refine not_isClawFree_of_two_critical_and_third hu_adj.symm hu'_adj hw_adj
          hu'_vx.symm (Ne.symm hw_not.1) (Ne.symm hw_not.2) hc_uvx huu'_crit
          fun {p q} _ hp hq _ hcl ↦ ?_
        have hodd_r : ∀ r, r = vx ∨ r = u' ∨ r = w → Odd (G.degree r) := by
          rintro r (rfl | rfl | rfl) <;>
            first | exact hvx_odd | exact hu'_odd | exact hu_nbr_odd hw_adj
        have hnc_pq : ¬ IsCriticalEdge G s(p, q) := fun hc ↦
          not_odd_of_even ((isCriticalEdge_mk_iff.mp hc).2.mp (hodd_r p hp)) (hodd_r q hq)
        rcases hmem_axy hcl with h | h | h
        · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact not_odd_of_even (h1 ▸ hv_even) (hodd_r p hp)
          · exact not_odd_of_even (h1 ▸ hv'_even) (hodd_r p hp)
        · exact hnc_pq (isCriticalEdge_mk_of_eq h hx_crit)
        · exact hnc_pq (isCriticalEdge_mk_of_eq h hy_crit)
      · by_cases hdu' : 1 < G.degree u'
        · left
          refine claw_of_odd_deg_gt_one_even_nbrs hu'_odd hdu' hu'_adj.symm hu'_nbr_even
            fun {p q} _ hp hq _ _ hnc_pq _ hcl ↦ ?_
          have hnot_v : ∀ r, G.Adj u' r → r ≠ v := fun r hr hrv ↦
            ((hnbr_v u').mp (hrv ▸ hr.symm)).elim hu'_vx hu'_v'
          rcases hmem_axy hcl with h | h | h
          · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hnot_v p hp h1
            · exact hnot_v q hq h2
          · exact hnc_pq (isCriticalEdge_mk_of_eq h hx_crit)
          · exact hnc_pq (isCriticalEdge_mk_of_eq h hy_crit)
        · right
          have hsub0 : ({v, v', u} : Finset V) ⊆ G.neighborFinset vx := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simpa [mem_neighborFinset] using
              (by first | exact hvx.symm | exact hvy.symm | exact hu_adj)
          have hnbr0 : G.neighborFinset vx = {v, v', u} :=
            (Finset.eq_of_subset_of_card_le hsub0
              (by rw [card_neighborFinset_eq_degree, hcard3]; omega)).symm
          have hnbr3 := neighborFinset_eq_pair hu_adj.symm hu'_adj hu'_vx.symm hdu
          have hdeg_u' : G.degree u' = 1 := by
            have := one_le_deg hu'_adj.symm; rcases hu'_odd with ⟨k, hk⟩; omega
          obtain ⟨_, -, huniq4⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_u'
          obtain ⟨φ₀⟩ := iso_eg0L1Graph_of_five_verts hconn
            (fun z ↦ by rw [← mem_neighborFinset, hnbr0]; simp) hnbr_v hnbr_v'
            (fun z ↦ by rw [← mem_neighborFinset, hnbr3]; simp)
            (fun z ↦ ⟨fun hz ↦ (huniq4 z hz).trans (huniq4 u hu'_adj.symm).symm,
              fun h ↦ h ▸ hu'_adj.symm⟩)
            hvx.ne.symm hvy.ne.symm hu_adj.ne hu'_vx.symm
            hvv'.ne hu_v.symm hu'_v.symm hu_v'.symm hu'_v'.symm hu'_adj.ne
          exact ⟨φ₀.trans eg0L1GraphIsoLineGraph⟩

/-- **Shared even endpoint** (`lem:share-even`): if `G` is connected, `L(G)` has no Euler path,
`L^2(G)` has an Euler path, and the two critical edges of `L(G)` share an even-degree vertex of
`L(G)`, then either `G` is not claw-free or `G ≃g eg0Graph.lineGraph`; consequently any connected
graph `H` with `H.lineGraph ≃g G` satisfies `H ≃g eg0Graph`. -/
theorem lemma_share_even [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn1 : ¬ HasEulerPath G.lineGraph)
    (h2 : HasEulerPath (iterLineGraph G 2))
    (hshare : ∃ a ∈ evenVertices G.lineGraph, ∀ c ∈ criticalEdges G.lineGraph, a ∈ c) :
    (¬ G.IsClawFree ∨ Nonempty (G ≃g eg0Graph.lineGraph)) ∧
      ∀ {W : Type v} (H : SimpleGraph W), H.Connected →
        Nonempty (H.lineGraph ≃g G) → Nonempty (H ≃g eg0Graph) := by
  have hmain : ¬ G.IsClawFree ∨ Nonempty (G ≃g eg0Graph.lineGraph) := by
    have hcard := (observation_four_oddVertices_of_not_hasEulerPath_lineGraph G hconn hn1 h2).2.2
    have hcardG := four_le_card_criticalEdges_of_not_hasEulerPath_lineGraph G hconn hn1 h2
    obtain ⟨a, ha_even, ha_all⟩ := hshare
    have ha_nc : IsNonCriticalEdge G a.1 :=
      ⟨a.2, fun hc ↦ not_odd_of_even (mem_evenVertices_iff.mp ha_even)
        (mem_oddVertices_iff.mp ((observation_odd_degree_lineGraph_iff_critical a).mpr hc))⟩
    obtain ⟨x, y, hxy, hc1, hc2, hmem_axy⟩ :=
      exists_pair_of_share_criticalEdges_lineGraph hcard ha_all
    have hx_info := (observation_criticalEdge_lineGraph_iff a x).mp hc1
    have hy_info := (observation_criticalEdge_lineGraph_iff a y).mp hc2
    have hx_crit : IsCriticalEdge G x.1 := by
      rw [Sym2.eq_swap] at hc1
      exact ((observation_criticalEdge_lineGraph_iff x a).mp hc1).2.mpr ha_nc
    have hy_crit : IsCriticalEdge G y.1 := by
      rw [Sym2.eq_swap] at hc2
      exact ((observation_criticalEdge_lineGraph_iff y a).mp hc2).2.mpr ha_nc
    rcases exists_same_parity_of_isNonCriticalEdge a ha_nc with
      ⟨v, v', hvv', hv_odd, hv'_odd, rfl⟩ | ⟨v, v', hvv', hv_even, hv'_even, rfl⟩
    · have hopp_odd_false : ∀ {u₀ u₁ ux uy : V} (hu₀₁ : G.Adj u₀ u₁)
          (hux : G.Adj u₀ ux) (huy : G.Adj u₁ uy), Odd (G.degree u₀) → ux ≠ u₁ →
          IsNonCriticalEdge G s(u₀, u₁) → IsCriticalEdge G s(u₀, ux) →
          (∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
            e = ⟨s(u₀, u₁), hu₀₁⟩ ∨ e = ⟨s(u₀, ux), hux⟩ ∨ e = ⟨s(u₁, uy), huy⟩) → False := by
        intro u₀ u₁ ux uy hu₀₁ hux huy hu₀_odd hux_u₁ hnc_a hcx hmem
        obtain ⟨u, hu_adj, hu_ux, hu_u₁⟩ :=
          exists_third_neighbor_of_odd_degree hu₀_odd hux hu₀₁ hux_u₁
        obtain ⟨z, hz⟩ := lemma_always_critical hux hu₀₁ hu_adj hcx hnc_a hu_ux hu_u₁
        rcases hmem hz with h | h | h <;>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first | exact hu_u₁ h2 | exact hu_ux h2 | exact hu_adj.ne h2.symm | exact hu₀₁.ne h1
      have hsame_odd_claw : ∀ {u₀ u₁ ux uy : V} (hu₀₁ : G.Adj u₀ u₁)
          (hux : G.Adj u₀ ux) (huy : G.Adj u₀ uy), ux ≠ u₁ → uy ≠ u₁ → ux ≠ uy →
          IsCriticalEdge G s(u₀, ux) → IsCriticalEdge G s(u₀, uy) →
          (∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
            e = ⟨s(u₀, u₁), hu₀₁⟩ ∨ e = ⟨s(u₀, ux), hux⟩ ∨ e = ⟨s(u₀, uy), huy⟩) →
          ¬ G.IsClawFree := by
        intro u₀ u₁ ux uy hu₀₁ hux huy hux1 huy1 huxy hcx hcy hmem
        refine not_isClawFree_of_two_critical_and_third hux huy hu₀₁ huxy hux1 huy1 hcx hcy
          fun {p q} _ hp hq _ hcl ↦ ?_
        have hnu₀ : ∀ r, r = ux ∨ r = uy ∨ r = u₁ → r ≠ u₀ := by
          rintro r (rfl | rfl | rfl) <;>
            first | exact hux.ne.symm | exact huy.ne.symm | exact hu₀₁.ne.symm
        rcases hmem hcl with h | h | h <;>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          first | exact hnu₀ p hp h1 | exact hnu₀ q hq h2
      rcases lineGraph_adj_mk_cases hvv' hx_info.1 with
          ⟨vx, hvx, hvx_v', rfl⟩ | ⟨vx, hvx, hvx_v, rfl⟩ <;>
        rcases lineGraph_adj_mk_cases hvv' hy_info.1 with
          ⟨vy, hvy, hvy_v', rfl⟩ | ⟨vy, hvy, hvy_v, rfl⟩
      · exact .inl (hsame_odd_claw hvv' hvx hvy hvx_v' hvy_v'
          (fun h ↦ hxy (by subst h; rfl)) hx_crit hy_crit hmem_axy)
      · exact (hopp_odd_false hvv' hvx hvy hv_odd hvx_v' ha_nc hx_crit hmem_axy).elim
      · exact (hopp_odd_false hvv' hvy hvx hv_odd hvy_v' ha_nc hy_crit fun hz ↦
          (hmem_axy hz).elim .inl fun h ↦ h.elim (.inr ∘ .inr) (.inr ∘ .inl)).elim
      · refine .inl (hsame_odd_claw hvv'.symm hvx hvy hvx_v hvy_v
          (fun h ↦ hxy (by subst h; rfl)) hx_crit hy_crit fun hz ↦ ?_)
        have hswap : (⟨s(v', v), hvv'.symm⟩ : G.edgeSet) = ⟨s(v, v'), hvv'⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hmem_axy hz
    · have hsame_even_false : ∀ {u₀ u₁ ux uy : V} (hu₀₁ : G.Adj u₀ u₁)
          (hux : G.Adj u₀ ux) (huy : G.Adj u₀ uy), Even (G.degree u₀) →
          ux ≠ u₁ → uy ≠ u₁ → ux ≠ uy → IsNonCriticalEdge G s(u₀, u₁) →
          IsCriticalEdge G s(u₀, ux) →
          (∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
            e = ⟨s(u₀, u₁), hu₀₁⟩ ∨ e = ⟨s(u₀, ux), hux⟩ ∨ e = ⟨s(u₀, uy), huy⟩) → False := by
        intro u₀ u₁ ux uy hu₀₁ hux huy hu₀_ev hux1 huy1 huxy hnc_a hcx hmem
        obtain ⟨u, hu_adj, hu_ux, hu_u₁, hu_uy⟩ :=
          exists_fourth_neighbor_of_even_degree hu₀_ev hux hu₀₁ huy hux1 huxy huy1.symm
        obtain ⟨z, hz⟩ := lemma_always_critical hux hu₀₁ hu_adj hcx hnc_a hu_ux hu_u₁
        rcases hmem hz with h | h | h <;>
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          first | exact hu_u₁ h2 | exact hu_ux h2 | exact hu_uy h2 | exact hu_adj.ne h2.symm
      rcases lineGraph_adj_mk_cases hvv' hx_info.1 with
          ⟨vx, hvx, hvx_v', rfl⟩ | ⟨vx, hvx, hvx_v, rfl⟩ <;>
        rcases lineGraph_adj_mk_cases hvv' hy_info.1 with
          ⟨vy, hvy, hvy_v', rfl⟩ | ⟨vy, hvy, hvy_v, rfl⟩
      · exact (hsame_even_false hvv' hvx hvy hv_even hvx_v' hvy_v'
          (fun h ↦ hxy (by subst h; rfl)) ha_nc hx_crit hmem_axy).elim
      · exact share_even_opp_even hconn hcardG hvv' hvx hvy hv_even hv'_even
          ha_nc hx_crit hy_crit hmem_axy
      · exact share_even_opp_even hconn hcardG hvv' hvy hvx hv_even hv'_even ha_nc hy_crit hx_crit
          fun hz ↦ (hmem_axy hz).elim .inl fun h ↦ h.elim (.inr ∘ .inr) (.inr ∘ .inl)
      · refine (hsame_even_false hvv'.symm hvx hvy hv'_even hvx_v hvy_v
          (fun h ↦ hxy (by subst h; rfl)) (by rw [Sym2.eq_swap]; exact ha_nc) hx_crit
          fun hz ↦ ?_).elim
        have hswap : (⟨s(v', v), hvv'.symm⟩ : G.edgeSet) = ⟨s(v, v'), hvv'⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hmem_axy hz
  refine ⟨hmain, fun H hH ⟨φ⟩ ↦ hmain.elim
    (fun hncf ↦ (hncf (φ.isClawFree_iff.mp (isClawFree_lineGraph H))).elim)
    fun ⟨ψ⟩ ↦ iso_eg0Graph_of_lineGraph_iso hH (φ.trans ψ)⟩

private lemma edge_mk_ne_of_ne {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v)
    (huw : G.Adj u w) (hvw : v ≠ w) : (⟨s(u, v), huv⟩ : G.edgeSet) ≠ ⟨s(u, w), huw⟩ := fun h ↦
  (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ hvw h'.2) fun h' ↦ huv.ne h'.2.symm

private lemma matching_pair_props [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : (criticalEdges G.lineGraph).card = 2)
    {a x : G.edgeSet} {c₂ : Sym2 G.edgeSet}
    (hc₁ : IsCriticalEdge G.lineGraph s(a, x)) (hc₂ : IsCriticalEdge G.lineGraph c₂)
    (ha_not : a ∉ c₂) (hx_not : x ∉ c₂)
    (ha_crit : IsCriticalEdge G a.1) (hx_nc : IsNonCriticalEdge G x.1) :
    ∃ (v va vx : V) (hva : G.Adj v va) (hvx : G.Adj v vx),
      Even (G.degree v) ∧ Odd (G.degree va) ∧ Even (G.degree vx) ∧ va ≠ vx ∧
      a = ⟨s(v, va), hva⟩ ∧ x = ⟨s(v, vx), hvx⟩ ∧
      (∀ u, G.Adj v u → u = va ∨ u = vx) ∧
      ¬ G.Adj va vx ∧ (∀ w, G.Adj va w → Even (G.degree w)) := by
  have hc_ne : s(a, x) ≠ c₂ := fun h ↦ ha_not (h ▸ Sym2.mem_mk_left a x)
  have hno_ax : ∀ {z e : G.edgeSet}, (e = a ∨ e = x) → z ≠ a → z ≠ x →
      ¬ IsCriticalEdge G.lineGraph s(z, e) := fun {z e} he hza hzx hcl ↦ by
    rcases criticalEdge_lineGraph_eq_or_eq hcard hc₁ hc₂ hc_ne hcl with h | h
    · exact (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left z e)).elim hza hzx
    · exact he.elim (fun h' ↦ ha_not ((h' ▸ h) ▸ Sym2.mem_mk_right z a))
        fun h' ↦ hx_not ((h' ▸ h) ▸ Sym2.mem_mk_right z x)
  have hadj_ax := ((observation_criticalEdge_lineGraph_iff a x).mp hc₁).1
  obtain ⟨vo, ve, hvoe, hvo_odd, hve_even, rfl⟩ := exists_odd_even_of_isCriticalEdge a ha_crit
  rcases lineGraph_adj_mk_cases hvoe hadj_ax with ⟨vx, hvx, hvx_ve, rfl⟩ | ⟨vx, hvx, hvx_vo, rfl⟩
  · exfalso
    obtain ⟨u, hu_adj, hu_ve, hu_vx⟩ :=
      exists_third_neighbor_of_odd_degree hvo_odd hvoe hvx hvx_ve.symm
    have hzu_ne_a := edge_mk_ne_of_ne hu_adj hvoe hu_ve
    have hzu_ne_x := edge_mk_ne_of_ne hu_adj hvx hu_vx
    by_cases hzu_c : IsCriticalEdge G s(vo, u)
    · exact hno_ax (.inr rfl) hzu_ne_a hzu_ne_x
        (observation_critical_and_nonCritical_adj hu_adj hvx hzu_c hx_nc).2
    · have hcl := (observation_critical_and_nonCritical_adj hvoe hu_adj ha_crit ⟨hu_adj, hzu_c⟩).2
      rw [Sym2.eq_swap] at hcl; exact hno_ax (.inl rfl) hzu_ne_a hzu_ne_x hcl
  · have hvx_even : Even (G.degree vx) := Nat.not_odd_iff_even.mp
      (mt (isNonCriticalEdge_mk_iff.mp hx_nc).2.mpr (not_odd_of_even hve_even))
    have ha_swap : (⟨s(vo, ve), hvoe⟩ : G.edgeSet) = ⟨s(ve, vo), hvoe.symm⟩ :=
      Subtype.ext Sym2.eq_swap
    have hc_ve : IsCriticalEdge G s(ve, vo) := by rw [Sym2.eq_swap]; exact ha_crit
    refine ⟨ve, vo, vx, hvoe.symm, hvx, hve_even, hvo_odd, hvx_even, hvx_vo.symm, ha_swap, rfl,
      fun u hu ↦ ?_, fun hadj_vovx ↦ ?_, fun w hw ↦ ?_⟩
    · refine (adj_iff_pair_of_crit_nonCrit hvoe.symm hvx hc_ve hx_nc
        (fun {z} hz h1 h2 _ hcl ↦ ?_) u).mp hu
      have hzu_ne_a : (⟨s(ve, z), hz⟩ : G.edgeSet) ≠ ⟨s(vo, ve), hvoe⟩ :=
        ha_swap ▸ edge_mk_ne_of_ne hz hvoe.symm h1
      have hzu_ne_x := edge_mk_ne_of_ne hz hvx h2
      rw [Sym2.eq_swap] at hcl
      rcases criticalEdge_lineGraph_eq_or_eq hcard hc₁ hc₂ hc_ne hcl with h | h
      · exact (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right _ _)).elim hzu_ne_a hzu_ne_x
      · by_cases hzu_c : IsCriticalEdge G s(ve, z)
        · exact hno_ax (.inr rfl) hzu_ne_a hzu_ne_x
            (observation_critical_and_nonCritical_adj hz hvx hzu_c hx_nc).2
        · have hcl' :=
            (observation_critical_and_nonCritical_adj hvoe.symm hz hc_ve ⟨hz, hzu_c⟩).2
          rw [← ha_swap, Sym2.eq_swap] at hcl'; exact hno_ax (.inl rfl) hzu_ne_a hzu_ne_x hcl'
    · have hz_crit : IsCriticalEdge G s(vx, vo) := isCriticalEdge_mk_iff.mpr
        ⟨hadj_vovx.symm, ⟨fun h ↦ absurd h (not_odd_of_even hvx_even),
          fun h ↦ absurd hvo_odd (not_odd_of_even h)⟩⟩
      have hx_nc' : IsNonCriticalEdge G s(vx, ve) := by rw [Sym2.eq_swap]; exact hx_nc
      have hcl :=
        (observation_critical_and_nonCritical_adj hadj_vovx.symm hvx.symm hz_crit hx_nc').2
      have hx_swap : (⟨s(vx, ve), hvx.symm⟩ : G.edgeSet) = ⟨s(ve, vx), hvx⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hx_swap] at hcl
      have hz_ne_a : (⟨s(vx, vo), hadj_vovx.symm⟩ : G.edgeSet) ≠ ⟨s(vo, ve), hvoe⟩ := fun h ↦
        (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ hvx_vo h'.1)
          fun h' ↦ hvx.ne h'.1.symm
      exact hno_ax (.inr rfl) hz_ne_a
        (fun h ↦ hx_nc.2 (isCriticalEdge_mk_of_eq h.symm hz_crit)) hcl
    · by_contra hno
      have hz_nc : IsNonCriticalEdge G s(vo, w) :=
        isNonCriticalEdge_mk_iff.mpr ⟨hw, ⟨fun _ ↦ Nat.not_even_iff_odd.mp hno, fun _ ↦ hvo_odd⟩⟩
      have hcl := criticalEdge_lineGraph_of_adj_nonCritical hvoe.symm hw hc_ve hz_nc
      rw [← ha_swap] at hcl
      have hz_ne_x : (⟨s(vo, w), hw⟩ : G.edgeSet) ≠ ⟨s(ve, vx), hvx⟩ := fun h ↦
        (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
          (fun h' ↦ not_odd_of_even (h'.1 ▸ hve_even) hvo_odd)
          fun h' ↦ not_odd_of_even (h'.1 ▸ hvx_even) hvo_odd
      exact hno_ax (.inl rfl) (fun h ↦ hz_nc.2 (isCriticalEdge_mk_of_eq h ha_crit)) hz_ne_x hcl

private lemma matching_claw_branch [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ uo ux w₀ wo wy : V}
    (huo : G.Adj u₀ uo) (hux : G.Adj u₀ ux) (hwo : G.Adj w₀ wo) (hwy : G.Adj w₀ wy)
    (hca : IsCriticalEdge G s(u₀, uo)) (hcb : IsCriticalEdge G s(w₀, wo))
    (huo_odd : Odd (G.degree uo)) (huo_ev : ∀ {q}, G.Adj uo q → Even (G.degree q))
    (hn_uox : ¬ G.Adj uo ux) (hn_woy : ¬ G.Adj wo wy) (hwy_ev : Even (G.degree wy))
    (hnw₀ : ∀ q, G.Adj w₀ q → q = wo ∨ q = wy)
    (hm4 : ∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
      e = ⟨s(u₀, uo), huo⟩ ∨ e = ⟨s(u₀, ux), hux⟩ ∨
      e = ⟨s(w₀, wo), hwo⟩ ∨ e = ⟨s(w₀, wy), hwy⟩)
    (hgt : 1 < G.degree uo) : ¬ G.IsClawFree := by
  refine claw_of_odd_deg_gt_one_even_nbrs huo_odd hgt huo.symm huo_ev
    fun {p q} _ hp_adj hq_adj _ _ hnc_pq _ hcl ↦ ?_
  rcases hm4 hcl with h | h | h | h
  · exact hnc_pq (isCriticalEdge_mk_of_eq h hca)
  · exact (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun h' ↦ hn_uox (h'.2 ▸ hq_adj))
      fun h' ↦ hn_uox (h'.1 ▸ hp_adj)
  · exact hnc_pq (isCriticalEdge_mk_of_eq h hcb)
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hnw₀ uo (h1 ▸ hp_adj).symm with rfl | rfl
      · exact hn_woy (h2 ▸ hq_adj)
      · exact not_odd_of_even hwy_ev huo_odd
    · rcases hnw₀ uo (h2 ▸ hq_adj).symm with rfl | rfl
      · exact hn_woy (h1 ▸ hp_adj)
      · exact not_odd_of_even hwy_ev huo_odd

/-- **Disjoint critical edges** (`lem:matching-edges`): if `G` is connected, `L(G)` has no Euler
path, `L^2(G)` has an Euler path, and the two critical edges of `L(G)` share no endpoint, then `G`
contains an induced claw (`¬ G.IsClawFree`) and hence is not the line graph of any graph `H`. -/
theorem lemma_matching_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn1 : ¬ HasEulerPath G.lineGraph)
    (h2 : HasEulerPath (iterLineGraph G 2))
    (hdisj : ∀ c₁ ∈ criticalEdges G.lineGraph, ∀ c₂ ∈ criticalEdges G.lineGraph,
      c₁ ≠ c₂ → ∀ e : G.edgeSet, ¬ (e ∈ c₁ ∧ e ∈ c₂)) :
    ¬ G.IsClawFree ∧ ∀ {W : Type v} (H : SimpleGraph W), IsEmpty (H.lineGraph ≃g G) := by
  have hncf : ¬ G.IsClawFree := by
    have hcard := (observation_four_oddVertices_of_not_hasEulerPath_lineGraph G hconn hn1 h2).2.2
    have hcardG := four_le_card_criticalEdges_of_not_hasEulerPath_lineGraph G hconn hn1 h2
    obtain ⟨c₁, c₂, hne12, hpair⟩ := Finset.card_eq_two.mp hcard
    have hc₁_mem : c₁ ∈ criticalEdges G.lineGraph := by simp [hpair]
    have hc₂_mem : c₂ ∈ criticalEdges G.lineGraph := by simp [hpair]
    have hc₁ := mem_criticalEdges_iff.mp hc₁_mem; have hc₂ := mem_criticalEdges_iff.mp hc₂_mem
    have hdecomp : ∀ {c : Sym2 G.edgeSet}, IsCriticalEdge G.lineGraph c →
        ∃ p q : G.edgeSet, c = s(p, q) ∧ IsCriticalEdge G p.1 ∧ IsNonCriticalEdge G q.1 := by
      intro c hc
      obtain ⟨p, q, _, hp_odd, _, heq⟩ := exists_odd_even_of_isCriticalEdge ⟨c, hc.1⟩ hc
      have hval : c = s(p, q) := congrArg Subtype.val heq
      have hp_crit := (observation_odd_degree_lineGraph_iff_critical p).mp
        (mem_oddVertices_iff.mpr hp_odd)
      exact ⟨p, q, hval, hp_crit,
        ((observation_criticalEdge_lineGraph_iff p q).mp (hval ▸ hc)).2.mp hp_crit⟩
    obtain ⟨a, x, hc₁_eq, ha_crit, hx_nc⟩ := hdecomp hc₁
    obtain ⟨b, y, hc₂_eq, hb_crit, hy_nc⟩ := hdecomp hc₂
    have hdisj12 := hdisj c₁ hc₁_mem c₂ hc₂_mem hne12
    rw [hc₁_eq] at hc₁ hne12 hdisj12; rw [hc₂_eq] at hc₂ hne12 hdisj12
    obtain ⟨v, va, vx, hva, hvx, hv_ev, hva_odd, hvx_ev, _, rfl, rfl, hnbr_v, hnadj_a, hva_ev⟩ :=
      matching_pair_props hcard hc₁ hc₂
        (fun hm ↦ hdisj12 a ⟨Sym2.mem_mk_left _ _, hm⟩)
        (fun hm ↦ hdisj12 x ⟨Sym2.mem_mk_right _ _, hm⟩) ha_crit hx_nc
    obtain ⟨v', vb, vy, hvb, hvy, _, hvb_odd, hvy_ev, _, rfl, rfl, hnbr_v', hnadj_b, hvb_ev⟩ :=
      matching_pair_props hcard hc₂ hc₁
        (fun hm ↦ hdisj12 b ⟨hm, Sym2.mem_mk_left _ _⟩)
        (fun hm ↦ hdisj12 y ⟨hm, Sym2.mem_mk_right _ _⟩) hb_crit hy_nc
    have hmem4 : ∀ {e z : G.edgeSet}, IsCriticalEdge G.lineGraph s(e, z) →
        e = ⟨s(v, va), hva⟩ ∨ e = ⟨s(v, vx), hvx⟩ ∨
        e = ⟨s(v', vb), hvb⟩ ∨ e = ⟨s(v', vy), hvy⟩ := fun hz ↦ by
      rcases mem_of_isCriticalEdge_lineGraph hcard hc₁ hc₂ hne12 hz with hm | hm
      · exact (Sym2.mem_iff.mp hm).elim .inl (.inr ∘ .inl)
      · exact (Sym2.mem_iff.mp hm).elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr)
    by_cases hdva : 1 < G.degree va
    · exact matching_claw_branch hva hvx hvb hvy ha_crit hb_crit hva_odd (fun h ↦ hva_ev _ h)
        hnadj_a hnadj_b hvy_ev hnbr_v' hmem4 hdva
    · by_cases hdvb : 1 < G.degree vb
      · exact matching_claw_branch hvb hvy hva hvx hb_crit ha_crit hvb_odd (fun h ↦ hvb_ev _ h)
          hnadj_b hnadj_a hvx_ev hnbr_v
          (fun hz ↦ (hmem4 hz).elim (.inr ∘ .inr ∘ .inl) fun h ↦
            h.elim (.inr ∘ .inr ∘ .inr) fun h' ↦ h'.elim .inl (.inr ∘ .inl)) hdvb
      · exfalso
        have hdeg_va : G.degree va = 1 := by
          have := one_le_deg hva.symm; rcases hva_odd with ⟨k, hk⟩; omega
        have hdeg_vb : G.degree vb = 1 := by
          have := one_le_deg hvb.symm; rcases hvb_odd with ⟨k, hk⟩; omega
        let D : Set V := {va, vb}
        let S : Finset (Sym2 V) := {s(v, va), s(v', vb)}
        refine false_of_deadEnd_and_extra_criticalEdge hconn hcardG D S
          (by rintro (rfl | rfl) <;>
                first | exact not_odd_of_even hv_ev hva_odd | exact not_odd_of_even hv_ev hvb_odd)
          hvx hx_nc ((Finset.card_insert_le _ _).trans (by simp)) ?_ ?_ ?_ ?_
        · rintro z₁ z₂ hz (rfl | rfl)
          · obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_va
            rw [(huniq z₂ hz).trans (huniq v hva.symm).symm]; simp [S, Sym2.eq_swap]
          · obtain ⟨_, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_vb
            rw [(huniq z₂ hz).trans (huniq v' hvb.symm).symm]; simp [S, Sym2.eq_swap]
        · intro q₁ q₂ hm
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
          rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [D]
        · intro p₁ p₂ p hp hp₁ hp₂ w hw; rintro (rfl | rfl)
          · exact notMem_support_isPath_of_degree_eq_one hp hdeg_va
              (fun h ↦ hp₁ (by simp [D, h])) (fun h ↦ hp₂ (by simp [D, h])) hw
          · exact notMem_support_isPath_of_degree_eq_one hp hdeg_vb
              (fun h ↦ hp₁ (by simp [D, h])) (fun h ↦ hp₂ (by simp [D, h])) hw
        · intro r₁ r₂ r₃ hr₁₂ hr₁₃ hrcrit hrnotS hrnc
          rcases hmem4 (observation_critical_and_nonCritical_adj hr₁₂ hr₁₃ hrcrit hrnc).2 with
            h | h | h | h
          · rw [show s(r₁, r₂) = s(v, va) from congrArg Subtype.val h] at hrnotS
            exact hrnotS (Finset.mem_insert_self _ _)
          · exact hx_nc.2 (isCriticalEdge_mk_of_eq h.symm hrcrit)
          · rw [show s(r₁, r₂) = s(v', vb) from congrArg Subtype.val h] at hrnotS
            exact hrnotS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact hy_nc.2 (isCriticalEdge_mk_of_eq h.symm hrcrit)
  exact ⟨hncf, fun H ↦ ⟨fun φ ↦ hncf (φ.isClawFree_iff.mp (isClawFree_lineGraph H))⟩⟩

/-- **Characterization of `EG_0` via Euler paths** (`thm:euler-EG1`): for a finite connected graph
`H`, if `L^2(H)` has no Euler path while `L^3(H)` has an Euler path, then `H ≃g eg0Graph`. -/
theorem theorem_euler_eg0 {W : Type v} [Finite W] (H : SimpleGraph W)
    (hconn : H.Connected) (hn2 : ¬ HasEulerPath (iterLineGraph H 2))
    (h3 : HasEulerPath (iterLineGraph H 3)) : Nonempty (H ≃g eg0Graph) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hne3 := (hasEulerPath_iff_card_oddVertices_eq_two.mp h3).1.nonempty
  have hne1 : Nonempty H.edgeSet := by
    obtain ⟨⟨e₂, _⟩⟩ := hne3; induction e₂ using Sym2.ind with | _ e₁ _ =>
      induction e₁.1 using Sym2.ind with | _ e₀ _ => exact ⟨e₀⟩
  have hconnG : H.lineGraph.Connected := @connected_lineGraph W H hconn hne1
  have hn1G : ¬ HasEulerPath H.lineGraph.lineGraph := hn2
  have h2G : HasEulerPath (iterLineGraph H.lineGraph 2) := h3
  obtain ⟨c₁, c₂, _, hpair⟩ := Finset.card_eq_two.mp
    (observation_four_oddVertices_of_not_hasEulerPath_lineGraph H.lineGraph hconnG hn1G h2G).2.2
  by_cases hcommon : ∃ e : H.lineGraph.edgeSet, e ∈ c₁ ∧ e ∈ c₂
  · obtain ⟨e, he1, he2⟩ := hcommon
    have hall : ∀ c ∈ criticalEdges H.lineGraph.lineGraph, e ∈ c := fun c hc ↦ by
      rw [hpair] at hc
      exact (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ he1) fun h ↦ Finset.mem_singleton.mp h ▸ he2
    by_cases hodd : Odd (H.lineGraph.lineGraph.degree e)
    · exact ((lemma_share_odd H.lineGraph hconnG hn1G h2G
        ⟨e, mem_oddVertices_iff.mpr hodd, hall⟩).2 H).elim Iso.refl
    · exact (lemma_share_even H.lineGraph hconnG hn1G h2G
        ⟨e, mem_evenVertices_iff.mpr (Nat.not_odd_iff_even.mp hodd), hall⟩).2 H hconn ⟨Iso.refl⟩
  · push Not at hcommon
    have hdisj : ∀ d₁ ∈ criticalEdges H.lineGraph.lineGraph,
        ∀ d₂ ∈ criticalEdges H.lineGraph.lineGraph, d₁ ≠ d₂ →
          ∀ e : H.lineGraph.edgeSet, ¬ (e ∈ d₁ ∧ e ∈ d₂) := by
      intro d₁ hd₁ d₂ hd₂ hd12 e ⟨he1, he2⟩
      rw [hpair] at hd₁ hd₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
        first | exact hd12 rfl | exact hcommon e he1 he2 | exact hcommon e he2 he1
    exact ((lemma_matching_edges H.lineGraph hconnG hn1G h2G hdisj).2 H).elim Iso.refl

end EulerPathTools

end Papers.arxiv_2602_09585
