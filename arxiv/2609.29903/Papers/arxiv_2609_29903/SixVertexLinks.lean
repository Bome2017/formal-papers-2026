module

/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import Papers.arxiv_2609_29903.ForbiddenGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2609_29903.BipartiteBounds

/-!
# Six-Vertex High-Density Subhypergraphs and External Link Estimates for $F^-_{4,3}$

This module classifies `6`-vertex induced `3`-uniform subhypergraphs with at least `19` hyperedges
and proves the local link and pair-extension bounds around both configurations for $F^-_{4,3}$-free
`3`-uniform hypergraphs (`arXiv:2609.29903v1`):

1. **Six-vertex induced subhypergraphs with at least `19` hyperedges**:
   `isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le` shows that any `6`-element vertex set
   spanning at least `19` hyperedges is either complete ($K_6^{(3)}$) or splits into two disjoint
   `3`-element parts $A \cup B$ missing only the single triple $A$ ($K_6^{(3)} \setminus \{A\}$),
   and `embeds_complete_five_of_nineteen_le_card_induce` deduces an embedded $K_5^{(3)}$.
2. **External link bound around a complete six-set**:
   `card_linkEdges_le_ten_of_isCompleteSet_six` combines the six-vertex sparse-cut lemma on the
   missing-link graph with the core-outer $F^-_{4,3}$ weight bound to prove $|L(u, X)| \le 10$ for
   every external vertex $u \notin X$.
3. **External link bound, equality-case structure, and codegree estimates around
   $K_6^{(3)} \setminus \{A\}$**:
   `card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton` proves $|L(u, X)| \le 12$;
   `eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve` and
   `card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard` characterize equality by
   $L(u, X) = \binom{X}{2} \setminus \binom{A}{2}$;
   `coreWeight_pair_le_three_of_linkEdges_eq_sdiff` bounds the common extensions in $X$ of two
   external equality-case vertices by `3`; and `card_linkEdges_le_ten_of_linkEdges_eq_sdiff` proves
   $|L(z, X)| \le 10$ whenever $z$ forms hyperedges with an equality-case vertex $u$ across all six
   vertices of $X$.

## Main declarations

- `TauCeti.UniformHypergraph.isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le`,
  `TauCeti.UniformHypergraph.embeds_complete_five_of_nineteen_le_card_induce`
- `TauCeti.UniformHypergraph.card_linkEdges_le_ten_of_isCompleteSet_six`
- `TauCeti.UniformHypergraph.card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton`,
  `TauCeti.UniformHypergraph.eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve`,
  `TauCeti.UniformHypergraph.card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard`,
  `TauCeti.UniformHypergraph.coreWeight_pair_le_three_of_linkEdges_eq_sdiff`,
  `TauCeti.UniformHypergraph.card_linkEdges_le_ten_of_linkEdges_eq_sdiff`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{lem:six-links}`: `card_linkEdges_le_ten_of_isCompleteSet_six`,
  `card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton`,
  `coreWeight_pair_le_three_of_linkEdges_eq_sdiff`,
  `card_linkEdges_le_ten_of_linkEdges_eq_sdiff`.
- `\label{eq:equality-link}`: `eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve`,
  `card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard`.
- `\label{sec:proof}` (`\label{lem:engine}` and `\label{lem:bases}` six-set structure):
  `isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le`,
  `embeds_complete_five_of_nineteen_le_card_induce`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Six-vertex induced subhypergraphs with at least `19` hyperedges -/

/-- Every `6`-element vertex subset `Y` inducing at least `19` hyperedges of a `3`-uniform
hypergraph `H` is either complete in `H` or splits into disjoint `3`-element subsets `A` and `B`
with `(H.induce Y).edges = Y.powersetCard 3 \ {A}`. -/
theorem isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} (hY : #Y = 6) (h19 : 19 ≤ #(H.induce Y).edges) :
    H.IsCompleteSet Y ∨ ∃ A B : Finset V, Y = A ∪ B ∧ Disjoint A B ∧ #A = 3 ∧ #B = 3 ∧
      (H.induce Y).edges = Y.powersetCard 3 \ {A} := by
  have hsub : (H.induce Y).edges ⊆ Y.powersetCard 3 := fun e he ↦
    mem_powersetCard.mpr
      ⟨(mem_induce_edges_iff.mp he).2, H.edge_card e (mem_induce_edges_iff.mp he).1⟩
  have hpow : #(Y.powersetCard 3) = 20 := by rw [card_powersetCard, hY]; decide
  have hsdiff := card_sdiff_add_card_eq_card hsub
  rcases (by omega : #(Y.powersetCard 3 \ (H.induce Y).edges) = 0 ∨
      #(Y.powersetCard 3 \ (H.induce Y).edges) = 1) with h0 | h1
  · refine Or.inl (card_induce_edges_eq_choose_iff_isCompleteSet.mp ?_)
    rw [hY, show (6 : ℕ).choose 3 = 20 by decide]; omega
  · rcases card_eq_one.mp h1 with ⟨A, hA_eq⟩
    have hAmem : A ∈ Y.powersetCard 3 := (mem_sdiff.mp (hA_eq ▸ mem_singleton_self A)).1
    rcases mem_powersetCard.mp hAmem with ⟨hAY, hA3⟩
    have hB3 : #(Y \ A) = 3 := by have := card_sdiff_add_card_eq_card hAY; omega
    refine Or.inr ⟨A, Y \ A, (union_sdiff_of_subset hAY).symm, disjoint_sdiff_self_right,
      hA3, hB3, ?_⟩
    rw [← hA_eq, Finset.sdiff_sdiff_eq_self hsub]

/-- Any `3`-uniform hypergraph having a `6`-element vertex subset that induces at least `19`
hyperedges contains an embedded copy of `complete 3 (Fin 5)`. -/
theorem embeds_complete_five_of_nineteen_le_card_induce {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {Y : Finset V} (hY : #Y = 6) (h19 : 19 ≤ #(H.induce Y).edges) :
    (complete 3 (Fin 5)).Embeds H := by
  rcases isCompleteSet_or_exists_sdiff_singleton_of_nineteen_le hY h19 with
    hcomp | ⟨A, B, hYAB, _, hA3, _, hind⟩
  · rcases card_pos.mp (by omega : 0 < #Y) with ⟨y, hy⟩
    exact embeds_complete_iff_exists_isCompleteSet.mpr
      ⟨Y.erase y, by rw [card_erase_of_mem hy, hY], hcomp.mono (erase_subset y Y)⟩
  · rcases card_pos.mp (by omega : 0 < #A) with ⟨a, haA⟩
    have haY : a ∈ Y := hYAB ▸ mem_union_left B haA
    refine embeds_complete_iff_exists_isCompleteSet.mpr
      ⟨Y.erase a, by rw [card_erase_of_mem haY, hY], isCompleteSet_iff.mpr fun e he ↦ ?_⟩
    rcases mem_powersetCard.mp he with ⟨heS, he3⟩
    have he_ind : e ∈ (H.induce Y).edges := by
      rw [hind]
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heS.trans (erase_subset a Y), he3⟩,
        mem_singleton.not.mpr fun hEq ↦ notMem_erase a Y (heS (hEq ▸ haA))⟩
    exact (mem_induce_edges_iff.mp he_ind).1

/-! ### Pair-set simple graphs on `↥X` and complete six-set link bound -/

section PairSetGraph

private def pairSetGraph {V : Type*} [DecidableEq V] (X : Finset V)
    (ℱ : Finset (Finset V)) : SimpleGraph ↥X where
  Adj a b := a ≠ b ∧ ({a.1, b.1} : Finset V) ∈ ℱ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelPairSetGraphAdj {V : Type*} [DecidableEq V] (X : Finset V)
    (ℱ : Finset (Finset V)) : DecidableRel (pairSetGraph X ℱ).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ({a.1, b.1} : Finset V) ∈ ℱ))

private def sym2ToFinset {V : Type*} [DecidableEq V] {X : Finset V} : Sym2 ↥X → Finset V :=
  Sym2.lift ⟨fun a b ↦ ({a.1, b.1} : Finset V), fun a b ↦ by dsimp only; rw [pair_comm]⟩

private lemma card_pairSetGraph_edgeFinset {V : Type*} [DecidableEq V] {X : Finset V}
    {ℱ : Finset (Finset V)} (hℱ : ℱ ⊆ X.powersetCard 2) :
    #(pairSetGraph X ℱ).edgeFinset = #ℱ := by
  refine card_bij (fun e _ ↦ sym2ToFinset e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    exact (SimpleGraph.mem_edgeFinset.mp he).2
  · intro e₁ he₁ e₂ _ hEq
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hne₁ : a₁ ≠ b₁ := (SimpleGraph.mem_edgeFinset.mp he₁).1
    dsimp only [sym2ToFinset, Sym2.lift_mk] at hEq
    have ha₁ : a₁.1 ∈ ({a₂.1, b₂.1} : Finset V) := hEq ▸ mem_insert_self a₁.1 {b₁.1}
    have hb₁ : b₁.1 ∈ ({a₂.1, b₂.1} : Finset V) :=
      hEq ▸ mem_insert_of_mem (mem_singleton_self b₁.1)
    rw [Sym2.eq_iff]
    rcases mem_insert.mp ha₁ with ha | ha <;> rcases mem_insert.mp hb₁ with hb | hb
    · exact absurd (Subtype.ext (ha.trans hb.symm)) hne₁
    · exact Or.inl ⟨Subtype.ext ha, Subtype.ext (mem_singleton.mp hb)⟩
    · exact Or.inr ⟨Subtype.ext (mem_singleton.mp ha), Subtype.ext hb⟩
    · exact absurd (Subtype.ext ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)) hne₁
  · intro P hP
    rcases mem_powersetCard.mp (hℱ hP) with ⟨hPX, hP2⟩
    rcases card_eq_two.mp hP2 with ⟨x, y, hxy, rfl⟩
    let a : ↥X := ⟨x, hPX (mem_insert_self x {y})⟩
    let b : ↥X := ⟨y, hPX (mem_insert_of_mem (mem_singleton_self y))⟩
    exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr
      ⟨fun hEq ↦ hxy (congrArg Subtype.val hEq), hP⟩, rfl⟩

private lemma card_cutEdges_pair_eq_neighbor_sdiff {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {a b : W} (hab : a ≠ b) :
    #(G.cutEdges {a, b}) = #(G.neighborFinset a \ {b}) + #(G.neighborFinset b \ {a}) := by
  by_cases hadj : G.Adj a b
  · have h1 := card_sdiff_add_card_eq_card
      (singleton_subset_iff.mpr ((G.mem_neighborFinset a b).mpr hadj))
    have h2 := card_sdiff_add_card_eq_card
      (singleton_subset_iff.mpr ((G.mem_neighborFinset b a).mpr hadj.symm))
    have hc := G.card_cutEdges_pair_of_adj hadj
    rw [card_singleton, G.card_neighborFinset_eq_degree] at h1 h2; omega
  · have hb : b ∉ G.neighborFinset a := by simpa [G.mem_neighborFinset] using hadj
    have ha : a ∉ G.neighborFinset b := by
      simpa [G.mem_neighborFinset] using fun h : G.Adj b a ↦ hadj h.symm
    rw [G.card_cutEdges_pair_of_not_adj hab hadj, sdiff_singleton_eq_erase,
      erase_eq_of_notMem hb, sdiff_singleton_eq_erase, erase_eq_of_notMem ha,
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]

private lemma card_neighborFinset_sdiff_eq_coreWeight {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {X : Finset V} (u : V) (a b : ↥X) :
    #((pairSetGraph X (H.linkEdges u X)).neighborFinset a \ {b}) =
      H.coreWeight (X \ {a.1, b.1}) {a.1, u} := by
  rw [coreWeight_def]
  refine card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ hEq ↦ Subtype.ext hEq) ?_
  · intro w hw
    rcases mem_sdiff.mp hw with ⟨hw_nb, hwb⟩
    have hadj := ((pairSetGraph X (H.linkEdges u X)).mem_neighborFinset a w).mp hw_nb
    have he : insert u {a.1, w.1} ∈ H.edges := (mem_linkEdges_iff.mp hadj.2).2.2
    have hins : insert w.1 ({a.1, u} : Finset V) = insert u ({a.1, w.1} : Finset V) := by
      ext z; simp [or_left_comm, or_comm]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨w.2, ?_⟩, hins ▸ he⟩
    simp [Subtype.val_injective.ne hadj.1.symm,
      Subtype.val_injective.ne (mem_singleton.not.mp hwb)]
  · intro z hz
    rcases mem_filter.mp hz with ⟨hz_sd, he⟩
    rcases mem_sdiff.mp hz_sd with ⟨hzX, hz_not⟩
    simp only [mem_insert, mem_singleton, not_or] at hz_not
    let w : ↥X := ⟨z, hzX⟩
    have haw : a ≠ w := fun hEq ↦ hz_not.1 (congrArg Subtype.val hEq.symm)
    have hwb : w ≠ b := fun hEq ↦ hz_not.2 (congrArg Subtype.val hEq)
    have hins : insert u ({a.1, z} : Finset V) = insert z ({a.1, u} : Finset V) := by
      ext q; simp [or_left_comm, or_comm]
    have hlink : ({a.1, z} : Finset V) ∈ H.linkEdges u X :=
      mem_linkEdges_iff.mpr ⟨insert_subset a.2 (singleton_subset_iff.mpr hzX),
        card_pair (Ne.symm hz_not.1), hins ▸ he⟩
    exact ⟨w, mem_sdiff.mpr
      ⟨((pairSetGraph X (H.linkEdges u X)).mem_neighborFinset a w).mpr ⟨haw, hlink⟩,
        mem_singleton.not.mpr hwb⟩, rfl⟩

private lemma card_cutEdges_linkGraph_pair_eq {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {X : Finset V} (u : V) {a b : ↥X} (hab : a ≠ b) :
    #((pairSetGraph X (H.linkEdges u X)).cutEdges {a, b}) =
      H.coreWeight (X \ {a.1, b.1}) {a.1, u} + H.coreWeight (X \ {a.1, b.1}) {b.1, u} := by
  rw [card_cutEdges_pair_eq_neighbor_sdiff _ hab, card_neighborFinset_sdiff_eq_coreWeight,
    card_neighborFinset_sdiff_eq_coreWeight, pair_comm b.1 a.1]

private lemma card_cutEdges_linkGraph_pair_le_six {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X : Finset V} {u : V} {a b : ↥X}
    (hfree : ¬ f43Minus.Embeds H) (hX : #X = 6) (hu : u ∉ X) (hab : a ≠ b)
    (hcomp : H.IsCompleteSet (X \ {a.1, b.1}))
    (hext : ∀ w ∈ X \ {a.1, b.1}, insert w {a.1, b.1} ∈ H.edges) :
    #((pairSetGraph X (H.linkEdges u X)).cutEdges {a, b}) ≤ 6 := by
  let S : Finset V := X \ {a.1, b.1}
  have hab_val : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  have hS4 : #S = 4 := by
    rw [card_sdiff_of_subset (insert_subset a.2 (singleton_subset_iff.mpr b.2)),
      hX, card_pair hab_val]
  have hcw_ab : H.coreWeight S {a.1, b.1} = 4 := by
    rw [coreWeight_def, filter_true_of_mem hext, hS4]
  have hle10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS4 hcomp
    (by simp [S]) (by simp [S]) (fun h ↦ hu (sdiff_subset h)) hab_val
    (fun h ↦ hu (h ▸ a.2)) (fun h ↦ hu (h ▸ b.2))
  have hcut := card_cutEdges_linkGraph_pair_eq H u hab
  change #((pairSetGraph X (H.linkEdges u X)).cutEdges {a, b}) =
    H.coreWeight S {a.1, u} + H.coreWeight S {b.1, u} at hcut
  omega

private lemma degree_linkGraph_add_missing_eq_five {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {X : Finset V} (hX : #X = 6) (u : V) (x : ↥X) :
    (pairSetGraph X (H.linkEdges u X)).degree x +
      (pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)).degree x = 5 := by
  set G := pairSetGraph X (H.linkEdges u X)
  set M := pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)
  have hG : G.neighborFinset x =
      (univ.erase x).filter (fun w ↦ ({x.1, w.1} : Finset V) ∈ H.linkEdges u X) := by
    ext w; rw [G.mem_neighborFinset]
    simp only [G, pairSetGraph, mem_filter, mem_erase, mem_univ, and_true, ne_comm]
  have hM : M.neighborFinset x =
      (univ.erase x).filter (fun w ↦ ¬ ({x.1, w.1} : Finset V) ∈ H.linkEdges u X) := by
    ext w; rw [M.mem_neighborFinset, mem_filter, mem_erase]
    dsimp only [M, pairSetGraph]
    rw [mem_sdiff, mem_powersetCard]
    refine ⟨fun ⟨hne, _, hnot⟩ ↦ ⟨⟨hne.symm, mem_univ w⟩, hnot⟩,
      fun ⟨⟨hne, _⟩, hnot⟩ ↦ ⟨hne.symm, ⟨?_, ?_⟩, hnot⟩⟩
    · exact insert_subset x.2 (singleton_subset_iff.mpr w.2)
    · exact card_pair (Subtype.val_injective.ne hne.symm)
  rw [← G.card_neighborFinset_eq_degree, ← M.card_neighborFinset_eq_degree, hG, hM,
    card_filter_add_card_filter_not, card_erase_of_mem (mem_univ x), card_univ,
    Fintype.card_coe, hX]

private lemma card_cutEdges_linkGraph_add_missing_eq_eight {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {X : Finset V} (hX : #X = 6) (u : V) {a b : ↥X} (hab : a ≠ b) :
    #((pairSetGraph X (H.linkEdges u X)).cutEdges {a, b}) +
      #((pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)).cutEdges {a, b}) = 8 := by
  let G := pairSetGraph X (H.linkEdges u X)
  let M := pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)
  have hda := degree_linkGraph_add_missing_eq_five H hX u a
  have hdb := degree_linkGraph_add_missing_eq_five H hX u b
  by_cases hadj : G.Adj a b
  · have hnM : ¬ M.Adj a b := fun hMadj ↦ (mem_sdiff.mp hMadj.2).2 hadj.2
    have hcG := G.card_cutEdges_pair_of_adj hadj
    have hcM := M.card_cutEdges_pair_of_not_adj hab hnM
    dsimp only [G, M] at hcG hcM
    omega
  · have hnot_mem : ({a.1, b.1} : Finset V) ∉ H.linkEdges u X := fun hm ↦ hadj ⟨hab, hm⟩
    have hMadj : M.Adj a b := ⟨hab, mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset a.2 (singleton_subset_iff.mpr b.2),
        card_pair (Subtype.val_injective.ne hab)⟩, hnot_mem⟩⟩
    have hcG := G.card_cutEdges_pair_of_not_adj hab hadj
    have hcM := M.card_cutEdges_pair_of_adj hMadj
    dsimp only [G, M] at hcG hcM
    omega

/-- In an `f43Minus`-free `3`-uniform hypergraph `H`, every vertex `u ∉ X` outside a complete
`6`-element vertex subset `X` has `#(H.linkEdges u X) ≤ 10`. -/
theorem card_linkEdges_le_ten_of_isCompleteSet_six {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hcomp : H.IsCompleteSet X) (hu : u ∉ X) :
    #(H.linkEdges u X) ≤ 10 := by
  by_contra hgt
  have hpow : #(X.powersetCard 2) = 15 := by rw [card_powersetCard, hX]; decide
  have hsdiff := card_sdiff_add_card_eq_card (H.linkEdges_subset_powersetCard_two u X)
  have hMedges : #(pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)).edgeFinset ≤ 4 := by
    rw [card_pairSetGraph_edgeFinset sdiff_subset]; omega
  rcases (pairSetGraph X (X.powersetCard 2 \ H.linkEdges u X)).exists_pair_card_cutEdges_le_one
      (by rw [Fintype.card_coe, hX]) hMedges with ⟨P, hP2, hMcut⟩
  rcases card_eq_two.mp hP2 with ⟨a, b, hab, rfl⟩
  have hsum8 := card_cutEdges_linkGraph_add_missing_eq_eight H hX u hab
  have hGcut_le := card_cutEdges_linkGraph_pair_le_six hfree hX hu hab
    (hcomp.mono sdiff_subset) fun w hw ↦ by
      rcases mem_sdiff.mp hw with ⟨hwX, hwnot⟩
      exact hcomp.mem_edges (insert_subset hwX (insert_subset a.2 (singleton_subset_iff.mpr b.2)))
        (by rw [card_insert_of_notMem hwnot, card_pair (Subtype.val_injective.ne hab)])
  omega

end PairSetGraph

/-! ### Link bounds and equality-case characterization around $K_6^{(3)} \setminus \{A\}$ -/

section SixMinusOneLinks

private lemma disjoint_of_card_union_six {V : Type*} [DecidableEq V] {X A B : Finset V}
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3) : Disjoint A B := by
  have h := card_union_add_card_inter A B
  rw [← hXAB, hX, hA, hB] at h
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

private lemma mem_edges_of_subset_ne_missing {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A e : Finset V}
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A})
    (heX : e ⊆ X) (he3 : #e = 3) (hne : e ≠ A) : e ∈ H.edges :=
  (mem_induce_edges_iff.mp
    (hind ▸ mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heX, he3⟩, mem_singleton.not.mpr hne⟩)).1

private lemma isCompleteSet_sdiff_mixed_pair {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V}
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    #(X \ {a, b}) = 4 ∧ H.IsCompleteSet (X \ {a, b}) ∧
      (∀ w ∈ X \ {a, b}, insert w {a, b} ∈ H.edges) := by
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hab : a ≠ b := fun hEq ↦ disjoint_left.mp hdisj ha (hEq ▸ hb)
  have haX : a ∈ X := hXAB ▸ mem_union_left B ha
  have hbX : b ∈ X := hXAB ▸ mem_union_right A hb
  have hS4 : #(X \ {a, b}) = 4 := by
    rw [card_sdiff_of_subset (insert_subset haX (singleton_subset_iff.mpr hbX)), hX, card_pair hab]
  refine ⟨hS4, isCompleteSet_iff.mpr fun e he ↦ ?_, fun w hw ↦ ?_⟩
  · rcases mem_powersetCard.mp he with ⟨heS, he3⟩
    exact mem_edges_of_subset_ne_missing hind (heS.trans sdiff_subset) he3 fun hEq ↦
      (mem_sdiff.mp (heS (hEq ▸ ha))).2 (mem_insert_self a {b})
  · rcases mem_sdiff.mp hw with ⟨hwX, hwnot⟩
    exact mem_edges_of_subset_ne_missing hind
      (insert_subset hwX (insert_subset haX (singleton_subset_iff.mpr hbX)))
      (by rw [card_insert_of_notMem hwnot, card_pair hab])
      fun hEq ↦ disjoint_right.mp hdisj hb (hEq ▸ mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton_self b)))

private lemma card_powersetCard_two_sdiff_eq_twelve {V : Type*} [DecidableEq V] {X A : Finset V}
    (hX : #X = 6) (hAX : A ⊆ X) (hA : #A = 3) :
    #(X.powersetCard 2 \ A.powersetCard 2) = 12 := by
  rw [card_sdiff_of_subset (powersetCard_mono hAX), card_powersetCard, card_powersetCard, hX, hA]
  decide

private lemma mixed_pair_degree_le {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {X A B : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H) (hX : #X = 6) (hXAB : X = A ∪ B)
    (hA : #A = 3) (hB : #B = 3) (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X)
    {p : ↥X × ↥X} (hp : p ∈ A.subtype (· ∈ X) ×ˢ B.subtype (· ∈ X)) :
    (pairSetGraph X (H.linkEdges u X)).degree p.1 +
      (pairSetGraph X (H.linkEdges u X)).degree p.2 ≤
      6 + if (pairSetGraph X (H.linkEdges u X)).Adj p.1 p.2 then 2 else 0 := by
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  rcases mem_product.mp hp with ⟨hxA, hyB⟩
  have hxA' : p.1.1 ∈ A := mem_subtype.mp hxA
  have hyB' : p.2.1 ∈ B := mem_subtype.mp hyB
  have hxy : p.1 ≠ p.2 := fun hEq ↦ disjoint_left.mp hdisj hxA' (hEq ▸ hyB')
  rcases isCompleteSet_sdiff_mixed_pair hX hXAB hA hB hind hxA' hyB' with ⟨_, hcomp, hext⟩
  have hcut := card_cutEdges_linkGraph_pair_le_six hfree hX hu hxy hcomp hext
  let G := pairSetGraph X (H.linkEdges u X)
  by_cases hadj : G.Adj p.1 p.2
  · have hc := G.card_cutEdges_pair_of_adj hadj; simp only [G, hadj, ↓reduceIte] at hc ⊢; omega
  · have hc := G.card_cutEdges_pair_of_not_adj hxy hadj
    simp only [G, hadj, ↓reduceIte] at hc ⊢; omega

private lemma sum_mixed_pair_degree_eq {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    {X A B : Finset V} (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3) (u : V) :
    ∑ p ∈ A.subtype (· ∈ X) ×ˢ B.subtype (· ∈ X),
      ((pairSetGraph X (H.linkEdges u X)).degree p.1 +
        (pairSetGraph X (H.linkEdges u X)).degree p.2) = 6 * #(H.linkEdges u X) := by
  let G := pairSetGraph X (H.linkEdges u X)
  let A' : Finset ↥X := A.subtype (· ∈ X)
  let B' : Finset ↥X := B.subtype (· ∈ X)
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hdisj' : Disjoint A' B' := disjoint_left.mpr fun w hwA hwB ↦
    disjoint_left.mp hdisj (mem_subtype.mp hwA) (mem_subtype.mp hwB)
  have hunion' : A' ∪ B' = univ := Finset.ext fun ⟨w, hw⟩ ↦ by
    simp only [A', B', mem_union, mem_subtype, mem_univ, iff_true]
    exact mem_union.mp (hXAB ▸ hw)
  have hA'3 : #A' = 3 := by
    rw [card_subtype, filter_true_of_mem (fun z hz ↦ hXAB ▸ mem_union_left B hz), hA]
  have hB'3 : #B' = 3 := by
    rw [card_subtype, filter_true_of_mem (fun z hz ↦ hXAB ▸ mem_union_right A hz), hB]
  rw [sum_add_distrib, sum_product, sum_product]
  have h1 : (∑ x ∈ A', ∑ y ∈ B', G.degree (x, y).1) = 3 * ∑ x ∈ A', G.degree x := by
    calc (∑ x ∈ A', ∑ y ∈ B', G.degree (x, y).1)
        = ∑ x ∈ A', 3 * G.degree x := sum_congr rfl fun x _ ↦ by
            change (∑ y ∈ B', G.degree x) = _; rw [sum_const, hB'3, smul_eq_mul]
      _ = 3 * ∑ x ∈ A', G.degree x := (Finset.mul_sum A' _ 3).symm
  have h2 : (∑ x ∈ A', ∑ y ∈ B', G.degree (x, y).2) = 3 * ∑ y ∈ B', G.degree y := by
    change (∑ x ∈ A', ∑ y ∈ B', G.degree y) = _; rw [sum_const, hA'3, smul_eq_mul]
  have htot : (∑ x ∈ A', G.degree x) + (∑ y ∈ B', G.degree y) = 2 * #(H.linkEdges u X) := by
    rw [← sum_union hdisj', hunion', G.sum_degrees_eq_twice_card_edges,
      card_pairSetGraph_edgeFinset (H.linkEdges_subset_powersetCard_two u X)]
  change (∑ x ∈ A', ∑ y ∈ B', G.degree (x, y).1) + (∑ x ∈ A', ∑ y ∈ B', G.degree (x, y).2) = _
  omega

/-- If `X = A ∪ B` with `#X = 6`, `#A = #B = 3`, and `(H.induce X).edges = X.powersetCard 3 \ {A}`
in an `f43Minus`-free `3`-uniform hypergraph `H`, then `#(H.linkEdges u X) ≤ 12` for every
`u ∉ X`. -/
theorem card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X) :
    #(H.linkEdges u X) ≤ 12 := by
  let P := A.subtype (· ∈ X) ×ˢ B.subtype (· ∈ X)
  have hP9 : #P = 9 := by
    rw [card_product, card_subtype, card_subtype,
      filter_true_of_mem (fun z hz ↦ hXAB ▸ mem_union_left B hz),
      filter_true_of_mem (fun z hz ↦ hXAB ▸ mem_union_right A hz), hA, hB]
  have hsum_le : ∑ p ∈ P, ((pairSetGraph X (H.linkEdges u X)).degree p.1 +
      (pairSetGraph X (H.linkEdges u X)).degree p.2) ≤ 72 := by
    calc ∑ p ∈ P, ((pairSetGraph X (H.linkEdges u X)).degree p.1 +
            (pairSetGraph X (H.linkEdges u X)).degree p.2)
        ≤ ∑ _p ∈ P, 8 := sum_le_sum fun p hp ↦
            (mixed_pair_degree_le hfree hX hXAB hA hB hind hu hp).trans (by split_ifs <;> omega)
      _ = 72 := by rw [sum_const, hP9, smul_eq_mul]
  rw [sum_mixed_pair_degree_eq H hX hXAB hA hB u] at hsum_le
  omega

private lemma not_forall_degree_five_on_missing_triple {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X)
    (hdeg5 : ∀ x ∈ A.subtype (· ∈ X), (pairSetGraph X (H.linkEdges u X)).degree x = 5) :
    False := by
  let G := pairSetGraph X (H.linkEdges u X)
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hAX : A ⊆ X := hXAB ▸ subset_union_left
  have hBX : B ⊆ X := hXAB ▸ subset_union_right
  have hadj_all : ∀ x ∈ A, ∀ w ∈ X, x ≠ w → insert w {x, u} ∈ H.edges := fun x hxA w hwX hxw ↦ by
    let x' : ↥X := ⟨x, hAX hxA⟩
    let w' : ↥X := ⟨w, hwX⟩
    have hnb_sub : G.neighborFinset x' ⊆ univ.erase x' := fun z hz ↦
      mem_erase.mpr ⟨((G.mem_neighborFinset x' z).mp hz).ne', mem_univ z⟩
    have hnb_eq : G.neighborFinset x' = univ.erase x' := eq_of_subset_of_card_le hnb_sub <| by
      rw [card_erase_of_mem (mem_univ x'), card_univ, Fintype.card_coe, hX,
        G.card_neighborFinset_eq_degree, hdeg5 x' (mem_subtype.mpr hxA)]
    have hw_nb : w' ∈ G.neighborFinset x' :=
      hnb_eq ▸ mem_erase.mpr ⟨fun hEq ↦ hxw (congrArg Subtype.val hEq.symm), mem_univ w'⟩
    have he := (mem_linkEdges_iff.mp ((G.mem_neighborFinset x' w').mp hw_nb).2).2.2
    have hins : insert w ({x, u} : Finset V) = insert u ({x, w} : Finset V) := by
      ext q; simp [or_left_comm, or_comm]
    exact hins ▸ he
  rcases card_eq_three.mp hA with ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, hA_eq⟩
  have ha₁A : a₁ ∈ A := hA_eq ▸ mem_insert_self a₁ {a₂, a₃}
  have ha₂A : a₂ ∈ A := hA_eq ▸ mem_insert_of_mem (mem_insert_self a₂ {a₃})
  have ha₃A : a₃ ∈ A := hA_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self a₃))
  let S : Finset V := insert a₁ B
  have hS4 : #S = 4 := by rw [card_insert_of_notMem (disjoint_left.mp hdisj ha₁A), hB]
  have hSX : S ⊆ X := insert_subset (hAX ha₁A) hBX
  have ha₂S : a₂ ∉ S :=
    mem_insert.not.mpr (not_or.mpr ⟨ha₁₂.symm, disjoint_left.mp hdisj ha₂A⟩)
  have ha₃S : a₃ ∉ S :=
    mem_insert.not.mpr (not_or.mpr ⟨ha₁₃.symm, disjoint_left.mp hdisj ha₃A⟩)
  have huS : u ∉ S := fun h ↦ hu (hSX h)
  have hcompS : H.IsCompleteSet S := isCompleteSet_iff.mpr fun e he ↦ by
    rcases mem_powersetCard.mp he with ⟨heS, he3⟩
    exact mem_edges_of_subset_ne_missing hind (heS.trans hSX) he3 fun hEq ↦ ha₂S (heS (hEq ▸ ha₂A))
  have hcw₂₃ : 3 ≤ H.coreWeight S {a₂, a₃} := by
    rw [coreWeight_def]
    calc 3 = #B := hB.symm
      _ ≤ #(S.filter fun w ↦ insert w {a₂, a₃} ∈ H.edges) := by
          refine card_le_card fun b hbB ↦ mem_filter.mpr ⟨mem_insert_of_mem hbB, ?_⟩
          have hb_not : b ∉ ({a₂, a₃} : Finset V) := mem_insert.not.mpr (not_or.mpr
            ⟨fun h ↦ disjoint_right.mp hdisj hbB (h ▸ ha₂A),
              mem_singleton.not.mpr fun h ↦ disjoint_right.mp hdisj hbB (h ▸ ha₃A)⟩)
          exact mem_edges_of_subset_ne_missing hind
            (insert_subset (hBX hbB)
              (insert_subset (hAX ha₂A) (singleton_subset_iff.mpr (hAX ha₃A))))
            (by rw [card_insert_of_notMem hb_not, card_pair ha₂₃])
            fun hEq ↦ disjoint_right.mp hdisj hbB (hEq ▸ mem_insert_self b {a₂, a₃})
  have hcw₂u : H.coreWeight S {a₂, u} = 4 := by
    rw [coreWeight_def, filter_true_of_mem fun w hwS ↦
      hadj_all a₂ ha₂A w (hSX hwS) (fun hEq ↦ ha₂S (hEq ▸ hwS)), hS4]
  have hcw₃u : H.coreWeight S {a₃, u} = 4 := by
    rw [coreWeight_def, filter_true_of_mem fun w hwS ↦
      hadj_all a₃ ha₃A w (hSX hwS) (fun hEq ↦ ha₃S (hEq ▸ hwS)), hS4]
  have hle10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS4 hcompS ha₂S ha₃S huS
    ha₂₃ (fun h ↦ hu (h ▸ hAX ha₂A)) (fun h ↦ hu (h ▸ hAX ha₃A))
  omega

/-- If `X = A ∪ B` with `#X = 6`, `#A = #B = 3`, `(H.induce X).edges = X.powersetCard 3 \ {A}` in
an `f43Minus`-free `3`-uniform hypergraph `H`, and `#(H.linkEdges u X) = 12` for some `u ∉ X`,
then `H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2`. -/
theorem eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X)
    (h12 : #(H.linkEdges u X) = 12) :
    H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2 := by
  let G := pairSetGraph X (H.linkEdges u X)
  let A' : Finset ↥X := A.subtype (· ∈ X)
  let B' : Finset ↥X := B.subtype (· ∈ X)
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hAX : A ⊆ X := hXAB ▸ subset_union_left
  have hA'3 : #A' = 3 := by rw [card_subtype, filter_true_of_mem (fun _ hz ↦ hAX hz), hA]
  have hB'3 : #B' = 3 := by
    rw [card_subtype, filter_true_of_mem (fun _ hz ↦ hXAB ▸ mem_union_right A hz), hB]
  have hdisj' : Disjoint A' B' := disjoint_left.mpr fun w hwA hwB ↦
    disjoint_left.mp hdisj (mem_subtype.mp hwA) (mem_subtype.mp hwB)
  have hunion' : A' ∪ B' = univ := Finset.ext fun ⟨w, hw⟩ ↦ by
    simp only [A', B', mem_union, mem_subtype, mem_univ, iff_true]; exact mem_union.mp (hXAB ▸ hw)
  have hsum72 : ∑ p ∈ A' ×ˢ B', (G.degree p.1 + G.degree p.2) = 72 := by
    rw [sum_mixed_pair_degree_eq H hX hXAB hA hB u, h12]
  have hle8 : ∀ p ∈ A' ×ˢ B', G.degree p.1 + G.degree p.2 ≤ 8 := fun p hp ↦
    (mixed_pair_degree_le hfree hX hXAB hA hB hind hu hp).trans (by split_ifs <;> omega)
  have heq8 : ∀ x ∈ A', ∀ y ∈ B', G.degree x + G.degree y = 8 := fun x hxA y hyB ↦ by
    have hp₀ : (x, y) ∈ A' ×ˢ B' := mem_product.mpr ⟨hxA, hyB⟩
    by_contra hne8
    have hlt8 : G.degree x + G.degree y ≤ 7 := by
      have h0 := hle8 (x, y) hp₀; dsimp only at h0; omega
    have her : ∑ p ∈ (A' ×ˢ B').erase (x, y), (G.degree p.1 + G.degree p.2) ≤ 64 := by
      calc ∑ p ∈ (A' ×ˢ B').erase (x, y), (G.degree p.1 + G.degree p.2)
          ≤ ∑ _p ∈ (A' ×ˢ B').erase (x, y), 8 :=
            sum_le_sum fun p hp ↦ hle8 p (mem_of_mem_erase hp)
        _ = 64 := by rw [sum_const, card_erase_of_mem hp₀, card_product, hA'3, hB'3, smul_eq_mul]
    have hadd := add_sum_erase (A' ×ˢ B') (fun p ↦ G.degree p.1 + G.degree p.2) hp₀
    dsimp only at hadd; omega
  have hcross : ∀ x ∈ A', ∀ y ∈ B', G.Adj x y := fun x hxA y hyB ↦ by
    by_contra hnadj
    have hm := mixed_pair_degree_le hfree hX hXAB hA hB hind hu
      (p := (x, y)) (mem_product.mpr ⟨hxA, hyB⟩)
    change G.degree x + G.degree y ≤ 6 + if G.Adj x y then 2 else 0 at hm
    simp only [hnadj, ↓reduceIte] at hm
    have h8 := heq8 x hxA y hyB; omega
  have hB_sub_nb : ∀ x ∈ A', B' ⊆ G.neighborFinset x := fun x hxA y hyB ↦
    (G.mem_neighborFinset x y).mpr (hcross x hxA y hyB)
  rcases card_pos.mp (by omega : 0 < #A') with ⟨x₀, hx₀⟩
  rcases card_pos.mp (by omega : 0 < #B') with ⟨y₀, hy₀⟩
  have hx₀_ge : 3 ≤ G.degree x₀ := by
    rw [← G.card_neighborFinset_eq_degree, ← hB'3]; exact card_le_card (hB_sub_nb x₀ hx₀)
  have hx₀_le : G.degree x₀ ≤ 5 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset x₀ ⊆ univ.erase x₀ := fun z hz ↦
      mem_erase.mpr ⟨((G.mem_neighborFinset x₀ z).mp hz).ne', mem_univ z⟩
    exact (card_le_card hsub).trans_eq
      (by rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_coe, hX])
  rcases (by omega : G.degree x₀ = 3 ∨ G.degree x₀ = 4 ∨ G.degree x₀ = 5) with hd3 | hd4 | hd5
  · have hy5 : ∀ y ∈ B', G.degree y = 5 := fun y hy ↦ by linarith [heq8 x₀ hx₀ y hy]
    have hx3 : ∀ x ∈ A', G.degree x = 3 := fun x hx ↦ by linarith [heq8 x hx y₀ hy₀, hy5 y₀ hy₀]
    have hnbA_eq : ∀ x ∈ A', G.neighborFinset x = B' := fun x hx ↦
      (eq_of_subset_of_card_le (hB_sub_nb x hx)
        (by rw [hB'3, G.card_neighborFinset_eq_degree, hx3 x hx])).symm
    have hsub : H.linkEdges u X ⊆ X.powersetCard 2 \ A.powersetCard 2 := fun P hP ↦ by
      refine mem_sdiff.mpr ⟨H.linkEdges_subset_powersetCard_two u X hP, fun hPA ↦ ?_⟩
      rcases mem_powersetCard.mp hPA with ⟨hPA_sub, hP2⟩
      rcases card_eq_two.mp hP2 with ⟨a, b, hab, rfl⟩
      have haA : a ∈ A := hPA_sub (mem_insert_self a {b})
      have hbA : b ∈ A := hPA_sub (mem_insert_of_mem (mem_singleton_self b))
      let a' : ↥X := ⟨a, hAX haA⟩
      let b' : ↥X := ⟨b, hAX hbA⟩
      have hb_nb : b' ∈ G.neighborFinset a' :=
        (G.mem_neighborFinset a' b').mpr ⟨fun hEq ↦ hab (congrArg Subtype.val hEq), hP⟩
      rw [hnbA_eq a' (mem_subtype.mpr haA)] at hb_nb
      exact disjoint_left.mp hdisj hbA (mem_subtype.mp hb_nb)
    exact eq_of_subset_of_card_le hsub
      (by rw [card_powersetCard_two_sdiff_eq_twelve hX hAX hA, h12])
  · exfalso
    have hy4 : ∀ y ∈ B', G.degree y = 4 := fun y hy ↦ by linarith [heq8 x₀ hx₀ y hy]
    have hx4 : ∀ x ∈ A', G.degree x = 4 := fun x hx ↦ by linarith [heq8 x hx y₀ hy₀, hy4 y₀ hy₀]
    have hrow : ∀ x ∈ A', (∑ w ∈ A', if G.Adj x w then 1 else 0) = 1 := fun x hx ↦ by
      have hpart : G.neighborFinset x = (G.neighborFinset x ∩ A') ∪ (G.neighborFinset x ∩ B') := by
        rw [← inter_union_distrib_left, hunion', inter_univ]
      have hdisj_nb : Disjoint (G.neighborFinset x ∩ A') (G.neighborFinset x ∩ B') :=
        Disjoint.mono inter_subset_right inter_subset_right hdisj'
      have hB_eq : G.neighborFinset x ∩ B' = B' := inter_eq_right.mpr (hB_sub_nb x hx)
      have hdeg := hx4 x hx
      rw [← G.card_neighborFinset_eq_degree, hpart, card_union_of_disjoint hdisj_nb, hB_eq,
        hB'3] at hdeg
      have hfeq : A'.filter (G.Adj x) = G.neighborFinset x ∩ A' := by
        ext w; simp [G.mem_neighborFinset, and_comm]
      rw [← sum_filter, hfeq, ← card_eq_sum_ones]; omega
    have hsum3 : (∑ x ∈ A', ∑ w ∈ A', if G.Adj x w then 1 else 0) = 3 := by
      rw [sum_congr rfl hrow, sum_const, hA'3, smul_eq_mul]
    rcases card_eq_three.mp hA'3 with ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hA'_eq⟩
    have hn₁ : x₁ ∉ ({x₂, x₃} : Finset ↥X) :=
      mem_insert.not.mpr (not_or.mpr ⟨hx₁₂, mem_singleton.not.mpr hx₁₃⟩)
    have hn₂ : x₂ ∉ ({x₃} : Finset ↥X) := mem_singleton.not.mpr hx₂₃
    rw [hA'_eq, sum_insert hn₁, sum_insert hn₂, sum_singleton] at hsum3
    simp only [sum_insert hn₁, sum_insert hn₂, sum_singleton, SimpleGraph.irrefl, ↓reduceIte,
      G.adj_comm x₂ x₁, G.adj_comm x₃ x₁, G.adj_comm x₃ x₂] at hsum3
    omega
  · exfalso
    have hy3 : ∀ y ∈ B', G.degree y = 3 := fun y hy ↦ by linarith [heq8 x₀ hx₀ y hy]
    have hx5 : ∀ x ∈ A', G.degree x = 5 := fun x hx ↦ by linarith [heq8 x hx y₀ hy₀, hy3 y₀ hy₀]
    exact not_forall_degree_five_on_missing_triple hfree hX hXAB hA hB hind hu hx5

/-- Under the hypotheses `X = A ∪ B`, `#X = 6`, `#A = #B = 3`, and
`(H.induce X).edges = X.powersetCard 3 \ {A}` in an `f43Minus`-free `3`-uniform hypergraph `H`, a
vertex `u ∉ X` satisfies `#(H.linkEdges u X) = 12` if and only if
`H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2`. -/
theorem card_linkEdges_eq_twelve_iff_eq_sdiff_powersetCard {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X) :
    #(H.linkEdges u X) = 12 ↔ H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2 :=
  ⟨eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve hfree hX hXAB hA hB hind hu, fun hEq ↦ by
    rw [hEq, card_powersetCard_two_sdiff_eq_twelve hX (hXAB ▸ subset_union_left) hA]⟩

/-! ### Pair extensions and adjacent external links around $K_6^{(3)} \setminus \{A\}$ -/

private lemma coreWeight_sdiff_mixed_eq_four_of_linkEdges_eq_sdiff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u : V}
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hlu : H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2) {a b : V} (ha : a ∈ A)
    (hb : b ∈ B) : H.coreWeight (X \ {a, b}) {b, u} = 4 := by
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hab : a ≠ b := fun hEq ↦ disjoint_left.mp hdisj ha (hEq ▸ hb)
  have haX : a ∈ X := hXAB ▸ mem_union_left B ha
  have hbX : b ∈ X := hXAB ▸ mem_union_right A hb
  have hS4 : #(X \ {a, b}) = 4 := by
    rw [card_sdiff_of_subset (insert_subset haX (singleton_subset_iff.mpr hbX)), hX, card_pair hab]
  rw [coreWeight_def, filter_true_of_mem fun w hw ↦ ?_, hS4]
  rcases mem_sdiff.mp hw with ⟨hwX, hwnot⟩
  have hwb : w ≠ b := fun hEq ↦ hwnot (mem_insert_of_mem (mem_singleton.mpr hEq))
  have hmem_link : ({w, b} : Finset V) ∈ H.linkEdges u X := by
    rw [hlu]
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hwX (singleton_subset_iff.mpr hbX), card_pair hwb⟩, fun hPA ↦ ?_⟩
    exact disjoint_right.mp hdisj hb
      ((mem_powersetCard.mp hPA).1 (mem_insert_of_mem (mem_singleton_self b)))
  have hins : insert w ({b, u} : Finset V) = insert u ({w, b} : Finset V) := by
    ext q; simp [or_left_comm, or_comm]
  exact hins ▸ (mem_linkEdges_iff.mp hmem_link).2.2

/-- If two distinct vertices `u, v ∉ X` outside `X = A ∪ B` (`#X = 6`, `#A = #B = 3`,
`(H.induce X).edges = X.powersetCard 3 \ {A}`) in an `f43Minus`-free `3`-uniform hypergraph `H`
both have `X.powersetCard 2 \ A.powersetCard 2` as their link on `X`, then
`H.coreWeight X {u, v} ≤ 3`. -/
theorem coreWeight_pair_le_three_of_linkEdges_eq_sdiff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u v : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X) (hv : v ∉ X) (huv : u ≠ v)
    (hlu : H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2)
    (hlv : H.linkEdges v X = X.powersetCard 2 \ A.powersetCard 2) :
    H.coreWeight X {u, v} ≤ 3 := by
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hcw_le2 : ∀ p ∈ A ×ˢ B, H.coreWeight (X \ {p.1, p.2}) {u, v} ≤ 2 := fun p hp ↦ by
    rcases mem_product.mp hp with ⟨ha, hb⟩
    rcases isCompleteSet_sdiff_mixed_pair hX hXAB hA hB hind ha hb with ⟨hS4, hcomp, _⟩
    have hbX : p.2 ∈ X := hXAB ▸ mem_union_right A hb
    have hbu := coreWeight_sdiff_mixed_eq_four_of_linkEdges_eq_sdiff hX hXAB hA hB hlu ha hb
    have hbv := coreWeight_sdiff_mixed_eq_four_of_linkEdges_eq_sdiff hX hXAB hA hB hlv ha hb
    have hle10 := coreWeight_triple_le_ten_of_not_embeds_f43Minus hfree hS4 hcomp
      (by simp) (fun h ↦ hu (sdiff_subset h)) (fun h ↦ hv (sdiff_subset h))
      (fun h ↦ hu (h ▸ hbX)) (fun h ↦ hv (h ▸ hbX)) huv
    omega
  have hsum_le : ∑ p ∈ A ×ˢ B, H.coreWeight (X \ {p.1, p.2}) {u, v} ≤ 18 := by
    calc ∑ p ∈ A ×ˢ B, H.coreWeight (X \ {p.1, p.2}) {u, v}
        ≤ ∑ _p ∈ A ×ˢ B, 2 := sum_le_sum hcw_le2
      _ = 18 := by rw [sum_const, card_product, hA, hB, smul_eq_mul]
  let C := X.filter fun w ↦ insert w {u, v} ∈ H.edges
  have hterm : ∀ p ∈ A ×ˢ B, H.coreWeight (X \ {p.1, p.2}) {u, v} =
      ∑ w ∈ C, if w ∉ ({p.1, p.2} : Finset V) then 1 else 0 := fun p _ ↦ by
    rw [coreWeight_def, ← sum_filter, ← card_eq_sum_ones]; congr 1; ext w
    simp only [C, mem_filter, mem_sdiff]; tauto
  have hw_six : ∀ w ∈ C, (∑ p ∈ A ×ˢ B, if w ∉ ({p.1, p.2} : Finset V) then 1 else 0) = 6 :=
    fun w hwC ↦ by
      rw [← sum_filter, ← card_eq_sum_ones]
      rcases mem_union.mp (hXAB ▸ (mem_filter.mp hwC).1) with hwA | hwB
      · have hfeq : (A ×ˢ B).filter (fun p ↦ w ∉ ({p.1, p.2} : Finset V)) = (A.erase w) ×ˢ B := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or,
            mem_erase]
          exact ⟨fun ⟨⟨ha, hb⟩, hwa, _⟩ ↦ ⟨⟨Ne.symm hwa, ha⟩, hb⟩, fun ⟨⟨haw, ha⟩, hb⟩ ↦
            ⟨⟨ha, hb⟩, haw.symm, fun hwb ↦ disjoint_left.mp hdisj hwA (hwb ▸ hb)⟩⟩
        rw [hfeq, card_product, card_erase_of_mem hwA, hA, hB]
      · have hfeq : (A ×ˢ B).filter (fun p ↦ w ∉ ({p.1, p.2} : Finset V)) = A ×ˢ (B.erase w) := by
          ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, not_or,
            mem_erase]
          exact ⟨fun ⟨⟨ha, hb⟩, _, hwb⟩ ↦ ⟨ha, Ne.symm hwb, hb⟩, fun ⟨ha, hbw, hb⟩ ↦
            ⟨⟨ha, hb⟩, fun hwa ↦ disjoint_right.mp hdisj hwB (hwa ▸ ha), hbw.symm⟩⟩
        rw [hfeq, card_product, card_erase_of_mem hwB, hA, hB]
  rw [sum_congr rfl hterm, sum_comm, sum_congr rfl hw_six, sum_const, smul_eq_mul] at hsum_le
  rw [coreWeight_def]; change #C ≤ 3; omega

private lemma induce_insert_erase_eq_sdiff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u x : V}
    (hXAB : X = A ∪ B) (hA : #A = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A})
    (hlu : H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2) (hxA : x ∈ A) :
    (H.induce (insert u (X.erase x))).edges =
      (insert u (X.erase x)).powersetCard 3 \ {insert u (A.erase x)} := by
  let Y := insert u (X.erase x)
  have hAX : A ⊆ X := hXAB ▸ subset_union_left
  have hA'er2 : #(A.erase x) = 2 := by rw [card_erase_of_mem hxA, hA]
  ext e
  simp only [mem_induce_edges_iff, mem_sdiff, mem_powersetCard, mem_singleton]
  refine ⟨fun ⟨heH, heY⟩ ↦ ⟨⟨heY, H.edge_card e heH⟩, fun hEq ↦ ?_⟩, fun ⟨⟨heY, he3⟩, hne⟩ ↦
    ⟨?_, heY⟩⟩
  · subst hEq
    have hlink : A.erase x ∈ H.linkEdges u X := mem_linkEdges_iff.mpr
      ⟨(erase_subset x A).trans hAX, hA'er2, heH⟩
    rw [hlu] at hlink
    exact (mem_sdiff.mp hlink).2 (mem_powersetCard.mpr ⟨erase_subset x A, hA'er2⟩)
  · by_cases hue : u ∈ e
    · have hPer : e.erase u ⊆ X.erase x := fun w hw ↦
        (mem_insert.mp (heY (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)
      have hP2 : #(e.erase u) = 2 := by rw [card_erase_of_mem hue, he3]
      have hnotA : ¬ e.erase u ⊆ A := fun hsubA ↦ by
        have hsub_er : e.erase u ⊆ A.erase x := fun w hw ↦
          mem_erase.mpr ⟨ne_of_mem_erase (hPer hw), hsubA hw⟩
        have hEq_er : e.erase u = A.erase x := eq_of_subset_of_card_le hsub_er (by omega)
        exact hne (by rw [← insert_erase hue, hEq_er])
      have hmem_link : e.erase u ∈ H.linkEdges u X := by
        rw [hlu]
        exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hPer.trans (erase_subset x X), hP2⟩,
          fun hPA ↦ hnotA (mem_powersetCard.mp hPA).1⟩
      have hins := (mem_linkEdges_iff.mp hmem_link).2.2
      rwa [insert_erase hue] at hins
    · have heX_er : e ⊆ X.erase x := fun w hw ↦
        (mem_insert.mp (heY hw)).resolve_left fun hwu ↦ hue (hwu ▸ hw)
      exact mem_edges_of_subset_ne_missing hind (heX_er.trans (erase_subset x X)) he3
        fun hEq ↦ notMem_erase x X (heX_er (hEq ▸ hxA))

/-- If `u, z ∉ X` are distinct vertices outside `X = A ∪ B` (`#X = 6`, `#A = #B = 3`,
`(H.induce X).edges = X.powersetCard 3 \ {A}`) in an `f43Minus`-free `3`-uniform hypergraph `H`
such that `H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2` and `{x, u, z} ∈ H.edges` for
every `x ∈ X`, then `#(H.linkEdges z X) ≤ 10`. -/
theorem card_linkEdges_le_ten_of_linkEdges_eq_sdiff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {X A B : Finset V} {u z : V} (hfree : ¬ f43Minus.Embeds H)
    (hX : #X = 6) (hXAB : X = A ∪ B) (hA : #A = 3) (hB : #B = 3)
    (hind : (H.induce X).edges = X.powersetCard 3 \ {A}) (hu : u ∉ X) (hz : z ∉ X) (huz : u ≠ z)
    (hlu : H.linkEdges u X = X.powersetCard 2 \ A.powersetCard 2)
    (hall : ∀ x ∈ X, ({x, u, z} : Finset V) ∈ H.edges) :
    #(H.linkEdges z X) ≤ 10 := by
  have hdisj := disjoint_of_card_union_six hX hXAB hA hB
  have hAX : A ⊆ X := hXAB ▸ subset_union_left
  have her_le6 : ∀ x ∈ A, #(H.linkEdges z (X.erase x)) ≤ 6 := fun x hxA ↦ by
    let X' := X.erase x
    let Y := insert u X'
    let A' := insert u (A.erase x)
    have hxX : x ∈ X := hAX hxA
    have hX'5 : #X' = 5 := by rw [card_erase_of_mem hxX, hX]
    have huX' : u ∉ X' := fun h ↦ hu (mem_of_mem_erase h)
    have hY6 : #Y = 6 := by rw [card_insert_of_notMem huX', hX'5]
    have hYAB : Y = A' ∪ B := by
      ext w; simp only [Y, X', A', hXAB, mem_insert, mem_erase, mem_union]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hwx, hwA | hwB⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hwx, hwA⟩)
        · exact Or.inr hwB
      · rintro ((rfl | ⟨hwx, hwA⟩) | hwB)
        · exact Or.inl rfl
        · exact Or.inr ⟨hwx, Or.inl hwA⟩
        · exact Or.inr ⟨fun hwx ↦ disjoint_left.mp hdisj hxA (hwx ▸ hwB), Or.inr hwB⟩
    have hA'3 : #A' = 3 := by
      rw [card_insert_of_notMem (fun h ↦ hu (hAX (mem_of_mem_erase h))),
        card_erase_of_mem hxA, hA]
    have hzY : z ∉ Y := mem_insert.not.mpr (not_or.mpr ⟨huz.symm, fun h ↦ hz (mem_of_mem_erase h)⟩)
    have hindY := induce_insert_erase_eq_sdiff hXAB hA hind hlu hxA
    have hle12 := card_linkEdges_le_twelve_of_induce_eq_sdiff_singleton hfree hY6 hYAB hA'3 hB
      hindY hzY
    have hne12 : #(H.linkEdges z Y) ≠ 12 := fun h12 ↦ by
      have hEqY := eq_sdiff_powersetCard_of_card_linkEdges_eq_twelve hfree hY6 hYAB hA'3 hB
        hindY hzY h12
      rcases card_pos.mp (by rw [card_erase_of_mem hxA, hA]; omega) with ⟨a', ha'⟩
      have ha'X' : a' ∈ X' := mem_erase.mpr ⟨ne_of_mem_erase ha', hAX (mem_of_mem_erase ha')⟩
      have ha'u : a' ≠ u := fun hEq ↦ hu (hEq ▸ hAX (mem_of_mem_erase ha'))
      have hins_z : insert z ({a', u} : Finset V) = {a', u, z} := by
        ext q; simp [or_left_comm, or_comm]
      have hmem_z : ({a', u} : Finset V) ∈ H.linkEdges z Y := mem_linkEdges_iff.mpr
        ⟨insert_subset (mem_insert_of_mem ha'X') (singleton_subset_iff.mpr (mem_insert_self u X')),
          card_pair ha'u, hins_z ▸ hall a' (mem_of_mem_erase ha'X')⟩
      rw [hEqY] at hmem_z
      exact (mem_sdiff.mp hmem_z).2 (mem_powersetCard.mpr
        ⟨insert_subset (mem_insert_of_mem ha')
          (singleton_subset_iff.mpr (mem_insert_self u (A.erase x))), card_pair ha'u⟩)
    let U := X'.image fun w ↦ ({w, u} : Finset V)
    have hU5 : #U = 5 := by
      rw [card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_, hX'5]
      have hw₁u : w₁ ≠ u := fun h ↦ huX' (h ▸ hw₁)
      have hmem : w₁ ∈ ({w₂, u} : Finset V) := hEq ▸ mem_insert_self w₁ {u}
      exact (mem_insert.mp hmem).resolve_right (mem_singleton.not.mpr hw₁u)
    have hsub₁ : H.linkEdges z X' ⊆ H.linkEdges z Y := fun P hP ↦ by
      rcases mem_linkEdges_iff.mp hP with ⟨hPX', hP2, he⟩
      exact mem_linkEdges_iff.mpr ⟨hPX'.trans (subset_insert u X'), hP2, he⟩
    have hsub₂ : U ⊆ H.linkEdges z Y := fun P hP ↦ by
      rcases mem_image.mp hP with ⟨w, hwX', rfl⟩
      have hwu : w ≠ u := fun h ↦ huX' (h ▸ hwX')
      have hins_z : insert z ({w, u} : Finset V) = {w, u, z} := by
        ext q; simp [or_left_comm, or_comm]
      exact mem_linkEdges_iff.mpr
        ⟨insert_subset (mem_insert_of_mem hwX') (singleton_subset_iff.mpr (mem_insert_self u X')),
          card_pair hwu, hins_z ▸ hall w (mem_of_mem_erase hwX')⟩
    have hdisjU : Disjoint (H.linkEdges z X') U := disjoint_left.mpr fun P hP₁ hP₂ ↦ by
      rcases mem_image.mp hP₂ with ⟨w, _, rfl⟩
      exact huX' ((mem_linkEdges_iff.mp hP₁).1 (mem_insert_of_mem (mem_singleton_self u)))
    have hunion_le := card_le_card (union_subset hsub₁ hsub₂)
    rw [card_union_of_disjoint hdisjU, hU5] at hunion_le
    dsimp only [X'] at hunion_le
    omega
  have hsum_le18 : ∑ x ∈ A, #(H.linkEdges z (X.erase x)) ≤ 18 := by
    calc ∑ x ∈ A, #(H.linkEdges z (X.erase x))
        ≤ ∑ _x ∈ A, 6 := sum_le_sum her_le6
      _ = 18 := by rw [sum_const, hA, smul_eq_mul]
  have hlink_er : ∀ x ∈ A, #(H.linkEdges z (X.erase x)) =
      ∑ P ∈ H.linkEdges z X, if x ∉ P then 1 else 0 := fun x _ ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext P
    simp only [mem_linkEdges_iff, mem_filter]
    refine ⟨fun ⟨hPX', hP2, he⟩ ↦ ⟨⟨hPX'.trans (erase_subset x X), hP2, he⟩,
      fun hxP ↦ notMem_erase x X (hPX' hxP)⟩, fun ⟨⟨hPX, hP2, he⟩, hxnot⟩ ↦
      ⟨fun w hw ↦ mem_erase.mpr ⟨fun hwx ↦ hxnot (hwx ▸ hw), hPX hw⟩, hP2, he⟩⟩
  rw [sum_congr rfl hlink_er, sum_comm] at hsum_le18
  have hsdiff_A : ∀ P ∈ H.linkEdges z X, (∑ x ∈ A, if x ∉ P then 1 else 0) = #(A \ P) :=
    fun P _ ↦ by rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext a; simp
  rw [sum_congr rfl hsdiff_A] at hsum_le18
  have hP_lb : ∀ P ∈ H.linkEdges z X,
      2 ≤ #(A \ P) + if P ∈ A.powersetCard 2 then 1 else 0 := fun P hP ↦ by
    have hP2 : #P = 2 := (mem_linkEdges_iff.mp hP).2.1
    have hadd := card_sdiff_add_card_inter A P
    by_cases hPA : P ∈ A.powersetCard 2
    · have hinter : #(A ∩ P) = 2 := by rw [inter_eq_right.mpr (mem_powersetCard.mp hPA).1, hP2]
      simp only [hPA, ↓reduceIte]; omega
    · have hinter_le : #(A ∩ P) ≤ 1 := by
        have hle2 : #(A ∩ P) ≤ 2 := (card_le_card inter_subset_right).trans_eq hP2
        by_contra hgt1
        have hEqP : A ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hPA (mem_powersetCard.mpr ⟨hEqP ▸ inter_subset_left, hP2⟩)
      simp only [hPA, ↓reduceIte]; omega
  have h2_le := sum_le_sum hP_lb
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, ← card_eq_sum_ones] at h2_le
  have hfiltA_le : #((H.linkEdges z X).filter (· ∈ A.powersetCard 2)) ≤ 3 := by
    calc #((H.linkEdges z X).filter (· ∈ A.powersetCard 2))
        ≤ #(A.powersetCard 2) :=
          card_le_card fun _ h ↦ (mem_filter.mp h).2
      _ = 3 := by rw [card_powersetCard, hA]; decide
  omega

end SixMinusOneLinks

end TauCeti.UniformHypergraph
