module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28118.Constructions
public import Papers.arxiv_2609_28118.Defs

import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Isomorphism and Neighborhood Infrastructure for Oum's Classification

This module defines `DiamondGenerated` and provides simple-cubic neighborhood lemmas, adjacency-
based isomorphism construction for simple graphs, and isomorphism lemmas for `K₄`, rings of
diamonds, and single-edge diamond replacements used in the proof of Oum's (2011) structural
classification of finite connected simple bridgeless claw-free cubic graphs.

## Main declarations

* `Papers.arxiv_2609_28118.DiamondGenerated`: inductive predicate for graphs obtained from the
  triangle expansion of a finite connected loopless bridgeless cubic multigraph by single-edge
  diamond replacements up to isomorphism.
* `Papers.arxiv_2609_28118.iso_of_simple_adj`: builds a `Graph.Iso` between simple graphs from
  an adjacency-preserving vertex bijection.
* `Papers.arxiv_2609_28118.iso_k4_of_four_clique`: a connected simple cubic graph containing a
  4-clique is isomorphic to `K₄`.
* `Papers.arxiv_2609_28118.diamondReplace_k4_iso_ring2`: replacing any edge of `K₄` by a diamond
  yields a graph isomorphic to the ring of `2` diamonds.
* `Papers.arxiv_2609_28118.diamondReplace_ring_link_iso_ring_succ`: replacing a link edge of a
  ring of `k ≥ 2` diamonds by a diamond yields a ring of `k + 1` diamonds.

## Source correspondence

Supports Oum's structural characterization of connected bridgeless claw-free cubic graphs in
Section 2 (`Manuscript.tex:352-416`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Papers.arxiv_2609_28118

/-- `DiamondGenerated G` asserts that `G` is obtained from the triangle expansion
`triangleExpansion G₀` of some finite connected loopless bridgeless cubic multigraph `G₀` by a
finite (possibly empty) sequence of single-edge diamond replacements up to graph isomorphism. -/
inductive DiamondGenerated : ∀ {α : Type u} {β : Type v}, Graph α β → Prop
  | of_triangleExpansion {α₀ : Type u} {β₀ : Type v} (G₀ : Graph α₀ β₀)
      [Finite V(G₀)] [Finite E(G₀)] [G₀.Loopless]
      (hconn : G₀.Connected) (hcubic : IsCubic G₀) (hbr : IsBridgeless G₀)
      {α : Type u} {β : Type v} {H : Graph α β} (Φ : (triangleExpansion G₀).Iso H) :
      DiamondGenerated H
  | replace {α : Type u} {β : Type v} {G : Graph α β} [G.Loopless]
      {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v) :
      DiamondGenerated G → DiamondGenerated (diamondReplace G huv)
  | iso {α α' : Type u} {β β' : Type v} {G : Graph α β} {H : Graph α' β'} :
      G.Iso H → DiamondGenerated G → DiamondGenerated H

section BasicHelpers

variable {α : Type u} {β : Type v}

/-- Every vertex of a finite loopless cubic multigraph has exactly `3` incident edges. -/
theorem ncard_incidenceSet_eq_three {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) {x : α} (hx : x ∈ V(G)) : (G.incidenceSet x).ncard = 3 := by
  have hdeg := (isCubic_def G).mp hcubic x hx
  rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty,
    add_zero] at hdeg
  exact hdeg

/-- A finite `3`-element set containing distinct elements `a, b` contains a unique third element. -/
theorem exists_unique_third_of_ncard_eq_three {γ : Type*} {s : Set γ} {a b : γ}
    (hs : s.Finite) (hcard : s.ncard = 3) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c, c ∈ s ∧ c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have hsub : ({a, b} : Set γ) ⊆ s := by
    intro z hz
    rcases hz with rfl | rfl <;> assumption
  have hdiff_add : (s \ {a, b}).ncard + ({a, b} : Set γ).ncard = s.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub hs
  have hpair : ({a, b} : Set γ).ncard = 2 := Set.ncard_pair hab
  have hdiff_one : (s \ {a, b}).ncard = 1 := by omega
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hdiff_one
  have hc_mem : c ∈ s \ {a, b} := by rw [hc]; exact Set.mem_singleton c
  have hcs : c ∈ s := hc_mem.1
  have hca : c ≠ a := fun h ↦ hc_mem.2 (Or.inl h)
  have hcb : c ≠ b := fun h ↦ hc_mem.2 (Or.inr h)
  refine ⟨c, hcs, hca, hcb, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have hzdiff : z ∈ s \ {a, b} := ⟨hz, by simp [hza, hzb]⟩
        rw [hc, Set.mem_singleton_iff] at hzdiff
        exact Or.inr (Or.inr hzdiff)
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Three edges to pairwise distinct neighbors exhaust the incidence set of a cubic vertex. -/
theorem incidenceSet_eq_three_of_adj {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) {x a b c : α} {ea eb ec : β}
    (hea : G.IsLink ea x a) (heb : G.IsLink eb x b) (hec : G.IsLink ec x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.incidenceSet x = {ea, eb, ec} := by
  have h12 : ea ≠ eb := fun h ↦ hab (hea.right_unique (h ▸ heb))
  have h13 : ea ≠ ec := fun h ↦ hac (hea.right_unique (h ▸ hec))
  have h23 : eb ≠ ec := fun h ↦ hbc (heb.right_unique (h ▸ hec))
  have hsub : ({ea, eb, ec} : Set β) ⊆ G.incidenceSet x := by
    intro e he
    rcases he with rfl | rfl | rfl
    exacts [hea.inc_left, heb.inc_left, hec.inc_left]
  have hcard : (G.incidenceSet x).ncard ≤ ({ea, eb, ec} : Set β).ncard := by
    rw [ncard_incidenceSet_eq_three hcubic hea.left_mem]
    have hnot : ea ∉ ({eb, ec} : Set β) := by simp [h12, h13]
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_pair h23]
  exact (Set.eq_of_subset_of_ncard_le hsub hcard (G.finite_incidenceSet x)).symm

/-- Every neighbor of `x` is one of `a, b, c` when `G.incidenceSet x = {ea, eb, ec}`. -/
theorem adj_eq_of_incidenceSet_eq_three {G : Graph α β}
    {x a b c w : α} {ea eb ec : β}
    (hea : G.IsLink ea x a) (heb : G.IsLink eb x b) (hec : G.IsLink ec x c)
    (hinc : G.incidenceSet x = {ea, eb, ec}) (hw : G.Adj x w) :
    w = a ∨ w = b ∨ w = c := by
  obtain ⟨e, he⟩ := hw
  have hmem : e ∈ G.incidenceSet x := he.inc_left
  rw [hinc] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Or.inl (hea.right_unique he).symm
  · exact Or.inr (Or.inl (heb.right_unique he).symm)
  · exact Or.inr (Or.inr (hec.right_unique he).symm)

/-- Given two distinct neighbors `a, b` of a vertex `x` in a finite simple cubic graph, there exists
a unique third neighbor `c` exhausting `G.incidenceSet x`. -/
theorem exists_third_neighbor {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) {x a b : α} {ea eb : β}
    (hea : G.IsLink ea x a) (heb : G.IsLink eb x b) (hab : a ≠ b) :
    ∃ c ec, G.IsLink ec x c ∧ c ≠ a ∧ c ≠ b ∧ c ≠ x ∧ G.incidenceSet x = {ea, eb, ec} := by
  have heab : ea ≠ eb := fun h ↦ hab (hea.right_unique (h ▸ heb))
  obtain ⟨ec, hec_inc, hca_e, hcb_e, hinc⟩ :=
    exists_unique_third_of_ncard_eq_three (G.finite_incidenceSet x)
      (ncard_incidenceSet_eq_three hcubic hea.left_mem) hea.inc_left heb.inc_left heab
  obtain ⟨c, hec⟩ := hec_inc
  have hca : c ≠ a := fun h ↦ hca_e (Graph.Simple.eq_of_isLink (h ▸ hec) hea)
  have hcb : c ≠ b := fun h ↦ hcb_e (Graph.Simple.eq_of_isLink (h ▸ hec) heb)
  exact ⟨c, ec, hec, hca, hcb, hec.ne.symm, hinc⟩

/-- Every vertex of a finite simple cubic graph has three pairwise distinct neighbors. -/
theorem exists_three_neighbors {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) {x : α} (hx : x ∈ V(G)) :
    ∃ a b c ea eb ec, G.IsLink ea x a ∧ G.IsLink eb x b ∧ G.IsLink ec x c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.incidenceSet x = {ea, eb, ec} := by
  have hcard : (G.incidenceSet x).ncard = 3 := ncard_incidenceSet_eq_three hcubic hx
  have hne : (G.incidenceSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨ea, hea_inc⟩ := hne
  have hsub1 : (G.incidenceSet x \ {ea}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one hea_inc (G.finite_incidenceSet x)
    omega
  obtain ⟨eb, heb_diff⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : (G.incidenceSet x \ {ea}).ncard ≠ 0)
  have heab : ea ≠ eb := fun h ↦ heb_diff.2 h.symm
  obtain ⟨ec, hec_inc, hca_e, hcb_e, hinc⟩ :=
    exists_unique_third_of_ncard_eq_three (G.finite_incidenceSet x) hcard hea_inc heb_diff.1 heab
  obtain ⟨a, hea⟩ := hea_inc
  obtain ⟨b, heb⟩ := heb_diff.1
  obtain ⟨c, hec⟩ := hec_inc
  have hab : a ≠ b := fun h ↦ heab (Graph.Simple.eq_of_isLink hea (h ▸ heb))
  have hac : a ≠ c := fun h ↦ hca_e (Graph.Simple.eq_of_isLink (h ▸ hec) hea)
  have hbc : b ≠ c := fun h ↦ hcb_e (Graph.Simple.eq_of_isLink (h ▸ hec) heb)
  exact ⟨a, b, c, ea, eb, ec, hea, heb, hec, hab, hac, hbc, hinc⟩

/-- In a finite simple claw-free cubic graph, every vertex belongs to a triangle. -/
theorem exists_triangle_at {G : Graph α β} [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hcf : IsClawFree G) {x : α} (hx : x ∈ V(G)) :
    ∃ p q, G.Adj x p ∧ G.Adj x q ∧ G.Adj p q := by
  obtain ⟨a, b, c, ea, eb, ec, hea, heb, hec, hab, hac, hbc, _⟩ :=
    exists_three_neighbors hcubic hx
  rcases (isClawFree_iff_forall_adj G).mp hcf x a b c hea.adj heb.adj hec.adj hab hac hbc with
    h | h | h
  · exact ⟨a, b, hea.adj, heb.adj, h⟩
  · exact ⟨a, c, hea.adj, hec.adj, h⟩
  · exact ⟨b, c, heb.adj, hec.adj, h⟩

/-- A vertex distinct from `a, b, c` is non-adjacent to `x` when `G.incidenceSet x = {ea, eb, ec}`.
-/
theorem not_adj_of_incidenceSet_eq_three {G : Graph α β}
    {x a b c w : α} {ea eb ec : β}
    (hea : G.IsLink ea x a) (heb : G.IsLink eb x b) (hec : G.IsLink ec x c)
    (hinc : G.incidenceSet x = {ea, eb, ec}) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    ¬ G.Adj x w := fun hw ↦ by
  rcases adj_eq_of_incidenceSet_eq_three hea heb hec hinc hw with rfl | rfl | rfl <;> contradiction

/-- An adjacency-preserving vertex bijection between simple graphs extends to a `Graph.Iso`. -/
theorem iso_of_simple_adj {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} [G.Simple] [H.Simple]
    (vEquiv : V(G) ≃ V(H)) (hadj : ∀ a b : V(G), G.Adj a.1 b.1 ↔ H.Adj (vEquiv a).1 (vEquiv b).1) :
    ∃ Φ : G.Iso H, Φ.vertexEquiv = vEquiv := by
  classical
  have hadj_symm : ∀ x y : V(H),
      H.Adj x.1 y.1 ↔ G.Adj (vEquiv.symm x).1 (vEquiv.symm y).1 := fun x y ↦ by
    have h := hadj (vEquiv.symm x) (vEquiv.symm y)
    simpa [Equiv.apply_symm_apply] using h.symm
  have heTo_ex : ∀ e : E(G), ∃ f : E(H),
      ∀ a b : V(G), G.IsLink e.1 a.1 b.1 → H.IsLink f.1 (vEquiv a).1 (vEquiv b).1 := fun e ↦ by
    obtain ⟨a₀, b₀, hab₀⟩ := G.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨f, hf⟩ := (hadj ⟨a₀, hab₀.left_mem⟩ ⟨b₀, hab₀.right_mem⟩).mp hab₀.adj
    refine ⟨⟨f, hf.edge_mem⟩, fun a b hab ↦ ?_⟩
    rcases Graph.IsLink.left_eq_or_eq hab hab₀ with ha | ha
    · have hb : b.1 = b₀ := Graph.IsLink.right_unique (ha ▸ hab) hab₀
      have ha' : a = ⟨a₀, hab₀.left_mem⟩ := Subtype.ext ha
      have hb' : b = ⟨b₀, hab₀.right_mem⟩ := Subtype.ext hb
      rwa [ha', hb']
    · have hb : b.1 = a₀ := Graph.IsLink.right_unique (ha ▸ hab) hab₀.symm
      have ha' : a = ⟨b₀, hab₀.right_mem⟩ := Subtype.ext ha
      have hb' : b = ⟨a₀, hab₀.left_mem⟩ := Subtype.ext hb
      rw [ha', hb']
      exact hf.symm
  have heInv_ex : ∀ f : E(H), ∃ e : E(G),
      ∀ x y : V(H), H.IsLink f.1 x.1 y.1 →
        G.IsLink e.1 (vEquiv.symm x).1 (vEquiv.symm y).1 := fun f ↦ by
    obtain ⟨x₀, y₀, hxy₀⟩ := H.exists_isLink_of_mem_edgeSet f.2
    obtain ⟨e, he⟩ := (hadj_symm ⟨x₀, hxy₀.left_mem⟩ ⟨y₀, hxy₀.right_mem⟩).mp hxy₀.adj
    refine ⟨⟨e, he.edge_mem⟩, fun x y hxy ↦ ?_⟩
    rcases Graph.IsLink.left_eq_or_eq hxy hxy₀ with hx | hx
    · have hy : y.1 = y₀ := Graph.IsLink.right_unique (hx ▸ hxy) hxy₀
      have hx' : x = ⟨x₀, hxy₀.left_mem⟩ := Subtype.ext hx
      have hy' : y = ⟨y₀, hxy₀.right_mem⟩ := Subtype.ext hy
      rwa [hx', hy']
    · have hy : y.1 = x₀ := Graph.IsLink.right_unique (hx ▸ hxy) hxy₀.symm
      have hx' : x = ⟨y₀, hxy₀.right_mem⟩ := Subtype.ext hx
      have hy' : y = ⟨x₀, hxy₀.left_mem⟩ := Subtype.ext hy
      rw [hx', hy']
      exact he.symm
  choose eTo heTo_link using heTo_ex
  choose eInv heInv_link using heInv_ex
  have hleft : LeftInverse eInv eTo := fun e ↦ by
    apply Subtype.ext
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have h1 := heTo_link e ⟨a, hab.left_mem⟩ ⟨b, hab.right_mem⟩ hab
    have h2 := heInv_link (eTo e) (vEquiv ⟨a, hab.left_mem⟩) (vEquiv ⟨b, hab.right_mem⟩) h1
    simp only [Equiv.symm_apply_apply] at h2
    exact Graph.Simple.eq_of_isLink h2 hab
  have hright : RightInverse eInv eTo := fun f ↦ by
    apply Subtype.ext
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet f.2
    have h1 := heInv_link f ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ hxy
    have h2 := heTo_link (eInv f) (vEquiv.symm ⟨x, hxy.left_mem⟩)
      (vEquiv.symm ⟨y, hxy.right_mem⟩) h1
    simp only [Equiv.apply_symm_apply] at h2
    exact Graph.Simple.eq_of_isLink h2 hxy
  refine ⟨⟨vEquiv, ⟨eTo, eInv, hleft, hright⟩, fun e a b ↦ ?_⟩, rfl⟩
  constructor
  · intro hH
    have hG := heInv_link (eTo e) (vEquiv a) (vEquiv b) hH
    rw [hleft e, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hG
    exact hG
  · exact heTo_link e a b

/-- `k4Graph` is simple. -/
theorem k4Graph_simple : k4Graph.Simple := by
  rw [k4Graph_def]
  exact {
    not_isLoopAt := fun e x h ↦ by
      rw [← Graph.isLink_self_iff, Graph.ofSimpleGraph_isLink] at h
      have h2 := h.2
      rw [h.1] at h2
      exact (⊤ : SimpleGraph (Fin 4)).loopless.irrefl x h2
    eq_of_isLink := fun e f x y he hf ↦ by
      rw [Graph.ofSimpleGraph_isLink] at he hf
      exact he.1.trans hf.1.symm }

/-- Every ring of `k ≥ 2` diamonds is simple. -/
theorem ringOfDiamonds_simple (k : ℕ) (hk : 2 ≤ k) : (ringOfDiamonds k hk).Simple := by
  refine ⟨fun e f x y he hf ↦ ?_⟩
  rcases e with ⟨i, re⟩
  rcases f with ⟨j, rf⟩
  rw [ringOfDiamonds_isLink] at he hf
  cases re <;> cases rf <;>
    rcases he with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hf with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
    have h1 := hx1.symm.trans hx2 <;> have h2 := hy1.symm.trans hy2 <;>
    simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h1 h2
  all_goals
    first | (rcases h1 with ⟨rfl, _⟩; rfl) | (rcases h2 with ⟨rfl, _⟩; rfl)

/-- Replacing an edge of a simple graph by a diamond yields a simple graph. -/
theorem diamondReplace_simple (G : Graph α β) [G.Simple] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) : (diamondReplace G huv).Simple := by
  refine ⟨fun e f x y he hf ↦ ?_⟩
  cases e with
  | inl e' =>
    cases f with
    | inl f' =>
      cases x <;> cases y <;> simp only [diamondReplace_isLink_inl_inl_inl,
        diamondReplace_not_isLink_inl_inr_left, diamondReplace_not_isLink_inl_inr_right] at he hf
      exact congrArg Sum.inl (Graph.Simple.eq_of_isLink he.2 hf.2)
    | inr df =>
      cases x <;> cases y <;> simp only [diamondReplace_isLink_inl_inl_inl,
        diamondReplace_not_isLink_inl_inr_left, diamondReplace_not_isLink_inl_inr_right] at he
      rw [diamondReplace_isLink_inr] at hf
      cases df <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  | inr de =>
    cases f with
    | inl f' =>
      cases x <;> cases y <;> simp only [diamondReplace_isLink_inl_inl_inl,
        diamondReplace_not_isLink_inl_inr_left, diamondReplace_not_isLink_inl_inr_right] at hf
      rw [diamondReplace_isLink_inr] at he
      cases de <;> rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    | inr df =>
      rw [diamondReplace_isLink_inr] at he hf
      cases de <;> cases df <;>
        rcases he with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hf with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
        have h1 := hx1.symm.trans hx2 <;> have h2 := hy1.symm.trans hy2 <;>
        simp at h1 h2 ⊢

/-- Adjacency characterization in `diamondReplace G huv`. -/
theorem diamondReplace_adj_iff (G : Graph α β) {e₀ : β} {u v : α} (huv : G.IsLink e₀ u v)
    (x y : α ⊕ DiamondVert) :
    (diamondReplace G huv).Adj x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => ∃ e, e ≠ e₀ ∧ G.IsLink e a b
      | Sum.inl a, Sum.inr d => (a = u ∧ d = .head) ∨ (a = v ∧ d = .tail)
      | Sum.inr d, Sum.inl b => (b = u ∧ d = .head) ∨ (b = v ∧ d = .tail)
      | Sum.inr d₁, Sum.inr d₂ =>
          (d₁ = .head ∧ d₂ = .midP) ∨ (d₁ = .midP ∧ d₂ = .head) ∨
          (d₁ = .head ∧ d₂ = .midQ) ∨ (d₁ = .midQ ∧ d₂ = .head) ∨
          (d₁ = .midP ∧ d₂ = .midQ) ∨ (d₁ = .midQ ∧ d₂ = .midP) ∨
          (d₁ = .tail ∧ d₂ = .midP) ∨ (d₁ = .midP ∧ d₂ = .tail) ∨
          (d₁ = .tail ∧ d₂ = .midQ) ∨ (d₁ = .midQ ∧ d₂ = .tail) := by
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | inl e' =>
      cases x <;> cases y <;> simp only [diamondReplace_isLink_inl_inl_inl,
        diamondReplace_not_isLink_inl_inr_left, diamondReplace_not_isLink_inl_inr_right] at he
      exact ⟨e', he.1, he.2⟩
    | inr de =>
      rw [diamondReplace_isLink_inr] at he
      cases de <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        rcases h with ⟨e, hne, hab⟩
        exact ⟨Sum.inl e, (diamondReplace_isLink_inl_inl_inl G huv e a b).mpr ⟨hne, hab⟩⟩
      | inr d =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Sum.inr .ux, (diamondReplace_isLink_inr G huv .ux _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yv, (diamondReplace_isLink_inr G huv .yv _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
    | inr d =>
      cases y with
      | inl b =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Sum.inr .ux, (diamondReplace_isLink_inr G huv .ux _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yv, (diamondReplace_isLink_inr G huv .yv _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      | inr d₂ =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Sum.inr .xp, (diamondReplace_isLink_inr G huv .xp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .xp, (diamondReplace_isLink_inr G huv .xp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .xq, (diamondReplace_isLink_inr G huv .xq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .xq, (diamondReplace_isLink_inr G huv .xq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .pq, (diamondReplace_isLink_inr G huv .pq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .pq, (diamondReplace_isLink_inr G huv .pq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yp, (diamondReplace_isLink_inr G huv .yp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yp, (diamondReplace_isLink_inr G huv .yp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yq, (diamondReplace_isLink_inr G huv .yq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨Sum.inr .yq, (diamondReplace_isLink_inr G huv .yq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩

/-- A graph isomorphism between simple graphs induces an isomorphism between their diamond
replacements at corresponding edges. -/
theorem diamondReplace_iso_of_iso {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} [G.Simple] [H.Simple]
    (Φ : G.Iso H) {e₀ : β₁} {u v : α₁} (huv : G.IsLink e₀ u v) :
    let e₀' := (Φ.edgeEquiv ⟨e₀, huv.edge_mem⟩).1
    let u' := (Φ.vertexEquiv ⟨u, huv.left_mem⟩).1
    let v' := (Φ.vertexEquiv ⟨v, huv.right_mem⟩).1
    have huv' : H.IsLink e₀' u' v' :=
      (Φ.map_isLink_iff ⟨e₀, huv.edge_mem⟩ ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩).mpr huv
    Nonempty ((diamondReplace G huv).Iso (diamondReplace H huv')) := by
  intro e₀' u' v' huv'
  have hS1 : (diamondReplace G huv).Simple := diamondReplace_simple G huv
  have hS2 : (diamondReplace H huv').Simple := diamondReplace_simple H huv'
  have hinlG : ∀ {a : α₁}, a ∈ V(G) → Sum.inl a ∈ V(diamondReplace G huv) := fun ha ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inl ⟨_, ha, rfl⟩
  have hinrG : ∀ d : DiamondVert, Sum.inr d ∈ V(diamondReplace G huv) := fun d ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inr ⟨d, trivial, rfl⟩
  have hinlH : ∀ {a : α₂}, a ∈ V(H) → Sum.inl a ∈ V(diamondReplace H huv') := fun ha ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inl ⟨_, ha, rfl⟩
  have hinrH : ∀ d : DiamondVert, Sum.inr d ∈ V(diamondReplace H huv') := fun d ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inr ⟨d, trivial, rfl⟩
  have hmemG : ∀ {a : α₁}, Sum.inl a ∈ V(diamondReplace G huv) → a ∈ V(G) := fun h ↦ by
    rw [vertexSet_diamondReplace] at h
    rcases h with ⟨b, hb, hba⟩ | ⟨_, _, hba⟩
    · cases hba; exact hb
    · cases hba
  have hmemH : ∀ {a : α₂}, Sum.inl a ∈ V(diamondReplace H huv') → a ∈ V(H) := fun h ↦ by
    rw [vertexSet_diamondReplace] at h
    rcases h with ⟨b, hb, hba⟩ | ⟨_, _, hba⟩
    · cases hba; exact hb
    · cases hba
  let vEquiv : V(diamondReplace G huv) ≃ V(diamondReplace H huv') :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x with
        | Sum.inl a => ⟨Sum.inl (Φ.vertexEquiv ⟨a, hmemG hx⟩).1, hinlH (Φ.vertexEquiv _).2⟩
        | Sum.inr d => ⟨Sum.inr d, hinrH d⟩
      invFun := fun ⟨y, hy⟩ ↦
        match y with
        | Sum.inl b =>
            ⟨Sum.inl (Φ.vertexEquiv.symm ⟨b, hmemH hy⟩).1, hinlG (Φ.vertexEquiv.symm _).2⟩
        | Sum.inr d => ⟨Sum.inr d, hinrG d⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl a => apply Subtype.ext; simp
        | inr d => rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        cases y with
        | inl b => apply Subtype.ext; simp
        | inr d => rfl }
  have hadj : ∀ x y : V(diamondReplace G huv),
      (diamondReplace G huv).Adj x.1 y.1 ↔
        (diamondReplace H huv').Adj (vEquiv x).1 (vEquiv y).1 := by
    intro x y
    rcases x with ⟨a | d₁, hx⟩ <;> rcases y with ⟨b | d₂, hy⟩
    · simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨e, hne, hab⟩
        refine ⟨(Φ.edgeEquiv ⟨e, hab.edge_mem⟩).1, ?_,
          (Φ.map_isLink_iff ⟨e, hab.edge_mem⟩ ⟨a, hmemG hx⟩ ⟨b, hmemG hy⟩).mpr hab⟩
        intro heq
        exact hne (congrArg Subtype.val (Φ.edgeEquiv.injective (Subtype.ext heq)))
      · rintro ⟨f, hne, hab'⟩
        let e := Φ.edgeEquiv.symm ⟨f, hab'.edge_mem⟩
        refine ⟨e.1, ?_, ?_⟩
        · intro heq
          apply hne
          have : e = ⟨e₀, huv.edge_mem⟩ := Subtype.ext heq
          have := congrArg (fun z ↦ (Φ.edgeEquiv z).1) this
          simpa [e, e₀'] using this
        · have h := (Φ.map_isLink_iff e ⟨a, hmemG hx⟩ ⟨b, hmemG hy⟩).mp
          exact h (by simpa [e] using hab')
    · simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, u', v']
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩)
        · exact Or.inl ⟨congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext ha)), rfl⟩
        · exact Or.inr ⟨congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext ha)), rfl⟩
    · simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, u', v']
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨hb, rfl⟩ | ⟨hb, rfl⟩)
        · exact Or.inl ⟨congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext hb)), rfl⟩
        · exact Or.inr ⟨congrArg Subtype.val (Φ.vertexEquiv.injective (Subtype.ext hb)), rfl⟩
    · simp [diamondReplace_adj_iff, vEquiv]
  obtain ⟨Ψ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Ψ⟩

/-- Reversing the orientation of the replaced edge gives an isomorphic diamond replacement. -/
theorem diamondReplace_symm_iso (G : Graph α β) [G.Simple] {e₀ : β} {u v : α}
    (huv : G.IsLink e₀ u v) :
    Nonempty ((diamondReplace G huv).Iso (diamondReplace G huv.symm)) := by
  have hS1 : (diamondReplace G huv).Simple := diamondReplace_simple G huv
  have hS2 : (diamondReplace G huv.symm).Simple := diamondReplace_simple G huv.symm
  let flip : DiamondVert → DiamondVert
    | .head => .tail
    | .midP => .midP
    | .midQ => .midQ
    | .tail => .head
  have hflip : ∀ d, flip (flip d) = d := by rintro (_ | _ | _ | _) <;> rfl
  let f : α ⊕ DiamondVert → α ⊕ DiamondVert
    | Sum.inl a => Sum.inl a
    | Sum.inr d => Sum.inr (flip d)
  have hf_mem : ∀ {x}, x ∈ V(diamondReplace G huv) → f x ∈ V(diamondReplace G huv.symm) := by
    rintro (a | d) hx
    · simpa [vertexSet_diamondReplace, f] using hx
    · rw [vertexSet_diamondReplace]; exact Or.inr ⟨flip d, trivial, rfl⟩
  have hf_mem2 : ∀ {y}, y ∈ V(diamondReplace G huv.symm) → f y ∈ V(diamondReplace G huv) := by
    rintro (a | d) hy
    · simpa [vertexSet_diamondReplace, f] using hy
    · rw [vertexSet_diamondReplace]; exact Or.inr ⟨flip d, trivial, rfl⟩
  let vEquiv : V(diamondReplace G huv) ≃ V(diamondReplace G huv.symm) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨f x, hf_mem hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨f y, hf_mem2 hy⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x with | inl a => rfl | inr d => simp [f, hflip]
      right_inv := fun ⟨y, _⟩ ↦ by cases y with | inl a => rfl | inr d => simp [f, hflip] }
  have hadj : ∀ x y : V(diamondReplace G huv),
      (diamondReplace G huv).Adj x.1 y.1 ↔
        (diamondReplace G huv.symm).Adj (vEquiv x).1 (vEquiv y).1 := by
    intro ⟨x, _⟩ ⟨y, _⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => simp [diamondReplace_adj_iff, vEquiv, f]
      | inr d => cases d <;> simp [diamondReplace_adj_iff, vEquiv, f, flip]
    | inr d₁ =>
      cases y with
      | inl b => cases d₁ <;> simp [diamondReplace_adj_iff, vEquiv, f, flip]
      | inr d₂ => cases d₁ <;> cases d₂ <;> simp [diamondReplace_adj_iff, vEquiv, f, flip]
  obtain ⟨Ψ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Ψ⟩

/-- Congruence isomorphism for `diamondReplace` along equal edge and endpoint witnesses. -/
theorem diamondReplace_congr_iso (G : Graph α β) {e₁ e₂ : β} {u₁ v₁ u₂ v₂ : α}
    (h1 : G.IsLink e₁ u₁ v₁) (h2 : G.IsLink e₂ u₂ v₂)
    (he : e₁ = e₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    Nonempty ((diamondReplace G h1).Iso (diamondReplace G h2)) := by
  subst he; subst hu; subst hv
  exact ⟨Graph.Iso.refl _⟩

private theorem edgeCut_four_empty_of_inc {G : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ : β}
    (h01 : G.IsLink e₀₁ v₀ v₁) (h02 : G.IsLink e₀₂ v₀ v₂) (h03 : G.IsLink e₀₃ v₀ v₃)
    (h12 : G.IsLink e₁₂ v₁ v₂) (h13 : G.IsLink e₁₃ v₁ v₃) (h23 : G.IsLink e₂₃ v₂ v₃)
    (hinc0 : G.incidenceSet v₀ = {e₀₁, e₀₂, e₀₃})
    (hinc1 : G.incidenceSet v₁ = {e₀₁, e₁₂, e₁₃})
    (hinc2 : G.incidenceSet v₂ = {e₀₂, e₁₂, e₂₃})
    (hinc3 : G.incidenceSet v₃ = {e₀₃, e₁₃, e₂₃}) :
    G.edgeCut {v₀, v₁, v₂, v₃} = ∅ := by
  ext e
  simp only [Graph.mem_edgeCut_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro a b hab ha hb
  rcases ha with rfl | rfl | rfl | rfl
  · rcases adj_eq_of_incidenceSet_eq_three h01 h02 h03 hinc0 hab.adj with rfl | rfl | rfl <;>
      exact hb (by simp)
  · rcases adj_eq_of_incidenceSet_eq_three h01.symm h12 h13 hinc1 hab.adj with rfl | rfl | rfl <;>
      exact hb (by simp)
  · rcases adj_eq_of_incidenceSet_eq_three h02.symm h12.symm h23 hinc2 hab.adj with
      rfl | rfl | rfl <;> exact hb (by simp)
  · rcases adj_eq_of_incidenceSet_eq_three h03.symm h13.symm h23.symm hinc3 hab.adj with
      rfl | rfl | rfl <;> exact hb (by simp)

/-- A finite connected simple cubic graph containing a `4`-clique is isomorphic to `K₄`. -/
theorem iso_k4_of_four_clique {G : Graph α β} [Finite E(G)] [G.Simple]
    (hconn : G.Connected) (hcubic : IsCubic G) {v₀ v₁ v₂ v₃ : α}
    (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h03 : G.Adj v₀ v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23 : G.Adj v₂ v₃) :
    Nonempty (G.Iso k4Graph) := by
  classical
  have hSk4 : k4Graph.Simple := k4Graph_simple
  obtain ⟨e₀₁, he01⟩ := h01
  obtain ⟨e₀₂, he02⟩ := h02
  obtain ⟨e₀₃, he03⟩ := h03
  obtain ⟨e₁₂, he12⟩ := h12
  obtain ⟨e₁₃, he13⟩ := h13
  obtain ⟨e₂₃, he23⟩ := h23
  have d01 := he01.ne; have d02 := he02.ne; have d03 := he03.ne
  have d12 := he12.ne; have d13 := he13.ne; have d23 := he23.ne
  have hinc0 := incidenceSet_eq_three_of_adj hcubic he01 he02 he03 d12 d13 d23
  have hinc1 := incidenceSet_eq_three_of_adj hcubic he01.symm he12 he13 d02 d03 d23
  have hinc2 := incidenceSet_eq_three_of_adj hcubic he02.symm he12.symm he23 d01 d03 d13
  have hinc3 := incidenceSet_eq_three_of_adj hcubic he03.symm he13.symm he23.symm d01 d02 d12
  have hcut := edgeCut_four_empty_of_inc he01 he02 he03 he12 he13 he23 hinc0 hinc1 hinc2 hinc3
  have hV : ∀ z ∈ V(G), z = v₀ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ := fun z hz ↦
    (hconn.reachable he01.left_mem hz).mem_of_edgeCut_eq_empty hcut (Or.inl rfl)
  have hVk : ∀ i : Fin 4, i ∈ V(k4Graph) := fun _ ↦ by rw [k4Graph_def]; simp
  let vEquiv : V(G) ≃ V(k4Graph) :=
    { toFun := fun z ↦
        ⟨if z.1 = v₀ then 0 else if z.1 = v₁ then 1 else if z.1 = v₂ then 2 else 3, hVk _⟩
      invFun := fun i ↦
        match i.1 with
        | ⟨0, _⟩ => ⟨v₀, he01.left_mem⟩
        | ⟨1, _⟩ => ⟨v₁, he01.right_mem⟩
        | ⟨2, _⟩ => ⟨v₂, he02.right_mem⟩
        | ⟨3, _⟩ => ⟨v₃, he03.right_mem⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        rcases hV z.1 z.2 with h | h | h | h
        · simp [h]
        · simp [h, d01.symm]
        · simp [h, d02.symm, d12.symm]
        · simp [h, d03.symm, d13.symm, d23.symm]
      right_inv := fun i ↦ by
        apply Subtype.ext
        rcases i with ⟨⟨n, hn⟩, _⟩
        match n, hn with
        | 0, _ => simp
        | 1, _ => simp [d01.symm]
        | 2, _ => simp [d02.symm, d12.symm]
        | 3, _ => simp [d03.symm, d13.symm, d23.symm] }
  have hk4_adj : ∀ x y : Fin 4, k4Graph.Adj x y ↔ x ≠ y := fun x y ↦ by
    rw [k4Graph_def, Graph.ofSimpleGraph_adj_iff, SimpleGraph.top_adj]
  have hadj : ∀ a b : V(G), G.Adj a.1 b.1 ↔ k4Graph.Adj (vEquiv a).1 (vEquiv b).1 := by
    intro a b
    rw [hk4_adj]
    constructor
    · intro h heq
      exact h.ne (congrArg Subtype.val (vEquiv.injective (Subtype.ext heq)))
    · intro hne
      have hab : a.1 ≠ b.1 := fun h ↦ hne (congrArg (fun z ↦ (vEquiv z).1) (Subtype.ext h))
      rcases hV a.1 a.2 with ha | ha | ha | ha <;> rcases hV b.1 b.2 with hb | hb | hb | hb
      all_goals
        rw [ha, hb] at hab ⊢
        first
        | exact absurd rfl hab
        | exact he01.adj
        | exact he02.adj
        | exact he03.adj
        | exact he01.symm.adj
        | exact he12.adj
        | exact he13.adj
        | exact he02.symm.adj
        | exact he12.symm.adj
        | exact he23.adj
        | exact he03.symm.adj
        | exact he13.symm.adj
        | exact he23.symm.adj
  obtain ⟨Φ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Φ⟩

/-- Adjacency characterization in `ringOfDiamonds k hk`. -/
theorem ringOfDiamonds_adj_iff (k : ℕ) (hk : 2 ≤ k) (x y : Fin k × DiamondVert) :
    (ringOfDiamonds k hk).Adj x y ↔
      (x.1 = y.1 ∧
        ((x.2 = .head ∧ y.2 = .midP) ∨ (x.2 = .midP ∧ y.2 = .head) ∨
         (x.2 = .head ∧ y.2 = .midQ) ∨ (x.2 = .midQ ∧ y.2 = .head) ∨
         (x.2 = .midP ∧ y.2 = .midQ) ∨ (x.2 = .midQ ∧ y.2 = .midP) ∨
         (x.2 = .tail ∧ y.2 = .midP) ∨ (x.2 = .midP ∧ y.2 = .tail) ∨
         (x.2 = .tail ∧ y.2 = .midQ) ∨ (x.2 = .midQ ∧ y.2 = .tail))) ∨
      (x.2 = .tail ∧ y.2 = .head ∧ y.1.1 = (x.1.1 + 1) % k) ∨
      (x.2 = .head ∧ y.2 = .tail ∧ x.1.1 = (y.1.1 + 1) % k) := by
  constructor
  · rintro ⟨⟨i, re⟩, h⟩
    rw [ringOfDiamonds_isLink] at h
    cases re <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rcases x with ⟨i, dx⟩; rcases y with ⟨j, dy⟩; dsimp at h1 h2; subst h1
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(i, .xp), (ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .xp), (ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .xq), (ringOfDiamonds_isLink k hk i .xq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .xq), (ringOfDiamonds_isLink k hk i .xq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .pq), (ringOfDiamonds_isLink k hk i .pq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .pq), (ringOfDiamonds_isLink k hk i .pq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .yp), (ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .yp), (ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .yq), (ringOfDiamonds_isLink k hk i .yq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨(i, .yq), (ringOfDiamonds_isLink k hk i .yq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
    · rcases x with ⟨i, dx⟩; rcases y with ⟨j, dy⟩; dsimp at h1 h2 h3; subst h1; subst h2
      have hj : j = ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h3
      rw [hj]
      exact ⟨(i, .link), (ringOfDiamonds_isLink k hk i .link _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
    · rcases x with ⟨i, dx⟩; rcases y with ⟨j, dy⟩; dsimp at h1 h2 h3; subst h1; subst h2
      have hi : i = ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h3
      rw [hi]
      exact ⟨(j, .link), (ringOfDiamonds_isLink k hk j .link _ _).mpr (.inr ⟨rfl, rfl⟩)⟩

/-- Replacing any edge of `K₄` by a diamond produces a graph isomorphic to the ring of `2`
diamonds. -/
theorem diamondReplace_k4_iso_ring2 {e₀ : Sym2 (Fin 4)} {a b : Fin 4}
    (h : k4Graph.IsLink e₀ a b) :
    Nonempty ((diamondReplace k4Graph h).Iso (ringOfDiamonds 2 (by omega))) := by
  have hSk4 : k4Graph.Simple := k4Graph_simple
  have hS1 : (diamondReplace k4Graph h).Simple := diamondReplace_simple k4Graph h
  have hS2 : (ringOfDiamonds 2 (by omega)).Simple := ringOfDiamonds_simple 2 (by omega)
  have hab : a ≠ b := h.ne
  have he₀ : e₀ = s(a, b) := by
    rw [k4Graph_def, Graph.ofSimpleGraph_isLink] at h
    exact h.1
  have hcd : ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d := by
    fin_cases a <;> fin_cases b
    all_goals
      try exact absurd rfl hab
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide,
        fun z ↦ by fin_cases z <;> simp⟩
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd_ne, hcov⟩ := hcd
  have hVk4 : ∀ z : Fin 4, z ∈ V(k4Graph) := fun _ ↦ by rw [k4Graph_def]; simp
  have hVr : ∀ p : Fin 2 × DiamondVert, p ∈ V(ringOfDiamonds 2 (by omega)) := fun _ ↦ by
    rw [vertexSet_ringOfDiamonds]; trivial
  have hVinl : ∀ z : Fin 4, Sum.inl z ∈ V(diamondReplace k4Graph h) := fun z ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inl ⟨z, hVk4 z, rfl⟩
  have hVinr : ∀ dv : DiamondVert, Sum.inr dv ∈ V(diamondReplace k4Graph h) := fun dv ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inr ⟨dv, trivial, rfl⟩
  let mapFin : Fin 4 → DiamondVert := fun z ↦
    if z = a then .tail else if z = b then .head else if z = c then .midP else .midQ
  let invFin : DiamondVert → Fin 4
    | .tail => a
    | .head => b
    | .midP => c
    | .midQ => d
  let vEquiv : V(diamondReplace k4Graph h) ≃ V(ringOfDiamonds 2 (by omega)) :=
    { toFun := fun ⟨x, _⟩ ↦
        match x with
        | Sum.inl z => ⟨(0, mapFin z), hVr _⟩
        | Sum.inr dv => ⟨(1, dv), hVr _⟩
      invFun := fun ⟨p, _⟩ ↦
        match p.1 with
        | ⟨0, _⟩ => ⟨Sum.inl (invFin p.2), hVinl _⟩
        | ⟨1, _⟩ => ⟨Sum.inr p.2, hVinr _⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext
        cases x with
        | inl z =>
          rcases hcov z with rfl | rfl | rfl | rfl
          · simp [mapFin, invFin]
          · simp [mapFin, invFin, hab.symm]
          · simp [mapFin, invFin, hca, hcb]
          · simp [mapFin, invFin, hda, hdb, hcd_ne.symm]
        | inr dv => rfl
      right_inv := fun ⟨⟨⟨n, hn⟩, dv⟩, _⟩ ↦ by
        apply Subtype.ext
        match n, hn with
        | 0, _ =>
          cases dv <;> simp [mapFin, invFin, hab.symm, hca, hcb, hda, hdb, hcd_ne.symm]
        | 1, _ => rfl }
  have hk4_edge : ∀ z w : Fin 4,
      (∃ e, e ≠ e₀ ∧ k4Graph.IsLink e z w) ↔ z ≠ w ∧ s(z, w) ≠ s(a, b) := fun z w ↦ by
    simp only [k4Graph_def, Graph.ofSimpleGraph_isLink, he₀]
    constructor
    · rintro ⟨e, hne, rfl, hzw⟩
      exact ⟨hzw, hne⟩
    · rintro ⟨hzw, hne⟩
      exact ⟨s(z, w), hne, rfl, hzw⟩
  have hadj : ∀ x y : V(diamondReplace k4Graph h),
      (diamondReplace k4Graph h).Adj x.1 y.1 ↔
        (ringOfDiamonds 2 (by omega)).Adj (vEquiv x).1 (vEquiv y).1 := by
    intro ⟨x, _⟩ ⟨y, _⟩
    cases x with
    | inl z =>
      cases y with
      | inl w =>
        simp only [diamondReplace_adj_iff, hk4_edge, vEquiv, Equiv.coe_fn_mk,
          ringOfDiamonds_adj_iff]
        rcases hcov z with rfl | rfl | rfl | rfl <;> rcases hcov w with rfl | rfl | rfl | rfl
        all_goals
          simp [mapFin, hab, hab.symm, hca, hca.symm, hcb, hcb.symm, hda, hda.symm, hdb, hdb.symm,
            hcd_ne, hcd_ne.symm]
      | inr dv =>
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff]
        rcases hcov z with rfl | rfl | rfl | rfl <;> cases dv <;>
          simp [mapFin, hab, hab.symm, hca, hcb, hda, hdb, hcd_ne.symm]
    | inr dv =>
      cases y with
      | inl w =>
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff]
        rcases hcov w with rfl | rfl | rfl | rfl <;> cases dv <;>
          simp [mapFin, hab, hab.symm, hca, hcb, hda, hdb, hcd_ne.symm]
      | inr dw =>
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff]
        cases dv <;> cases dw <;> simp
  obtain ⟨Φ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Φ⟩

private theorem ringOfDiamonds_rotate_iso (k : ℕ) (hk : 2 ≤ k) (j : Fin k) :
    let rot : Fin k → Fin k := fun i ↦ ⟨(i.1 + (k - 1 - j.1)) % k, Nat.mod_lt _ (by omega)⟩
    ∃ Φ : (ringOfDiamonds k hk).Iso (ringOfDiamonds k hk),
      ∀ (i : Fin k) (d : DiamondVert) (hmem : (i, d) ∈ V(ringOfDiamonds k hk)),
        (Φ.vertexEquiv ⟨(i, d), hmem⟩).1 = (rot i, d) := by
  intro rot
  have hS : (ringOfDiamonds k hk).Simple := ringOfDiamonds_simple k hk
  have hVr : ∀ p : Fin k × DiamondVert, p ∈ V(ringOfDiamonds k hk) := fun _ ↦ by
    rw [vertexSet_ringOfDiamonds]; trivial
  let invRot : Fin k → Fin k := fun i ↦ ⟨(i.1 + j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hleft : ∀ i : Fin k, invRot (rot i) = i := fun i ↦ by
    apply Fin.ext
    dsimp [rot, invRot]
    have h1 : (i.1 + (k - 1 - j.1)) % k + j.1 + 1 =
        ((i.1 + (k - 1 - j.1)) % k + (j.1 + 1)) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : i.1 + (k - 1 - j.1) + (j.1 + 1) = i.1 + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hright : ∀ i : Fin k, rot (invRot i) = i := fun i ↦ by
    apply Fin.ext
    dsimp [rot, invRot]
    rw [Nat.mod_add_mod]
    have h2 : i.1 + j.1 + 1 + (k - 1 - j.1) = i.1 + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hsucc : ∀ a b : Fin k, (rot b).1 = ((rot a).1 + 1) % k ↔ b.1 = (a.1 + 1) % k := fun a b ↦ by
    dsimp [rot]
    rw [Nat.mod_add_mod]
    constructor
    · intro h
      have h1 := congrArg (fun n ↦ (n + (j.1 + 1)) % k) h
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at h1
      have ha : a.1 + (k - 1 - j.1) + 1 + (j.1 + 1) = a.1 + 1 + k := by omega
      have hb : b.1 + (k - 1 - j.1) + (j.1 + 1) = b.1 + k := by omega
      rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt b.2] at h1
      exact h1
    · intro h
      rw [h, Nat.mod_add_mod]
      have : a.1 + 1 + (k - 1 - j.1) = a.1 + (k - 1 - j.1) + 1 := by omega
      rw [this]
  let vEquiv : V(ringOfDiamonds k hk) ≃ V(ringOfDiamonds k hk) :=
    { toFun := fun ⟨(i, d), _⟩ ↦ ⟨(rot i, d), hVr _⟩
      invFun := fun ⟨(i, d), _⟩ ↦ ⟨(invRot i, d), hVr _⟩
      left_inv := fun ⟨(i, d), _⟩ ↦ by apply Subtype.ext; simp [hleft]
      right_inv := fun ⟨(i, d), _⟩ ↦ by apply Subtype.ext; simp [hright] }
  obtain ⟨Φ, hΦ⟩ := iso_of_simple_adj vEquiv (fun ⟨(i₁, d₁), _⟩ ⟨(i₂, d₂), _⟩ ↦ by
    simp only [ringOfDiamonds_adj_iff, vEquiv, Equiv.coe_fn_mk]
    have heq : rot i₁ = rot i₂ ↔ i₁ = i₂ :=
      ⟨fun h ↦ by simpa [hleft] using congrArg invRot h, fun h ↦ h ▸ rfl⟩
    rw [heq, hsucc i₁ i₂, hsucc i₂ i₁])
  exact ⟨Φ, fun i d hmem ↦ by rw [hΦ]; rfl⟩

private theorem diamondReplace_ring_last_link_iso (k : ℕ) (hk : 2 ≤ k) :
    let e₀ : Fin k × RingDiamondEdge := (⟨k - 1, by omega⟩, .link)
    let u : Fin k × DiamondVert := (⟨k - 1, by omega⟩, .tail)
    let v : Fin k × DiamondVert := (⟨0, by omega⟩, .head)
    have huv : (ringOfDiamonds k hk).IsLink e₀ u v := by
      rw [ringOfDiamonds_isLink]
      left
      refine ⟨rfl, Prod.ext (Fin.ext ?_) rfl⟩
      have h1 : k - 1 + 1 = k := by omega
      change (0 : ℕ) = (k - 1 + 1) % k
      rw [h1, Nat.mod_self]
    Nonempty ((diamondReplace (ringOfDiamonds k hk) huv).Iso
      (ringOfDiamonds (k + 1) (by omega))) := by
  intro e₀ u v huv
  have hS0 : (ringOfDiamonds k hk).Simple := ringOfDiamonds_simple k hk
  have hS1 : (diamondReplace (ringOfDiamonds k hk) huv).Simple :=
    diamondReplace_simple (ringOfDiamonds k hk) huv
  have hS2 : (ringOfDiamonds (k + 1) (by omega)).Simple :=
    ringOfDiamonds_simple (k + 1) (by omega)
  have hVr : ∀ p : Fin (k + 1) × DiamondVert, p ∈ V(ringOfDiamonds (k + 1) (by omega)) :=
    fun _ ↦ by rw [vertexSet_ringOfDiamonds]; trivial
  have hVk : ∀ p : Fin k × DiamondVert, p ∈ V(ringOfDiamonds k hk) := fun _ ↦ by
    rw [vertexSet_ringOfDiamonds]; trivial
  have hVinl : ∀ p : Fin k × DiamondVert,
      Sum.inl p ∈ V(diamondReplace (ringOfDiamonds k hk) huv) := fun p ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inl ⟨p, hVk p, rfl⟩
  have hVinr : ∀ d : DiamondVert,
      Sum.inr d ∈ V(diamondReplace (ringOfDiamonds k hk) huv) := fun d ↦ by
    rw [vertexSet_diamondReplace]; exact Or.inr ⟨d, trivial, rfl⟩
  let vEquiv : V(diamondReplace (ringOfDiamonds k hk) huv) ≃
      V(ringOfDiamonds (k + 1) (by omega)) :=
    { toFun := fun ⟨x, _⟩ ↦
        match x with
        | Sum.inl (i, d) => ⟨(⟨i.1, by omega⟩, d), hVr _⟩
        | Sum.inr d => ⟨(⟨k, by omega⟩, d), hVr _⟩
      invFun := fun ⟨(i, d), _⟩ ↦
        if hi : i.1 < k then ⟨Sum.inl (⟨i.1, hi⟩, d), hVinl _⟩
        else ⟨Sum.inr d, hVinr _⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        cases x with
        | inl p => apply Subtype.ext; simp [p.1.2]
        | inr d => apply Subtype.ext; simp
      right_inv := fun ⟨(i, d), _⟩ ↦ by
        by_cases hi : i.1 < k
        · have h1 : (if h : i.1 < k then
              (⟨Sum.inl (⟨i.1, h⟩, d), hVinl _⟩ : V(diamondReplace (ringOfDiamonds k hk) huv))
              else ⟨Sum.inr d, hVinr _⟩) = ⟨Sum.inl (⟨i.1, hi⟩, d), hVinl _⟩ := by
            simp [hi]
          dsimp only
          rw [h1]
        · have h1 : (if h : i.1 < k then
              (⟨Sum.inl (⟨i.1, h⟩, d), hVinl _⟩ : V(diamondReplace (ringOfDiamonds k hk) huv))
              else ⟨Sum.inr d, hVinr _⟩) = ⟨Sum.inr d, hVinr _⟩ := by
            simp [hi]
          dsimp only
          rw [h1]
          exact Subtype.ext (Prod.ext (Fin.ext (by have := i.2; dsimp; omega)) rfl) }
  have hadj : ∀ x y : V(diamondReplace (ringOfDiamonds k hk) huv),
      (diamondReplace (ringOfDiamonds k hk) huv).Adj x.1 y.1 ↔
        (ringOfDiamonds (k + 1) (by omega)).Adj (vEquiv x).1 (vEquiv y).1 := by
    intro ⟨x, _⟩ ⟨y, _⟩
    cases x with
    | inl p =>
      rcases p with ⟨i, di⟩
      cases y with
      | inl q =>
        rcases q with ⟨j, dj⟩
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff]
        constructor
        · rintro ⟨⟨m, re⟩, hne, hlink⟩
          rw [ringOfDiamonds_isLink] at hlink
          cases re with
          | link =>
            have hm : m.1 ≠ k - 1 := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
            have hmod : (m.1 + 1) % k = m.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hmod1 : (m.1 + 1) % (k + 1) = m.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨rfl, rfl, by dsimp; omega⟩)
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩)
          | xp =>
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
              simp
          | xq =>
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
              simp
          | pq =>
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
              simp
          | yp =>
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
              simp
          | yq =>
            rcases hlink with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
              simp
        · rintro (⟨hij, hd⟩ | ⟨hdi, hdj, hmod⟩ | ⟨hdi, hdj, hmod⟩)
          · have hij' : i = j := Fin.ext (Fin.mk.inj hij)
            subst hij'
            rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(i, .xp), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .xp), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .xp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .xq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .xq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .xq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .xq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .pq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .pq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .pq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .pq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .yp), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .yp), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .yp _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .yq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .yq _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨(i, .yq), by simp [e₀],
                (ringOfDiamonds_isLink k hk i .yq _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
          · subst hdi; subst hdj
            have hi1 : i.1 + 1 < k + 1 := by omega
            rw [Nat.mod_eq_of_lt hi1] at hmod
            have hik : i.1 ≠ k - 1 := by omega
            refine ⟨(i, .link), fun h ↦ hik (Fin.ext_iff.mp (Prod.mk.inj h).1), ?_⟩
            rw [ringOfDiamonds_isLink]
            left
            refine ⟨rfl, Prod.ext (Fin.ext ?_) rfl⟩
            dsimp; rw [Nat.mod_eq_of_lt (by omega)]; exact hmod
          · subst hdi; subst hdj
            have hj1 : j.1 + 1 < k + 1 := by omega
            rw [Nat.mod_eq_of_lt hj1] at hmod
            have hjk : j.1 ≠ k - 1 := by omega
            refine ⟨(j, .link), fun h ↦ hjk (Fin.ext_iff.mp (Prod.mk.inj h).1), ?_⟩
            rw [ringOfDiamonds_isLink]
            right
            refine ⟨Prod.ext (Fin.ext ?_) rfl, rfl⟩
            dsimp; rw [Nat.mod_eq_of_lt (by omega)]; exact hmod
      | inr d =>
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff, u, v]
        have hne : (⟨i.1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ := fun h ↦ by
          have := Fin.ext_iff.mp h; dsimp at this; omega
        have hmod_k : (k + 1) % (k + 1) = 0 := Nat.mod_self _
        have hmod_i : (i.1 + 1) % (k + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hne, false_and, false_or, hmod_k, hmod_i, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨⟨hi, hdi⟩, rfl⟩ | ⟨⟨hi, hdi⟩, rfl⟩)
          · left; exact ⟨hdi, rfl, by omega⟩
          · right; exact ⟨hdi, rfl, hi⟩
        · rintro (⟨hdi, rfl, hi⟩ | ⟨hdi, rfl, hi⟩)
          · left; exact ⟨⟨by omega, hdi⟩, rfl⟩
          · right; exact ⟨⟨hi, hdi⟩, rfl⟩
    | inr d =>
      cases y with
      | inl q =>
        rcases q with ⟨j, dj⟩
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff, u, v]
        have hne : (⟨k, by omega⟩ : Fin (k + 1)) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
          have := Fin.ext_iff.mp h; dsimp at this; omega
        have hmod_k : (k + 1) % (k + 1) = 0 := Nat.mod_self _
        have hmod_j : (j.1 + 1) % (k + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hne, false_and, false_or, hmod_k, hmod_j, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro (⟨⟨hj, hdj⟩, rfl⟩ | ⟨⟨hj, hdj⟩, rfl⟩)
          · right; exact ⟨rfl, hdj, by omega⟩
          · left; exact ⟨rfl, hdj, hj⟩
        · rintro (⟨rfl, hdj, hj⟩ | ⟨rfl, hdj, hj⟩)
          · right; exact ⟨⟨hj, hdj⟩, rfl⟩
          · left; exact ⟨⟨by omega, hdj⟩, rfl⟩
      | inr d₂ =>
        simp only [diamondReplace_adj_iff, vEquiv, Equiv.coe_fn_mk, ringOfDiamonds_adj_iff]
        have hmod_k : (k + 1) % (k + 1) = 0 := Nat.mod_self _
        have hk0 : k ≠ 0 := by omega
        simp [hmod_k, hk0]
  obtain ⟨Φ, _⟩ := iso_of_simple_adj vEquiv hadj
  exact ⟨Φ⟩

/-- Replacing any link edge of a ring of `k ≥ 2` diamonds by a diamond yields a ring of `k + 1`
diamonds. -/
theorem diamondReplace_ring_link_iso_ring_succ (k : ℕ) (hk : 2 ≤ k) (j : Fin k)
    {a b : Fin k × DiamondVert} (h : (ringOfDiamonds k hk).IsLink (j, .link) a b) :
    Nonempty ((diamondReplace (ringOfDiamonds k hk) h).Iso
      (ringOfDiamonds (k + 1) (by omega))) := by
  have hS : (ringOfDiamonds k hk).Simple := ringOfDiamonds_simple k hk
  obtain ⟨Φrot, hΦrot⟩ := ringOfDiamonds_rotate_iso k hk j
  have hrot_j : (j.1 + (k - 1 - j.1)) % k = k - 1 := by
    have : j.1 + (k - 1 - j.1) = k - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hrot_next : ((j.1 + 1) % k + (k - 1 - j.1)) % k = 0 := by
    rw [Nat.mod_add_mod]
    have : j.1 + 1 + (k - 1 - j.1) = k := by omega
    rw [this, Nat.mod_self]
  let u₀ : Fin k × DiamondVert := (⟨k - 1, by omega⟩, .tail)
  let v₀ : Fin k × DiamondVert := (⟨0, by omega⟩, .head)
  have hlink_std : (ringOfDiamonds k hk).IsLink (⟨k - 1, by omega⟩, .link) u₀ v₀ := by
    rw [ringOfDiamonds_isLink]
    left
    refine ⟨rfl, Prod.ext (Fin.ext ?_) rfl⟩
    have h1 : k - 1 + 1 = k := by omega
    change (0 : ℕ) = (k - 1 + 1) % k
    rw [h1, Nat.mod_self]
  obtain ⟨Φlast⟩ := diamondReplace_ring_last_link_iso k hk
  have hlink_ab := (ringOfDiamonds_isLink k hk j .link a b).mp h
  rcases hlink_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨Φ1⟩ := diamondReplace_iso_of_iso Φrot h
    have hu : (Φrot.vertexEquiv ⟨(j, .tail), h.left_mem⟩).1 = u₀ := by
      rw [hΦrot j .tail h.left_mem]; exact Prod.ext (Fin.ext hrot_j) rfl
    have hv : (Φrot.vertexEquiv ⟨(⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, .head),
        h.right_mem⟩).1 = v₀ := by
      rw [hΦrot ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ .head h.right_mem]
      exact Prod.ext (Fin.ext hrot_next) rfl
    have hlink_im : (ringOfDiamonds k hk).IsLink
        (Φrot.edgeEquiv ⟨(j, .link), h.edge_mem⟩).1 u₀ v₀ := by
      rw [← hu, ← hv]
      exact (Φrot.map_isLink_iff ⟨(j, .link), h.edge_mem⟩ _ _).mpr h
    have heq_e : (Φrot.edgeEquiv ⟨(j, .link), h.edge_mem⟩).1 = (⟨k - 1, by omega⟩, .link) :=
      Graph.Simple.eq_of_isLink hlink_im hlink_std
    obtain ⟨Φcongr⟩ := diamondReplace_congr_iso (ringOfDiamonds k hk)
      ((Φrot.map_isLink_iff ⟨(j, .link), h.edge_mem⟩
        ⟨(j, .tail), h.left_mem⟩ ⟨_, h.right_mem⟩).mpr h) hlink_std heq_e hu hv
    exact ⟨Φ1.trans (Φcongr.trans Φlast)⟩
  · obtain ⟨Φsym⟩ := diamondReplace_symm_iso (ringOfDiamonds k hk) h
    obtain ⟨Φ1⟩ := diamondReplace_iso_of_iso Φrot h.symm
    have hu : (Φrot.vertexEquiv ⟨(j, .tail), h.symm.left_mem⟩).1 = u₀ := by
      rw [hΦrot j .tail h.symm.left_mem]; exact Prod.ext (Fin.ext hrot_j) rfl
    have hv : (Φrot.vertexEquiv ⟨(⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, .head),
        h.symm.right_mem⟩).1 = v₀ := by
      rw [hΦrot ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ .head h.symm.right_mem]
      exact Prod.ext (Fin.ext hrot_next) rfl
    have hlink_im : (ringOfDiamonds k hk).IsLink
        (Φrot.edgeEquiv ⟨(j, .link), h.symm.edge_mem⟩).1 u₀ v₀ := by
      rw [← hu, ← hv]
      exact (Φrot.map_isLink_iff ⟨(j, .link), h.symm.edge_mem⟩ _ _).mpr h.symm
    have heq_e : (Φrot.edgeEquiv ⟨(j, .link), h.symm.edge_mem⟩).1 =
        (⟨k - 1, by omega⟩, .link) :=
      Graph.Simple.eq_of_isLink hlink_im hlink_std
    obtain ⟨Φcongr⟩ := diamondReplace_congr_iso (ringOfDiamonds k hk)
      ((Φrot.map_isLink_iff ⟨(j, .link), h.symm.edge_mem⟩
        ⟨(j, .tail), h.symm.left_mem⟩ ⟨_, h.symm.right_mem⟩).mpr h.symm) hlink_std heq_e hu hv
    exact ⟨Φsym.trans (Φ1.trans (Φcongr.trans Φlast))⟩

end BasicHelpers

end Papers.arxiv_2609_28118
