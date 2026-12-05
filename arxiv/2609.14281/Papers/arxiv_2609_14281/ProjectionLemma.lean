module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick White, "Tuza's Ryser-conjecture
   claim for four-partite hypergraphs with matching number two", arXiv:2609.14281,
   https://arxiv.org/abs/2609.14281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14281.Basic

import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Projection Lemma for Intersecting `4`-Partite Hypergraphs

This module formalizes Lemma `lem:proj` and Corollary `cor:proj` from Section 2 of Patrick White's
paper on Tuza's Ryser-conjecture claim for `4`-partite hypergraphs with matching number `2`,
without any finiteness assumption on `V(F)`.

## Main declarations

- `bipartite_pairwise_inter_star`: four pairwise-intersecting bipartite edges in `A × B` all share
  a common vertex in `A` or all share a common vertex in `B`.
- `exists_four_edges_disjoint_twoPartProj`: extracts four hyperedges in `F` whose projections onto
  `P i ∪ P j` are pairwise disjoint whenever `4 ≤ (F.twoPartProj P i j).matchingNum`.
- `projectionLemma_of_four_edges`, `projectionLemma`: if `F` is an intersecting `4`-partite
  hypergraph containing four hyperedges whose `(P 0, P 1)`-bases are pairwise disjoint (or
  equivalently `4 ≤ (F.twoPartProj P 0 1).matchingNum`), then `F.vertexCoverNum ≤ 2`.
- `projectionCorollary`: contrapositive form — if `F` is an intersecting `4`-partite hypergraph
  with `3 ≤ F.vertexCoverNum`, then every two-part projection `F.twoPartProj P i j` (`i ≠ j`)
  has matching number at most `3`.

## Source correspondence

- `arXiv:2609.14281`, Section 2, Lemma `lem:proj` (`ryser42.tex:80-107`):
  `bipartite_pairwise_inter_star`, `projectionLemma_of_four_edges`, `projectionLemma`.
- `arXiv:2609.14281`, Section 2, Corollary `cor:proj` (`ryser42.tex:111-113`):
  `projectionCorollary`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_14281

open Hypergraph

section BipartiteStar

/-- Four pairwise-intersecting bipartite edges `{c t, d t}` (`t : Fin 4`) with `c t ∈ A`,
`d t ∈ B`, and `Disjoint A B` either all share a common vertex in `A` or all share a common
vertex in `B`. -/
theorem bipartite_pairwise_inter_star {V : Type*} {A B : Set V} (hAB : Disjoint A B)
    {c d : Fin 4 → V} (hc : ∀ t, c t ∈ A) (hd : ∀ t, d t ∈ B)
    (hinter : Pairwise fun s t ↦ (({c s, d s} : Set V) ∩ {c t, d t}).Nonempty) :
    (∃ v ∈ A, ∀ t, c t = v) ∨ (∃ w ∈ B, ∀ t, d t = w) := by
  have hpair : ∀ s t : Fin 4, c s = c t ∨ d s = d t := by
    intro s t
    by_cases hst : s = t
    · exact Or.inl (congrArg c hst)
    · obtain ⟨v, hvs, hvt⟩ := hinter hst
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvs hvt
      rcases hvs with rfl | rfl <;> rcases hvt with h | h
      · exact Or.inl h
      · exact absurd (h ▸ hd t) (Set.disjoint_left.mp hAB (hc s))
      · exact absurd (h ▸ hc t) (Set.disjoint_right.mp hAB (hd s))
      · exact Or.inr h
  by_cases hc0 : ∀ t : Fin 4, c t = c 0
  · exact Or.inl ⟨c 0, hc 0, hc0⟩
  · push Not at hc0
    obtain ⟨t₀, ht₀⟩ := hc0
    have hd0 : d t₀ = d 0 := (hpair t₀ 0).resolve_left ht₀
    refine Or.inr ⟨d 0, hd 0, fun t ↦ ?_⟩
    by_contra hdt
    have hct0 : c t = c 0 := (hpair t 0).resolve_right hdt
    have hctt₀ : c t = c t₀ := (hpair t t₀).resolve_right fun h ↦ hdt (h.trans hd0)
    exact ht₀ (hctt₀.symm.trans hct0)

end BipartiteStar

section ProjectionLemma

private lemma exists_four_edges_of_matchingNum {V : Type*} {H : Hypergraph V}
    (hν : 4 ≤ H.matchingNum) :
    ∃ b : Fin 4 → Set V, (∀ t, b t ∈ E(H)) ∧ Pairwise (Function.onFun Disjoint b) := by
  classical
  have h3 : (3 : ℕ∞) < H.matchingNum := lt_of_lt_of_le (by decide) hν
  rw [matchingNum_def, lt_sSup_iff] at h3
  obtain ⟨_, ⟨M, hM, rfl⟩, ha⟩ := h3
  have hM4 : (4 : ℕ∞) ≤ M.encard := Order.add_one_le_of_lt ha
  obtain ⟨M₀, hM₀M, hM₀card⟩ := Set.exists_subset_encard_eq hM4
  have hM₀ : H.IsMatching M₀ := hM.subset hM₀M
  have hM₀fin : M₀.Finite := Set.finite_of_encard_eq_coe hM₀card
  let S : Finset (Set V) := hM₀fin.toFinset
  have hScard : S.card = 4 := by
    have hcoe : (S.card : ℕ∞) = (4 : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hM₀fin.coe_toFinset, hM₀card]
    exact Nat.cast_injective hcoe
  let e : S ≃ Fin 4 := (Fintype.equivFin S).trans (finCongr (by simpa using hScard))
  let b : Fin 4 → Set V := fun t ↦ (e.symm t).1
  refine ⟨b, fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · exact hM₀.1 (hM₀fin.mem_toFinset.mp (e.symm t).2)
  · have hne : b s ≠ b t := fun heq ↦
      hst (e.symm.injective (Subtype.ext heq))
    exact hM₀.2 (hM₀fin.mem_toFinset.mp (e.symm s).2)
      (hM₀fin.mem_toFinset.mp (e.symm t).2) hne

/-- If `(F.twoPartProj P i j).matchingNum ≥ 4`, then there exist four hyperedges `f 0, ..., f 3`
in `E(F)` whose projections `f t ∩ (P i ∪ P j)` are pairwise disjoint. -/
theorem exists_four_edges_disjoint_twoPartProj {V : Type*} {F : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} {i j : Fin r} (hν : 4 ≤ (F.twoPartProj P i j).matchingNum) :
    ∃ f : Fin 4 → Set V,
      (∀ t, f t ∈ E(F)) ∧ Pairwise (Function.onFun Disjoint fun t ↦ f t ∩ (P i ∪ P j)) := by
  obtain ⟨b, hb_mem, hb_disj⟩ := exists_four_edges_of_matchingNum hν
  choose f hf hfb using fun t ↦ mem_twoPartProj_edgeSet_iff.mp (hb_mem t)
  refine ⟨f, hf, fun s t hst ↦ ?_⟩
  simpa only [Function.onFun, hfb s, hfb t] using hb_disj hst

private lemma mem_part_of_mem_edge {V : Type*} {F : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : F.IsPartiteWith P) {e : Set V} (he : e ∈ E(F)) {v : V} (hv : v ∈ e) :
    ∃ i : Fin r, v ∈ P i :=
  Set.mem_iUnion.mp (hP.iUnion_eq ▸ F.mem_vertexSet_of_mem_edgeSet he hv)

private lemma encard_pair_le_two {V : Type*} (x y : V) :
    ({x, y} : Set V).encard ≤ 2 := by
  calc
    ({x, y} : Set V).encard ≤ ({y} : Set V).encard + 1 := Set.encard_insert_le {y} x
    _ = 2 := by simp [one_add_one_eq_two]

private lemma projectionLemma_of_star_two {V : Type*} {F : Hypergraph V} {P : Fin 4 → Set V}
    (hP : F.IsPartiteWith P) (hinter : E(F).Intersecting) {f : Fin 4 → Set V}
    (hf : ∀ t : Fin 4, f t ∈ E(F))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (f t)))
    {c : V} (hc : ∀ t : Fin 4, hP.partVertex (hf t) 2 = c) :
    F.vertexCoverNum ≤ 2 := by
  classical
  let a : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 0
  let b : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 1
  let d : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 3
  have ha_inj : Function.Injective a := by
    intro s t heq
    by_contra hst
    have hs : a s ∈ edgeBase P (f s) := mem_edgeBase_iff.mpr
      ⟨hP.partVertex_mem_edge (hf s) 0, Or.inl (hP.partVertex_mem_part (hf s) 0)⟩
    have ht : a t ∈ edgeBase P (f t) := mem_edgeBase_iff.mpr
      ⟨hP.partVertex_mem_edge (hf t) 0, Or.inl (hP.partVertex_mem_part (hf t) 0)⟩
    exact Set.disjoint_left.mp (hdisj hst) hs (heq ▸ ht)
  have hb_inj : Function.Injective b := by
    intro s t heq
    by_contra hst
    have hs : b s ∈ edgeBase P (f s) := mem_edgeBase_iff.mpr
      ⟨hP.partVertex_mem_edge (hf s) 1, Or.inr (hP.partVertex_mem_part (hf s) 1)⟩
    have ht : b t ∈ edgeBase P (f t) := mem_edgeBase_iff.mpr
      ⟨hP.partVertex_mem_edge (hf t) 1, Or.inr (hP.partVertex_mem_part (hf t) 1)⟩
    exact Set.disjoint_left.mp (hdisj hst) hs (heq ▸ ht)
  let D₂ : Set V := {y : V | ∃ s t : Fin 4, s ≠ t ∧ d s = y ∧ d t = y}
  have hD₂ : ∀ {g : Set V} (hg : g ∈ E(F)), c ∉ g → hP.partVertex hg 3 ∈ D₂ := by
    intro g hg hcg
    let S₀ : Finset (Fin 4) := Finset.univ.filter fun t ↦ a t = hP.partVertex hg 0
    let S₁ : Finset (Fin 4) := Finset.univ.filter fun t ↦ b t = hP.partVertex hg 1
    have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      exact ha_inj (hs.trans ht.symm)
    have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      exact hb_inj (hs.trans ht.symm)
    let S : Finset (Fin 4) := Finset.univ \ (S₀ ∪ S₁)
    have hScard : 1 < S.card := by
      have hsub : (S₀ ∪ S₁).card ≤ 2 :=
        (Finset.card_union_le S₀ S₁).trans (Nat.add_le_add hS₀ hS₁)
      have hle4 : (S₀ ∪ S₁).card ≤ 4 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have hcompl : S.card = 4 - (S₀ ∪ S₁).card := by
        simp [S, Finset.card_sdiff]
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hScard
    have hhit : ∀ u ∈ S, d u = hP.partVertex hg 3 := by
      intro u hu
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        S₀, S₁, Finset.mem_filter, true_and, not_or] at hu
      obtain ⟨v, hvg, hvf⟩ := hinter.exists_mem_set hg (hf u)
      obtain ⟨i, hvi⟩ := mem_part_of_mem_edge hP (hf u) hvf
      fin_cases i
      · exfalso
        exact hu.1 ((hP.partVertex_eq_of_mem (hf u) hvf hvi).trans
          (hP.partVertex_eq_of_mem hg hvg hvi).symm)
      · exfalso
        exact hu.2 ((hP.partVertex_eq_of_mem (hf u) hvf hvi).trans
          (hP.partVertex_eq_of_mem hg hvg hvi).symm)
      · exfalso
        have hvc : v = c := (hP.partVertex_eq_of_mem (hf u) hvf hvi).symm.trans (hc u)
        exact hcg (hvc ▸ hvg)
      · exact (hP.partVertex_eq_of_mem (hf u) hvf hvi).trans
          (hP.partVertex_eq_of_mem hg hvg hvi).symm
    exact ⟨s, t, hst, hhit s hs, hhit t ht⟩
  by_cases hsub : D₂.Subsingleton
  · by_cases hemp : D₂ = ∅
    · have hcov : F.IsVertexCover {c} := by
        rw [isVertexCover_iff]
        intro g hg
        by_cases hcg : c ∈ g
        · exact ⟨c, hcg, rfl⟩
        · exfalso
          have hd₂ : hP.partVertex hg 3 ∈ D₂ := hD₂ hg hcg
          rw [hemp] at hd₂
          exact hd₂
      calc
        F.vertexCoverNum ≤ ({c} : Set V).encard := hcov.vertexCoverNum_le_encard
        _ = 1 := Set.encard_singleton c
        _ ≤ 2 := by decide
    · obtain ⟨d_star, hd_star⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hcov : F.IsVertexCover {c, d_star} := by
        rw [isVertexCover_iff]
        intro g hg
        by_cases hcg : c ∈ g
        · exact ⟨c, hcg, Or.inl rfl⟩
        · have heq : hP.partVertex hg 3 = d_star := hsub (hD₂ hg hcg) hd_star
          exact ⟨d_star, heq ▸ hP.partVertex_mem_edge hg 3, Or.inr rfl⟩
      exact hcov.vertexCoverNum_le_encard.trans (encard_pair_le_two c d_star)
  · simp only [Set.Subsingleton, not_forall] at hsub
    obtain ⟨p, hp, q, hq, hpq⟩ := hsub
    let Ap : Finset (Fin 4) := Finset.univ.filter fun t ↦ d t = p
    let Aq : Finset (Fin 4) := Finset.univ.filter fun t ↦ d t = q
    have hAp_ge : 2 ≤ Ap.card := by
      obtain ⟨s, t, hst, hs, ht⟩ := hp
      exact Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
        t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hst⟩
    have hAq_ge : 2 ≤ Aq.card := by
      obtain ⟨s, t, hst, hs, ht⟩ := hq
      exact Finset.one_lt_card.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
        t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hst⟩
    have hdisjA : Disjoint Ap Aq := by
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Ap, Aq, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hpq (ht₁.symm.trans ht₂)
    have hsumA : (Ap ∪ Aq).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hcard_union : (Ap ∪ Aq).card = Ap.card + Aq.card :=
      Finset.card_union_of_disjoint hdisjA
    have hAp_eq : Ap.card = 2 := by omega
    have hAq_eq : Aq.card = 2 := by omega
    have hApq_univ : Ap ∪ Aq = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard_union, hAp_eq, hAq_eq]
      exact Fintype.card_fin 4
    have hd_pq : ∀ t : Fin 4, d t = p ∨ d t = q := fun t ↦ by
      have ht : t ∈ Ap ∪ Aq := hApq_univ ▸ Finset.mem_univ t
      rcases Finset.mem_union.mp ht with htp | htq
      · exact Or.inl (Finset.mem_filter.mp htp).2
      · exact Or.inr (Finset.mem_filter.mp htq).2
    have hvert_pq : ∀ {g : Set V} (hg : g ∈ E(F)),
        c ∉ g → hP.partVertex hg 3 = p ∨ hP.partVertex hg 3 = q := by
      intro g hg hcg
      obtain ⟨s, -, -, hs, -⟩ := hD₂ hg hcg
      exact hs ▸ hd_pq s
    obtain ⟨t₁, t₂, ht₁₂, hAp_set⟩ := Finset.card_eq_two.mp hAp_eq
    obtain ⟨t₃, t₄, ht₃₄, hAq_set⟩ := Finset.card_eq_two.mp hAq_eq
    have hd₁ : d t₁ = p := by
      have ht₁ : t₁ ∈ Ap := hAp_set ▸ Finset.mem_insert_self t₁ {t₂}
      exact (Finset.mem_filter.mp ht₁).2
    have hd₂ : d t₂ = p := by
      have ht₂ : t₂ ∈ Ap := hAp_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)
      exact (Finset.mem_filter.mp ht₂).2
    have hd₃ : d t₃ = q := by
      have ht₃ : t₃ ∈ Aq := hAq_set ▸ Finset.mem_insert_self t₃ {t₄}
      exact (Finset.mem_filter.mp ht₃).2
    have hd₄ : d t₄ = q := by
      have ht₄ : t₄ ∈ Aq := hAq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₄)
      exact (Finset.mem_filter.mp ht₄).2
    have hbase_pair : ∀ {g : Set V} (hg : g ∈ E(F)), c ∉ g →
        ∀ {u w : Fin 4}, u ≠ w → d u ≠ hP.partVertex hg 3 → d w ≠ hP.partVertex hg 3 →
          edgeBase P g ⊆ edgeBase P (f u) ∪ edgeBase P (f w) := by
      intro g hg hcg u w huw hdu hdw
      have hhit_base : ∀ {t : Fin 4}, d t ≠ hP.partVertex hg 3 →
          hP.partVertex hg 0 = a t ∨ hP.partVertex hg 1 = b t := by
        intro t hdt
        obtain ⟨v, hvg, hvf⟩ := hinter.exists_mem_set hg (hf t)
        obtain ⟨i, hvi⟩ := mem_part_of_mem_edge hP (hf t) hvf
        fin_cases i
        · exact Or.inl ((hP.partVertex_eq_of_mem hg hvg hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvf hvi).symm)
        · exact Or.inr ((hP.partVertex_eq_of_mem hg hvg hvi).trans
            (hP.partVertex_eq_of_mem (hf t) hvf hvi).symm)
        · exfalso
          have hvc : v = c := (hP.partVertex_eq_of_mem (hf t) hvf hvi).symm.trans (hc t)
          exact hcg (hvc ▸ hvg)
        · exfalso
          exact hdt ((hP.partVertex_eq_of_mem (hf t) hvf hvi).trans
            (hP.partVertex_eq_of_mem hg hvg hvi).symm)
      have h01 : (hP.partVertex hg 0 = a u ∧ hP.partVertex hg 1 = b w) ∨
          (hP.partVertex hg 0 = a w ∧ hP.partVertex hg 1 = b u) := by
        rcases hhit_base hdu with h0u | h1u <;> rcases hhit_base hdw with h0w | h1w
        · exact absurd (ha_inj (h0u.symm.trans h0w)) huw
        · exact Or.inl ⟨h0u, h1w⟩
        · exact Or.inr ⟨h0w, h1u⟩
        · exact absurd (hb_inj (h1u.symm.trans h1w)) huw
      rw [edgeBase_eq_pair hP hg]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hv with rfl | rfl
      · exact Or.inl (mem_edgeBase_iff.mpr
          ⟨h0 ▸ hP.partVertex_mem_edge (hf u) 0, Or.inl (h0 ▸ hP.partVertex_mem_part (hf u) 0)⟩)
      · exact Or.inr (mem_edgeBase_iff.mpr
          ⟨h1 ▸ hP.partVertex_mem_edge (hf w) 1, Or.inr (h1 ▸ hP.partVertex_mem_part (hf w) 1)⟩)
      · exact Or.inr (mem_edgeBase_iff.mpr
          ⟨h0 ▸ hP.partVertex_mem_edge (hf w) 0, Or.inl (h0 ▸ hP.partVertex_mem_part (hf w) 0)⟩)
      · exact Or.inl (mem_edgeBase_iff.mpr
          ⟨h1 ▸ hP.partVertex_mem_edge (hf u) 1, Or.inr (h1 ▸ hP.partVertex_mem_part (hf u) 1)⟩)
    have hdisj_34_12 : Disjoint (edgeBase P (f t₃) ∪ edgeBase P (f t₄))
        (edgeBase P (f t₁) ∪ edgeBase P (f t₂)) := by
      have h31 : t₃ ≠ t₁ := fun h ↦ hpq (hd₁.symm.trans (h ▸ hd₃))
      have h32 : t₃ ≠ t₂ := fun h ↦ hpq (hd₂.symm.trans (h ▸ hd₃))
      have h41 : t₄ ≠ t₁ := fun h ↦ hpq (hd₁.symm.trans (h ▸ hd₄))
      have h42 : t₄ ≠ t₂ := fun h ↦ hpq (hd₂.symm.trans (h ▸ hd₄))
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Set.disjoint_union_right.mpr ⟨hdisj h31, hdisj h32⟩
      · exact Set.disjoint_union_right.mpr ⟨hdisj h41, hdisj h42⟩
    have hsame2 : ∀ {g h : Set V} (hg : g ∈ E(F)) (hh : h ∈ E(F)),
        c ∉ g → c ∉ h → hP.partVertex hg 3 = p → hP.partVertex hh 3 = q →
          hP.partVertex hg 2 = hP.partVertex hh 2 := by
      intro g h hg hh hcg hch hgp hhq
      have hbg : edgeBase P g ⊆ edgeBase P (f t₃) ∪ edgeBase P (f t₄) :=
        hbase_pair hg hcg ht₃₄ (hgp ▸ hd₃ ▸ Ne.symm hpq) (hgp ▸ hd₄ ▸ Ne.symm hpq)
      have hbh : edgeBase P h ⊆ edgeBase P (f t₁) ∪ edgeBase P (f t₂) :=
        hbase_pair hh hch ht₁₂ (hhq ▸ hd₁ ▸ hpq) (hhq ▸ hd₂ ▸ hpq)
      have hdisj_gh : Disjoint (edgeBase P g) (edgeBase P h) :=
        hdisj_34_12.mono hbg hbh
      obtain ⟨v, hvg, hvh⟩ := hinter.exists_mem_set hg hh
      obtain ⟨i, hvi⟩ := mem_part_of_mem_edge hP hg hvg
      fin_cases i
      · exact False.elim (Set.disjoint_left.mp hdisj_gh
          (mem_edgeBase_iff.mpr ⟨hvg, Or.inl hvi⟩) (mem_edgeBase_iff.mpr ⟨hvh, Or.inl hvi⟩))
      · exact False.elim (Set.disjoint_left.mp hdisj_gh
          (mem_edgeBase_iff.mpr ⟨hvg, Or.inr hvi⟩) (mem_edgeBase_iff.mpr ⟨hvh, Or.inr hvi⟩))
      · exact (hP.partVertex_eq_of_mem hg hvg hvi).trans
          (hP.partVertex_eq_of_mem hh hvh hvi).symm
      · exfalso
        have hp_eq_q : p = q := by
          calc
            p = hP.partVertex hg 3 := hgp.symm
            _ = v := hP.partVertex_eq_of_mem hg hvg hvi
            _ = hP.partVertex hh 3 := (hP.partVertex_eq_of_mem hh hvh hvi).symm
            _ = q := hhq
        exact hpq hp_eq_q
    by_cases hhasP : ∃ g : Set V, ∃ hg : g ∈ E(F), c ∉ g ∧ hP.partVertex hg 3 = p
    · by_cases hhasQ : ∃ h : Set V, ∃ hh : h ∈ E(F), c ∉ h ∧ hP.partVertex hh 3 = q
      · obtain ⟨g₀, hg₀, hcg₀, hg₀p⟩ := hhasP
        obtain ⟨h₀, hh₀, hch₀, hh₀q⟩ := hhasQ
        let c_star : V := hP.partVertex hh₀ 2
        have hg₀_star : hP.partVertex hg₀ 2 = c_star :=
          hsame2 hg₀ hh₀ hcg₀ hch₀ hg₀p hh₀q
        have hcov : F.IsVertexCover {c, c_star} := by
          rw [isVertexCover_iff]
          intro e he
          by_cases hce : c ∈ e
          · exact ⟨c, hce, Or.inl rfl⟩
          · refine ⟨c_star, ?_, Or.inr rfl⟩
            rcases hvert_pq he hce with hep | heq
            · have he_eq : hP.partVertex he 2 = c_star :=
                hsame2 he hh₀ hce hch₀ hep hh₀q
              exact he_eq ▸ hP.partVertex_mem_edge he 2
            · have he_eq : hP.partVertex he 2 = c_star :=
                (hsame2 hg₀ he hcg₀ hce hg₀p heq).symm.trans hg₀_star
              exact he_eq ▸ hP.partVertex_mem_edge he 2
        exact hcov.vertexCoverNum_le_encard.trans (encard_pair_le_two c c_star)
      · have hcov : F.IsVertexCover {c, p} := by
          rw [isVertexCover_iff]
          intro e he
          by_cases hce : c ∈ e
          · exact ⟨c, hce, Or.inl rfl⟩
          · rcases hvert_pq he hce with hep | heq
            · exact ⟨p, hep ▸ hP.partVertex_mem_edge he 3, Or.inr rfl⟩
            · exact absurd ⟨e, he, hce, heq⟩ hhasQ
        exact hcov.vertexCoverNum_le_encard.trans (encard_pair_le_two c p)
    · have hcov : F.IsVertexCover {c, q} := by
        rw [isVertexCover_iff]
        intro e he
        by_cases hce : c ∈ e
        · exact ⟨c, hce, Or.inl rfl⟩
        · rcases hvert_pq he hce with hep | heq
          · exact absurd ⟨e, he, hce, hep⟩ hhasP
          · exact ⟨q, heq ▸ hP.partVertex_mem_edge he 3, Or.inr rfl⟩
      exact hcov.vertexCoverNum_le_encard.trans (encard_pair_le_two c q)

/-- **Projection lemma (`lem:proj`, explicit four-edge form).** If `F` is an intersecting
`4`-partite hypergraph with explicit partition `P` and contains four hyperedges whose bases
`edgeBase P (f t)` are pairwise disjoint, then `F.vertexCoverNum ≤ 2`. -/
theorem projectionLemma_of_four_edges {V : Type*} {F : Hypergraph V} {P : Fin 4 → Set V}
    (hP : F.IsPartiteWith P) (hinter : E(F).Intersecting) {f : Fin 4 → Set V}
    (hf : ∀ t : Fin 4, f t ∈ E(F))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (f t))) :
    F.vertexCoverNum ≤ 2 := by
  let c : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 4 → V := fun t ↦ hP.partVertex (hf t) 3
  have hlabel_inter : Pairwise fun s t ↦ (({c s, d s} : Set V) ∩ {c t, d t}).Nonempty := by
    intro s t hst
    obtain ⟨v, hvs, hvt⟩ := hinter.exists_mem_set (hf s) (hf t)
    obtain ⟨i, hvi⟩ := mem_part_of_mem_edge hP (hf s) hvs
    fin_cases i
    · exfalso
      exact Set.disjoint_left.mp (hdisj hst)
        (mem_edgeBase_iff.mpr ⟨hvs, Or.inl hvi⟩) (mem_edgeBase_iff.mpr ⟨hvt, Or.inl hvi⟩)
    · exfalso
      exact Set.disjoint_left.mp (hdisj hst)
        (mem_edgeBase_iff.mpr ⟨hvs, Or.inr hvi⟩) (mem_edgeBase_iff.mpr ⟨hvt, Or.inr hvi⟩)
    · refine ⟨v, ?_, ?_⟩
      · exact Or.inl (hP.partVertex_eq_of_mem (hf s) hvs hvi).symm
      · exact Or.inl (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm
    · refine ⟨v, ?_, ?_⟩
      · exact Or.inr (hP.partVertex_eq_of_mem (hf s) hvs hvi).symm
      · exact Or.inr (hP.partVertex_eq_of_mem (hf t) hvt hvi).symm
  have hc_mem : ∀ t, c t ∈ P 2 := fun t ↦ hP.partVertex_mem_part (hf t) 2
  have hd_mem : ∀ t, d t ∈ P 3 := fun t ↦ hP.partVertex_mem_part (hf t) 3
  rcases bipartite_pairwise_inter_star (hP.part_disjoint (by decide : (2 : Fin 4) ≠ 3))
      hc_mem hd_mem hlabel_inter with ⟨c_star, -, hc_eq⟩ | ⟨d_star, -, hd_eq⟩
  · exact projectionLemma_of_star_two hP hinter hf hdisj hc_eq
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hP' : F.IsPartiteWith (P ∘ σ) := hP.perm σ
    have hdisj' : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase (P ∘ σ) (f t)) := by
      have h0 : (P ∘ σ) 0 = P 0 := congrArg P (by decide : σ 0 = 0)
      have h1 : (P ∘ σ) 1 = P 1 := congrArg P (by decide : σ 1 = 1)
      simpa only [Function.onFun, edgeBase_def, h0, h1] using hdisj
    have hd' : ∀ t : Fin 4, hP'.partVertex (hf t) 2 = d_star := fun t ↦ by
      have h2 : (P ∘ σ) 2 = P 3 := congrArg P (by decide : σ 2 = 3)
      calc
        hP'.partVertex (hf t) 2 = d t :=
          hP'.partVertex_eq_of_mem (hf t) (hP.partVertex_mem_edge (hf t) 3)
            (h2 ▸ hP.partVertex_mem_part (hf t) 3)
        _ = d_star := hd_eq t
    exact projectionLemma_of_star_two hP' hinter hf hdisj' hd'

/-- **Projection lemma (`lem:proj`).** If `F` is an intersecting `4`-partite hypergraph with
explicit partition `P` and `4 ≤ (F.twoPartProj P 0 1).matchingNum`, then
`F.vertexCoverNum ≤ 2`. -/
theorem projectionLemma {V : Type*} {F : Hypergraph V} {P : Fin 4 → Set V}
    (hP : F.IsPartiteWith P) (hinter : E(F).Intersecting)
    (hν : 4 ≤ (F.twoPartProj P 0 1).matchingNum) :
    F.vertexCoverNum ≤ 2 := by
  obtain ⟨f, hf, hdisj⟩ := exists_four_edges_disjoint_twoPartProj hν
  have hdisj' : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (f t)) := by
    simpa only [Function.onFun, edgeBase_def] using hdisj
  exact projectionLemma_of_four_edges hP hinter hf hdisj'

private lemma exists_perm_zero_one {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  let σ₁ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i
  let j' : Fin (n + 2) := σ₁.symm j
  have hj'0 : j' ≠ 0 := fun h ↦ by
    apply hij
    have h0 := congrArg σ₁ h
    simpa [σ₁, j'] using h0.symm
  let σ : Equiv.Perm (Fin (n + 2)) := σ₁ * Equiv.swap 1 j'
  refine ⟨σ, ?_, ?_⟩
  · have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm]
  · simp [σ, j']

/-- **Projection corollary (`cor:proj`).** If `F` is an intersecting `4`-partite hypergraph with
explicit partition `P` and `3 ≤ F.vertexCoverNum`, then for any distinct parts `i ≠ j`, the
two-part projection `F.twoPartProj P i j` has matching number at most `3`. -/
theorem projectionCorollary {V : Type*} {F : Hypergraph V} {P : Fin 4 → Set V}
    (hP : F.IsPartiteWith P) (hinter : E(F).Intersecting)
    (hτ : 3 ≤ F.vertexCoverNum) {i j : Fin 4} (hij : i ≠ j) :
    (F.twoPartProj P i j).matchingNum ≤ 3 := by
  by_contra! hgt
  have h4 : 4 ≤ (F.twoPartProj P i j).matchingNum := Order.add_one_le_of_lt hgt
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
  have hproj : F.twoPartProj (P ∘ σ) 0 1 = F.twoPartProj P i j := by
    ext x <;> simp [twoPartProj_vertexSet, mem_twoPartProj_edgeSet_iff, hσ0, hσ1]
  have hle2 : F.vertexCoverNum ≤ 2 :=
    projectionLemma (hP.perm σ) hinter (hproj ▸ h4)
  have h32 : (3 : ℕ∞) ≤ 2 := hτ.trans hle2
  exact absurd h32 (by decide)

end ProjectionLemma

end Papers.arxiv_2609_14281
