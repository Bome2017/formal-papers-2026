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
public import Papers.arxiv_2609_14281.ProjectionLemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Tuza's Ryser-Conjecture Claim for `4`-Partite Hypergraphs with Matching Number `2`

This module formalizes Theorem `thm:main` and its Section 3 proof from Patrick White's paper
`arXiv:2609.14281` ("Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
number two"), first on finite-vertex hypergraphs via Steps 1–5 and then lifted to arbitrary ground
types `V : Type*` by finite-subhypergraph compactness. All proofs use only standard Lean axioms.

## Main declarations

- `disjointNeighborhood_vertexCoverNum_eq_three`: Step 1 — every disjointness neighborhood `D(e)`
  has vertex-cover number `3` when `τ(H) ≥ 7` and `ν(H) ≤ 2`.
- `exists_seven_edges_disjoint_bases`: Step 2 — existence of seven hyperedges with pairwise
  disjoint `(P 0, P 1)`-bases when `τ(H) ≥ 7`.
- `forall_edge_meets_two_labels`: Step 3 — every hyperedge's label meets at least two of the
  seven labels.
- `ryser_four_of_matchingNum_le_two_finite`, `ryser_four_two_finite`: finite-vertex case of
  Theorem `thm:main` (`τ(H) ≤ 6` for `4`-partite `H` with `ν(H) ≤ 2` / `ν(H) = 2`).
- `ryser_four_of_matchingNum_le_two`, `ryser_four_two`: general ground-type `V : Type*` forms of
  Theorem `thm:main` lifted via `vertexCoverNum_le_of_forall_finset_subhypergraph`.
- `ryserConjectureFor_four_of_matchingNum_le_two`: finite `Fin n` Ryser bound
  `H.vertexCoverNum ≤ 3 * H.matchingNum` for `4`-partite `H` with `ν(H) ≤ 2`.

## Source correspondence

- `arXiv:2609.14281`, Section 1, Theorem `thm:main` (`ryser42.tex:53-55`): `ryser_four_two` and
  `ryser_four_of_matchingNum_le_two`.
- `arXiv:2609.14281`, Section 3, Steps 1–5 (`ryser42.tex:116-171`):
  `disjointNeighborhood_vertexCoverNum_eq_three`, `exists_seven_edges_disjoint_bases`,
  `forall_edge_meets_two_labels`, and `ryser_four_of_matchingNum_le_two_finite`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_14281

open Hypergraph

section FiniteHelpers

private lemma disjoint_baseParts_labelParts {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) : Disjoint (P 0 ∪ P 1) (P 2 ∪ P 3) := by
  refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
  · exact Set.disjoint_union_right.mpr
      ⟨hP.part_disjoint (by decide), hP.part_disjoint (by decide)⟩
  · exact Set.disjoint_union_right.mpr
      ⟨hP.part_disjoint (by decide), hP.part_disjoint (by decide)⟩

private lemma exists_finset_isVertexCover_of_le {V : Type*} {G : Hypergraph V} {k : ℕ}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (hτ : G.vertexCoverNum ≤ k) :
    ∃ T : Finset V, (T : Set V) ⊆ V(G) ∧ T.card ≤ k ∧ G.IsVertexCover (T : Set V) := by
  classical
  have hcov_ne : (Set.encard '' {T : Set V | G.IsVertexCover T}).Nonempty :=
    ⟨V(G).encard, V(G), G.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hne, rfl⟩
  obtain ⟨T₀, hT₀, hT₀eq⟩ := csInf_mem hcov_ne
  have hT₁cov : G.IsVertexCover (T₀ ∩ V(G)) := hT₀.inter_vertexSet
  have hT₁fin : (T₀ ∩ V(G)).Finite := hV.subset Set.inter_subset_right
  refine ⟨hT₁fin.toFinset, ?_, ?_, ?_⟩
  · rw [hT₁fin.coe_toFinset]
    exact Set.inter_subset_right
  · have hcard : (hT₁fin.toFinset.card : ℕ∞) ≤ (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hT₁fin.coe_toFinset]
      exact (Set.encard_le_encard Set.inter_subset_left).trans (hT₀eq.symm ▸ hτ)
    exact Nat.cast_le.mp hcard
  · rwa [hT₁fin.coe_toFinset]

private lemma vertexCoverNum_le_of_finset_isVertexCover {V : Type*} {H : Hypergraph V} {k : ℕ}
    {C : Finset V} (hC : H.IsVertexCover (C : Set V)) (hcard : C.card ≤ k) :
    H.vertexCoverNum ≤ k := by
  calc
    H.vertexCoverNum ≤ (C : Set V).encard := hC.vertexCoverNum_le_encard
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hcard

private lemma isPartiteWith_twoParts {V : Type*} {A B : Set V} (hAB : Disjoint A B)
    {G : Hypergraph V} (hV : V(G) = A ∪ B)
    (hE : ∀ ℓ ∈ E(G), ∃ x ∈ A, ∃ y ∈ B, ℓ = {x, y}) :
    G.IsPartiteWith ![A, B] := by
  rw [isPartiteWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hAB
    · exact hAB.symm
    · exact absurd rfl hij
  · ext v
    simp [hV, Fin.exists_fin_two]
  · intro ℓ hℓ i
    obtain ⟨x, hx, y, hy, rfl⟩ := hE ℓ hℓ
    fin_cases i
    · refine ⟨x, ⟨Set.mem_insert x {y}, by simpa using hx⟩, ?_⟩
      rintro w ⟨hw, hwA⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hwy
      · rfl
      · rw [Set.mem_singleton_iff] at hwy
        exact absurd (hwy ▸ hy) (Set.disjoint_left.mp hAB (by simpa using hwA))
    · refine ⟨y, ⟨Set.mem_insert_of_mem x (Set.mem_singleton y), by simpa using hy⟩, ?_⟩
      rintro w ⟨hw, hwB⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hwy
      · exact absurd hx (Set.disjoint_right.mp hAB (by simpa using hwB))
      · exact Set.mem_singleton_iff.mp hwy

private lemma two_le_card_filter_of_encard {p : Fin 7 → Prop} [DecidablePred p]
    (h : 2 ≤ {t : Fin 7 | p t}.encard) :
    2 ≤ (Finset.univ.filter p).card := by
  have hcoe : ((Finset.univ.filter p : Finset (Fin 7)) : Set (Fin 7)) = {t : Fin 7 | p t} := by
    ext t
    simp
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard] at h
  exact Nat.cast_le.mp h

end FiniteHelpers

section StepsOneToThree

/-- Every disjointness neighborhood `D(e)` in a finite `4`-partite hypergraph with matching
number at most `2` and vertex-cover number at least `7` has vertex-cover number `3`. -/
theorem disjointNeighborhood_vertexCoverNum_eq_three {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 2)
    (hτ : 7 ≤ H.vertexCoverNum) {e : Set V} (he : e ∈ E(H)) :
    (disjointNeighborhood H e).vertexCoverNum = 3 := by
  have hne : H.HasNonemptyEdges := hp.hasNonemptyEdges (by omega)
  have hinter : E(disjointNeighborhood H e).Intersecting :=
    disjointNeighborhood_intersecting_of_matchingNum_le_two hne hν he
  have hpD : (disjointNeighborhood H e).IsPartite 4 := isPartite_disjointNeighborhood hp e
  have hVD : V(disjointNeighborhood H e).Finite := by
    rw [disjointNeighborhood_vertexSet]
    exact hV
  have hle3 : (disjointNeighborhood H e).vertexCoverNum ≤ 3 :=
    hpD.vertexCoverNum_le_three_of_intersecting hVD hinter
  have hge3 : 3 ≤ (disjointNeighborhood H e).vertexCoverNum := by
    by_contra! hlt
    have hle2 : (disjointNeighborhood H e).vertexCoverNum ≤ 2 := Order.le_of_lt_add_one hlt
    have he_fin : e.Finite := hp.isUniform.finite_of_mem he
    have he_encard : e.encard = 4 := by
      rw [← he_fin.cast_ncard_eq, hp.isUniform.ncard_eq he]
      rfl
    have hH6 : H.vertexCoverNum ≤ 6 := by
      calc
        H.vertexCoverNum ≤ e.encard + (disjointNeighborhood H e).vertexCoverNum :=
          vertexCoverNum_le_edge_add_disjointNeighborhood H e
        _ ≤ 4 + 2 := add_le_add he_encard.le hle2
        _ = 6 := rfl
    have h76 : (7 : ℕ∞) ≤ 6 := hτ.trans hH6
    exact absurd h76 (by decide)
  exact le_antisymm hle3 hge3

/-- If a finite `4`-partite hypergraph `H` with explicit partition `P` has vertex-cover number at
least `7`, then `H` contains seven hyperedges whose `(P 0, P 1)`-bases are pairwise disjoint. -/
theorem exists_seven_edges_disjoint_bases {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hV : V(H).Finite) (hP : H.IsPartiteWith P) (hτ : 7 ≤ H.vertexCoverNum) :
    ∃ m : Fin 7 → Set V,
      (∀ t, m t ∈ E(H)) ∧ Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (m t)) := by
  classical
  have hle : H.vertexCoverNum ≤ (H.twoPartProj P 0 1).matchingNum := by
    simpa [restrictedProjGraph_empty] using
      vertexCoverNum_le_encard_add_restrictedProjGraph_matchingNum hP hV ∅
  have h7 : (7 : ℕ∞) ≤ (H.twoPartProj P 0 1).matchingNum := hτ.trans hle
  have hfin_proj : V(H.twoPartProj P 0 1).Finite :=
    hP.twoPartProj_vertexSet_finite hV 0 1
  obtain ⟨M, hM, hMcard⟩ :=
    exists_finset_matching_encard_eq_matchingNum (matchingNum_lt_top hfin_proj)
  have h7M : 7 ≤ M.card := by
    have hcoe : (7 : ℕ∞) ≤ (M.card : ℕ∞) := hMcard ▸ h7
    exact Nat.cast_le.mp hcoe
  obtain ⟨M₀, hM₀M, hM₀card⟩ := Finset.exists_subset_card_eq h7M
  have hM₀ : (H.twoPartProj P 0 1).IsMatching (M₀ : Set (Set V)) :=
    hM.subset (Finset.coe_subset.mpr hM₀M)
  let eqv : M₀ ≃ Fin 7 := (Fintype.equivFin M₀).trans (finCongr (by simpa using hM₀card))
  let b : Fin 7 → Set V := fun t ↦ (eqv.symm t).1
  have hb_mem : ∀ t, b t ∈ E(H.twoPartProj P 0 1) := fun t ↦ hM₀.1 (eqv.symm t).2
  have hb_disj : Pairwise (Function.onFun Disjoint b) := fun s t hst ↦ by
    have hne : b s ≠ b t := fun heq ↦ hst (eqv.symm.injective (Subtype.ext heq))
    exact hM₀.2 (eqv.symm s).2 (eqv.symm t).2 hne
  choose m hm hmb using fun t ↦ mem_twoPartProj_edgeSet_iff.mp (hb_mem t)
  refine ⟨m, hm, fun s t hst ↦ ?_⟩
  simpa only [Function.onFun, edgeBase_def, hmb s, hmb t] using hb_disj hst

/-- Given seven hyperedges `m t` with pairwise disjoint `(P 0, P 1)`-bases in a finite
`4`-partite hypergraph with matching number at most `2` and vertex-cover number at least `7`,
every hyperedge `e ∈ E(H)` has its label meeting at least two of the labels `edgeLabel P (m t)`.
-/
theorem forall_edge_meets_two_labels {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hV : V(H).Finite) (hP : H.IsPartiteWith P) (hν : H.matchingNum ≤ 2)
    (hτ : 7 ≤ H.vertexCoverNum) {m : Fin 7 → Set V} (hm : ∀ t, m t ∈ E(H))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (m t)))
    {e : Set V} (he : e ∈ E(H)) :
    2 ≤ {t : Fin 7 | (edgeLabel P e ∩ edgeLabel P (m t)).Nonempty}.encard := by
  classical
  let S_inter : Finset (Fin 7) := Finset.univ.filter fun t ↦ (e ∩ m t).Nonempty
  let S_disj : Finset (Fin 7) := Finset.univ.filter fun t ↦ Disjoint e (m t)
  have hS_disj_le : S_disj.card ≤ 3 := by
    by_contra! h4
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq h4
    let eqv : A ≃ Fin 4 := (Fintype.equivFin A).trans (finCongr (by simpa using hA_card))
    let f : Fin 4 → Set V := fun k ↦ m (eqv.symm k).1
    have hf : ∀ k : Fin 4, f k ∈ E(disjointNeighborhood H e) := fun k ↦ by
      have hk_disj : Disjoint e (f k) := (Finset.mem_filter.mp (hA_sub (eqv.symm k).2)).2
      exact mem_disjointNeighborhood_edgeSet_iff.mpr ⟨hm _, hk_disj.symm⟩
    have hf_disj : Pairwise (Function.onFun Disjoint fun k ↦ edgeBase P (f k)) := fun j k hjk ↦ by
      exact hdisj (fun heq ↦ hjk (eqv.symm.injective (Subtype.ext heq)))
    have hD_le : (disjointNeighborhood H e).vertexCoverNum ≤ 2 :=
      projectionLemma_of_four_edges (isPartiteWith_disjointNeighborhood hP e)
        (disjointNeighborhood_intersecting_of_matchingNum_le_two
          (hP.hasNonemptyEdges (by omega)) hν he)
        hf hf_disj
    have hD_eq : (disjointNeighborhood H e).vertexCoverNum = 3 :=
      disjointNeighborhood_vertexCoverNum_eq_three hV hP.isPartite hν hτ he
    exact absurd (hD_eq ▸ hD_le : (3 : ℕ∞) ≤ 2) (by decide)
  have hS_inter_ge : 4 ≤ S_inter.card := by
    have hdisj_compl : Disjoint S_inter S_disj := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact Set.not_disjoint_iff_nonempty_inter.mpr
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S_inter ∪ S_disj = Finset.univ := by
      ext t
      simp only [S_inter, S_disj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (or_iff_not_imp_right).mpr fun hnd ↦ Set.not_disjoint_iff_nonempty_inter.mp hnd
    have hsum : S_inter.card + S_disj.card = 7 := by
      rw [← Finset.card_union_of_disjoint hdisj_compl, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let S_base : Finset (Fin 7) :=
    Finset.univ.filter fun t ↦ (edgeBase P e ∩ edgeBase P (m t)).Nonempty
  have hS_base_le : S_base.card ≤ 2 := by
    let e₀ : V := hP.partVertex he 0
    let e₁ : V := hP.partVertex he 1
    let S₀ : Finset (Fin 7) := Finset.univ.filter fun t ↦ e₀ ∈ edgeBase P (m t)
    let S₁ : Finset (Fin 7) := Finset.univ.filter fun t ↦ e₁ ∈ edgeBase P (m t)
    have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
      by_contra hst
      exact Set.disjoint_left.mp (hdisj hst)
        (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
    have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
      by_contra hst
      exact Set.disjoint_left.mp (hdisj hst)
        (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
    have hsub : S_base ⊆ S₀ ∪ S₁ := by
      intro t ht
      obtain ⟨v, hve, hvm⟩ := (Finset.mem_filter.mp ht).2
      rw [edgeBase_eq_pair hP he] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_left S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hvm⟩)
      · exact Finset.mem_union_right S₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hvm⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₀ S₁).trans (by omega))
  let S_label : Finset (Fin 7) :=
    Finset.univ.filter fun t ↦ (edgeLabel P e ∩ edgeLabel P (m t)).Nonempty
  have hsub_union : S_inter ⊆ S_base ∪ S_label := by
    intro t ht
    obtain ⟨v, hve, hvm⟩ := (Finset.mem_filter.mp ht).2
    have hve' : v ∈ edgeBase P e ∪ edgeLabel P e :=
      (edgeBase_union_edgeLabel_eq hP he).symm ▸ hve
    have hvm' : v ∈ edgeBase P (m t) ∪ edgeLabel P (m t) :=
      (edgeBase_union_edgeLabel_eq hP (hm t)).symm ▸ hvm
    have hparts := disjoint_baseParts_labelParts hP
    rcases hve' with hve_b | hve_l <;> rcases hvm' with hvm_b | hvm_l
    · exact Finset.mem_union_left S_label
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨v, hve_b, hvm_b⟩⟩)
    · exact absurd (edgeLabel_subset_parts P (m t) hvm_l)
        (Set.disjoint_left.mp hparts (edgeBase_subset_parts P e hve_b))
    · exact absurd (edgeLabel_subset_parts P e hve_l)
        (Set.disjoint_left.mp hparts (edgeBase_subset_parts P (m t) hvm_b))
    · exact Finset.mem_union_right S_base
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨v, hve_l, hvm_l⟩⟩)
  have hS_label_ge : 2 ≤ S_label.card := by
    have hle := (Finset.card_le_card hsub_union).trans (Finset.card_union_le S_base S_label)
    omega
  have hcoe : (S_label : Set (Fin 7)) =
      {t : Fin 7 | (edgeLabel P e ∩ edgeLabel P (m t)).Nonempty} := by
    ext t
    simp [S_label]
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr hS_label_ge

end StepsOneToThree

section StepsFourAndFive

private lemma exists_label_cover {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hV : V(H).Finite) (hP : H.IsPartiteWith P) (hν : H.matchingNum ≤ 2)
    {m : Fin 7 → Set V} (hm : ∀ t, m t ∈ E(H))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (m t))) :
    ∃ T : Finset V, (T : Set V) ⊆ P 2 ∪ P 3 ∧ T.card ≤ 2 ∧
      ∀ t : Fin 7, (edgeLabel P (m t) ∩ ↑T).Nonempty := by
  classical
  let L : Hypergraph V :=
    { vertexSet := P 2 ∪ P 3
      edgeSet := Set.range fun t : Fin 7 ↦ edgeLabel P (m t)
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨t, rfl⟩
        exact edgeLabel_subset_parts P (m t) }
  have hPL : L.IsPartiteWith ![P 2, P 3] :=
    isPartiteWith_twoParts (hP.part_disjoint (by decide)) rfl <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hP.partVertex_mem_part (hm t) 2, _, hP.partVertex_mem_part (hm t) 3,
        edgeLabel_eq_pair hP (hm t)⟩
  have hVL : V(L).Finite :=
    hV.subset (Set.union_subset (hP.part_subset_vertexSet 2) (hP.part_subset_vertexSet 3))
  have hLν : L.matchingNum ≤ 2 := by
    by_contra! hgt
    have h3 : 3 ≤ L.matchingNum := Order.add_one_le_of_lt hgt
    obtain ⟨M, hM, hMcard⟩ := exists_finset_matching_encard_eq_matchingNum (matchingNum_lt_top hVL)
    have h3M : 3 ≤ M.card := Nat.cast_le.mp (hMcard ▸ h3)
    let idx (p : {ℓ : Set V // ℓ ∈ M}) : Fin 7 :=
      Classical.choose (hM.1 p.2 : ∃ t : Fin 7, edgeLabel P (m t) = p.1)
    have hidx (p : {ℓ : Set V // ℓ ∈ M}) : edgeLabel P (m (idx p)) = p.1 :=
      Classical.choose_spec (hM.1 p.2 : ∃ t : Fin 7, edgeLabel P (m t) = p.1)
    have hdisj_lift : ∀ p q : {ℓ : Set V // ℓ ∈ M}, p ≠ q →
        Disjoint (m (idx p)) (m (idx q)) := by
      intro p q hpq
      have hne_set : p.1 ≠ q.1 := fun heq ↦ hpq (Subtype.ext heq)
      have hdisj_lab : Disjoint (edgeLabel P (m (idx p))) (edgeLabel P (m (idx q))) := by
        rw [hidx p, hidx q]
        exact hM.2 p.2 q.2 hne_set
      have hdisj_base : Disjoint (edgeBase P (m (idx p))) (edgeBase P (m (idx q))) :=
        hdisj fun heq ↦ hne_set (by rw [← hidx p, ← hidx q, heq])
      have hparts := disjoint_baseParts_labelParts hP
      rw [← edgeBase_union_edgeLabel_eq hP (hm (idx p)),
        ← edgeBase_union_edgeLabel_eq hP (hm (idx q))]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Set.disjoint_union_right.mpr ⟨hdisj_base,
          hparts.mono (edgeBase_subset_parts P _) (edgeLabel_subset_parts P _)⟩
      · exact Set.disjoint_union_right.mpr
          ⟨hparts.symm.mono (edgeLabel_subset_parts P _) (edgeBase_subset_parts P _), hdisj_lab⟩
    let M_H : Finset (Set V) := M.attach.image fun p ↦ m (idx p)
    have hinj : Set.InjOn (fun p ↦ m (idx p)) (M.attach : Set {ℓ : Set V // ℓ ∈ M}) := by
      intro p _ q _ heq
      change m (idx p) = m (idx q) at heq
      by_contra hpq
      have hd := hdisj_lift p q hpq
      rw [heq, disjoint_self] at hd
      exact (hP.hasNonemptyEdges (by omega) _ (hm (idx q))).ne_empty hd
    have hM_H_match : H.IsMatching (M_H : Set (Set V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [M_H, Finset.coe_image, Finset.coe_attach, Set.image_univ,
          Set.mem_range] at he
        obtain ⟨p, rfl⟩ := he
        exact hm (idx p)
      · intro e₁ he₁ e₂ he₂ he12
        simp only [M_H, Finset.coe_image, Finset.coe_attach, Set.image_univ,
          Set.mem_range] at he₁ he₂
        obtain ⟨p, rfl⟩ := he₁
        obtain ⟨q, rfl⟩ := he₂
        exact hdisj_lift p q fun heq ↦ he12 (congrArg (fun x ↦ m (idx x)) heq)
    have hcard_eq : M_H.card = M.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
    have h3H : (3 : ℕ∞) ≤ H.matchingNum := by
      calc
        (3 : ℕ∞) ≤ (M_H.card : ℕ∞) := Nat.cast_le.mpr (hcard_eq ▸ h3M)
        _ = (M_H : Set (Set V)).encard := (Set.encard_coe_eq_coe_finsetCard M_H).symm
        _ ≤ H.matchingNum := hM_H_match.encard_le_matchingNum
    exact absurd (h3H.trans hν : (3 : ℕ∞) ≤ 2) (by decide)
  have hLτ : L.vertexCoverNum ≤ 2 := by
    rw [hPL.isPartite.vertexCoverNum_eq_matchingNum_of_two hVL]
    exact hLν
  obtain ⟨T, hTL, hTcard, hTcov⟩ :=
    exists_finset_isVertexCover_of_le (k := 2) hVL (hPL.hasNonemptyEdges (by omega)) hLτ
  exact ⟨T, hTL, hTcard, fun t ↦ hTcov (edgeLabel P (m t)) ⟨t, rfl⟩⟩

private lemma step5_one_part {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hV : V(H).Finite) (hP : H.IsPartiteWith P) (hν : H.matchingNum ≤ 2)
    (hτ : 7 ≤ H.vertexCoverNum) {m : Fin 7 → Set V} (hm : ∀ t, m t ∈ E(H))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (m t)))
    {a b : Fin 4} (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) (hab : a ≠ b)
    {T : Finset V} (hTa : (T : Set V) ⊆ P a) (hTcard : T.card ≤ 2)
    (hTcov : ∀ t : Fin 7, (edgeLabel P (m t) ∩ ↑T).Nonempty) :
    False := by
  classical
  have hP23_eq : P 2 ∪ P 3 = P a ∪ P b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Set.union_comm (P 2) (P 3)
    · exact absurd rfl hab
  let A (y : V) : Finset (Fin 7) := Finset.univ.filter fun t ↦ hP.partVertex (hm t) b = y
  let Y : Finset V :=
    (Finset.univ.image fun t : Fin 7 ↦ hP.partVertex (hm t) b).filter fun y ↦ 2 ≤ (A y).card
  have hdisj_A : (Y : Set V).PairwiseDisjoint A := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  have h2Y : 2 * Y.card ≤ 7 := by
    calc
      2 * Y.card = ∑ _y ∈ Y, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ Y, (A y).card := Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
      _ = (Y.biUnion A).card := (Finset.card_biUnion hdisj_A).symm
      _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ _
      _ = 7 := Fintype.card_fin 7
  have hYcard : Y.card ≤ 3 := by omega
  have hcov : H.IsVertexCover (↑(T ∪ Y)) := by
    rw [isVertexCover_iff]
    intro e he
    by_cases hdisj_eT : Disjoint e (T : Set V)
    · let y : V := hP.partVertex he b
      let S_label : Finset (Fin 7) :=
        Finset.univ.filter fun t ↦ (edgeLabel P e ∩ edgeLabel P (m t)).Nonempty
      have hS_label_ge : 2 ≤ S_label.card :=
        two_le_card_filter_of_encard (forall_edge_meets_two_labels hV hP hν hτ hm hdisj he)
      have hsub_A : S_label ⊆ A y := by
        intro t ht
        obtain ⟨v, hve_lab, hvm_lab⟩ := (Finset.mem_filter.mp ht).2
        have hv_parts : v ∈ P a ∪ P b := hP23_eq ▸ edgeLabel_subset_parts P (m t) hvm_lab
        have hv_not_a : v ∉ P a := fun hva ↦ by
          obtain ⟨w, hwm_lab, hwT⟩ := hTcov t
          have hvw : v = w :=
            hP.eq_of_mem_inter_part (hm t) ⟨edgeLabel_subset P (m t) hvm_lab, hva⟩
              ⟨edgeLabel_subset P (m t) hwm_lab, hTa hwT⟩
          exact Set.disjoint_left.mp hdisj_eT (edgeLabel_subset P e hve_lab) (hvw ▸ hwT)
        have hvb : v ∈ P b := hv_parts.resolve_left hv_not_a
        have hmt_b : hP.partVertex (hm t) b = v :=
          hP.partVertex_eq_of_mem (hm t) (edgeLabel_subset P (m t) hvm_lab) hvb
        have he_b : hP.partVertex he b = v :=
          hP.partVertex_eq_of_mem he (edgeLabel_subset P e hve_lab) hvb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmt_b.trans he_b.symm⟩
      have hdy : 2 ≤ (A y).card := hS_label_ge.trans (Finset.card_le_card hsub_A)
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hdy)
      have hyY : y ∈ Y := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, (Finset.mem_filter.mp ht₀).2⟩, hdy⟩
      exact ⟨y, hP.partVertex_mem_edge he b, Finset.mem_coe.mpr (Finset.mem_union_right T hyY)⟩
    · obtain ⟨v, hve, hvT⟩ := Set.not_disjoint_iff.mp hdisj_eT
      exact ⟨v, hve, Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp hvT))⟩
  have hcard5 : (T ∪ Y).card ≤ 5 := (Finset.card_union_le T Y).trans (by omega)
  have hle6 : H.vertexCoverNum ≤ 6 :=
    vertexCoverNum_le_of_finset_isVertexCover (k := 6) hcov (hcard5.trans (by decide))
  exact absurd (hτ.trans hle6 : (7 : ℕ∞) ≤ 6) (by decide)

private lemma matchingNum_le_three_of_bipartite_sum {V : Type*} {X Y : Set V}
    {Q : Hypergraph V} (hVQ : V(Q).Finite) (hPQ : Q.IsPartiteWith ![X, Y])
    {A B : V → Finset (Fin 7)}
    (hA : ∀ {y₁ y₂}, y₁ ≠ y₂ → Disjoint (A y₁) (A y₂))
    (hB : ∀ {x₁ x₂}, x₁ ≠ x₂ → Disjoint (B x₁) (B x₂))
    (hAB : ∀ y x, Disjoint (A y) (B x))
    (hbound : ∀ ℓ (hℓ : ℓ ∈ E(Q)),
      2 ≤ (A (hPQ.partVertex hℓ 1)).card + (B (hPQ.partVertex hℓ 0)).card) :
    Q.matchingNum ≤ 3 := by
  classical
  obtain ⟨M_Q, hM_Q, hM_Q_card⟩ :=
    exists_finset_matching_encard_eq_matchingNum (matchingNum_lt_top hVQ)
  let x (p : {ℓ : Set V // ℓ ∈ M_Q}) : V := hPQ.partVertex (hM_Q.1 p.2) 0
  let y (p : {ℓ : Set V // ℓ ∈ M_Q}) : V := hPQ.partVertex (hM_Q.1 p.2) 1
  have hx_inj : ∀ {p q : {ℓ : Set V // ℓ ∈ M_Q}}, p ≠ q → x p ≠ x q := fun {p q} hpq heq ↦ by
    have hp0 : x p ∈ p.1 := hPQ.partVertex_mem_edge (hM_Q.1 p.2) 0
    have hq0 : x q ∈ q.1 := hPQ.partVertex_mem_edge (hM_Q.1 q.2) 0
    exact Set.disjoint_left.mp (hM_Q.2 p.2 q.2 fun h ↦ hpq (Subtype.ext h)) hp0 (heq ▸ hq0)
  have hy_inj : ∀ {p q : {ℓ : Set V // ℓ ∈ M_Q}}, p ≠ q → y p ≠ y q := fun {p q} hpq heq ↦ by
    have hp1 : y p ∈ p.1 := hPQ.partVertex_mem_edge (hM_Q.1 p.2) 1
    have hq1 : y q ∈ q.1 := hPQ.partVertex_mem_edge (hM_Q.1 q.2) 1
    exact Set.disjoint_left.mp (hM_Q.2 p.2 q.2 fun h ↦ hpq (Subtype.ext h)) hp1 (heq ▸ hq1)
  have hdisj_SA : (M_Q.attach : Set {ℓ : Set V // ℓ ∈ M_Q}).PairwiseDisjoint
      (fun p ↦ A (y p)) := fun _ _ _ _ hpq ↦ hA (hy_inj hpq)
  have hdisj_SB : (M_Q.attach : Set {ℓ : Set V // ℓ ∈ M_Q}).PairwiseDisjoint
      (fun p ↦ B (x p)) := fun _ _ _ _ hpq ↦ hB (hx_inj hpq)
  have hdisj_unions : Disjoint (M_Q.attach.biUnion fun p ↦ A (y p))
      (M_Q.attach.biUnion fun p ↦ B (x p)) := by
    rw [Finset.disjoint_left]
    intro t htA htB
    rw [Finset.mem_biUnion] at htA htB
    obtain ⟨p, -, htp⟩ := htA
    obtain ⟨q, -, htq⟩ := htB
    exact Finset.disjoint_left.mp (hAB (y p) (x q)) htp htq
  have h2MQ : 2 * M_Q.card ≤ 7 := by
    calc
      2 * M_Q.card = 2 * M_Q.attach.card := by rw [Finset.card_attach]
      _ = ∑ _p ∈ M_Q.attach, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ M_Q.attach, ((A (y p)).card + (B (x p)).card) :=
        Finset.sum_le_sum fun p _ ↦ hbound p.1 (hM_Q.1 p.2)
      _ = (∑ p ∈ M_Q.attach, (A (y p)).card) + (∑ p ∈ M_Q.attach, (B (x p)).card) :=
        Finset.sum_add_distrib
      _ = (M_Q.attach.biUnion fun p ↦ A (y p)).card +
            (M_Q.attach.biUnion fun p ↦ B (x p)).card := by
        rw [Finset.card_biUnion hdisj_SA, Finset.card_biUnion hdisj_SB]
      _ = ((M_Q.attach.biUnion fun p ↦ A (y p)) ∪
            (M_Q.attach.biUnion fun p ↦ B (x p))).card :=
        (Finset.card_union_of_disjoint hdisj_unions).symm
      _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ _
      _ = 7 := Fintype.card_fin 7
  have hMQ3 : M_Q.card ≤ 3 := by omega
  calc
    Q.matchingNum = (M_Q.card : ℕ∞) := hM_Q_card.symm
    _ ≤ ((3 : ℕ) : ℕ∞) := Nat.cast_le.mpr hMQ3

private lemma step5_two_parts {V : Type*} {H : Hypergraph V} {P : Fin 4 → Set V}
    (hV : V(H).Finite) (hP : H.IsPartiteWith P) (hν : H.matchingNum ≤ 2)
    (hτ : 7 ≤ H.vertexCoverNum) {m : Fin 7 → Set V} (hm : ∀ t, m t ∈ E(H))
    (hdisj : Pairwise (Function.onFun Disjoint fun t ↦ edgeBase P (m t)))
    {c d : V} (hc : c ∈ P 2) (hd : d ∈ P 3)
    (hcov : ∀ t : Fin 7, c ∈ edgeLabel P (m t) ∨ d ∈ edgeLabel P (m t)) :
    False := by
  classical
  let A_c (y : V) : Finset (Fin 7) := Finset.univ.filter fun t ↦
    hP.partVertex (hm t) 2 = c ∧ hP.partVertex (hm t) 3 = y ∧ y ≠ d
  let B_d (x : V) : Finset (Fin 7) := Finset.univ.filter fun t ↦
    hP.partVertex (hm t) 3 = d ∧ hP.partVertex (hm t) 2 = x ∧ x ≠ c
  let Q : Hypergraph V :=
    { vertexSet := (P 2 \ {c}) ∪ (P 3 \ {d})
      edgeSet := {ℓ : Set V |
        ∃ x ∈ P 2 \ {c}, ∃ y ∈ P 3 \ {d}, 2 ≤ (A_c y).card + (B_d x).card ∧ ℓ = {x, y}}
      subset_vertexSet_of_mem_edgeSet' := by
        rintro ℓ ⟨x, hx, y, hy, -, rfl⟩
        exact Set.insert_subset (Or.inl hx) (Set.singleton_subset_iff.mpr (Or.inr hy)) }
  have hdisj23 : Disjoint (P 2) (P 3) := hP.part_disjoint (by decide)
  have hPQ : Q.IsPartiteWith ![P 2 \ {c}, P 3 \ {d}] :=
    isPartiteWith_twoParts (hdisj23.mono Set.sdiff_subset Set.sdiff_subset) rfl <| by
      rintro ℓ ⟨x, hx, y, hy, -, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  have hVQ : V(Q).Finite :=
    hV.subset (Set.union_subset (Set.sdiff_subset.trans (hP.part_subset_vertexSet 2))
      (Set.sdiff_subset.trans (hP.part_subset_vertexSet 3)))
  have hQν : Q.matchingNum ≤ 3 := by
    refine matchingNum_le_three_of_bipartite_sum (A := A_c) (B := B_d) hVQ hPQ ?_ ?_ ?_ ?_
    · intro y₁ y₂ hne
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.2.1.symm.trans (Finset.mem_filter.mp ht₂).2.2.1)
    · intro x₁ x₂ hne
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      exact hne ((Finset.mem_filter.mp ht₁).2.2.1.symm.trans (Finset.mem_filter.mp ht₂).2.2.1)
    · intro y x
      rw [Finset.disjoint_left]
      intro t htA htB
      have hA := (Finset.mem_filter.mp htA).2
      exact hA.2.2 (hA.2.1.symm.trans (Finset.mem_filter.mp htB).2.1)
    · intro ℓ hℓ
      have ⟨x₀, hx₀, y₀, hy₀, h2, heq⟩ := hℓ
      have hx_eq : hPQ.partVertex hℓ 0 = x₀ :=
        hPQ.partVertex_eq_of_mem hℓ (heq ▸ Set.mem_insert x₀ {y₀}) (by simpa using hx₀)
      have hy_eq : hPQ.partVertex hℓ 1 = y₀ :=
        hPQ.partVertex_eq_of_mem hℓ
          (heq ▸ Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)) (by simpa using hy₀)
      rwa [hx_eq, hy_eq]
  have hQτ : Q.vertexCoverNum ≤ 3 := by
    rw [hPQ.isPartite.vertexCoverNum_eq_matchingNum_of_two hVQ]
    exact hQν
  obtain ⟨U, -, hUcard, hUcov⟩ :=
    exists_finset_isVertexCover_of_le (k := 3) hVQ (hPQ.hasNonemptyEdges (by omega)) hQτ
  have hHcov : H.IsVertexCover (↑(({c, d} : Finset V) ∪ U)) := by
    rw [isVertexCover_iff]
    intro e he
    by_cases hce : c ∈ e
    · exact ⟨c, hce, Finset.mem_coe.mpr (Finset.mem_union_left U (Finset.mem_insert_self c {d}))⟩
    · by_cases hde : d ∈ e
      · exact ⟨d, hde, Finset.mem_coe.mpr
          (Finset.mem_union_left U (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))⟩
      · let x : V := hP.partVertex he 2
        let y : V := hP.partVertex he 3
        have hx : x ∈ P 2 \ {c} :=
          ⟨hP.partVertex_mem_part he 2, fun heq ↦ hce (heq ▸ hP.partVertex_mem_edge he 2)⟩
        have hy : y ∈ P 3 \ {d} :=
          ⟨hP.partVertex_mem_part he 3, fun heq ↦ hde (heq ▸ hP.partVertex_mem_edge he 3)⟩
        let S_label : Finset (Fin 7) :=
          Finset.univ.filter fun t ↦ (edgeLabel P e ∩ edgeLabel P (m t)).Nonempty
        have hS_label_ge : 2 ≤ S_label.card :=
          two_le_card_filter_of_encard (forall_edge_meets_two_labels hV hP hν hτ hm hdisj he)
        have hsub_AB : S_label ⊆ A_c y ∪ B_d x := by
          intro t ht
          obtain ⟨v, hve_lab, hvm_lab⟩ := (Finset.mem_filter.mp ht).2
          rw [edgeLabel_eq_pair hP he] at hve_lab
          rcases Set.mem_insert_iff.mp hve_lab with rfl | hvy
          · have h2x : hP.partVertex (hm t) 2 = x :=
              hP.partVertex_eq_of_mem (hm t) (edgeLabel_subset P (m t) hvm_lab) hx.1
            have hnot_c : c ∉ edgeLabel P (m t) := fun hc_mem ↦ hx.2 (h2x.symm.trans
              (hP.partVertex_eq_of_mem (hm t) (edgeLabel_subset P (m t) hc_mem) hc))
            have h3d : hP.partVertex (hm t) 3 = d := hP.partVertex_eq_of_mem (hm t)
              (edgeLabel_subset P (m t) ((hcov t).resolve_left hnot_c)) hd
            exact Finset.mem_union_right (A_c y)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h3d, h2x, hx.2⟩)
          · have hvy' : v = y := Set.mem_singleton_iff.mp hvy
            subst hvy'
            have h3y : hP.partVertex (hm t) 3 = y :=
              hP.partVertex_eq_of_mem (hm t) (edgeLabel_subset P (m t) hvm_lab) hy.1
            have hnot_d : d ∉ edgeLabel P (m t) := fun hd_mem ↦ hy.2 (h3y.symm.trans
              (hP.partVertex_eq_of_mem (hm t) (edgeLabel_subset P (m t) hd_mem) hd))
            have h2c : hP.partVertex (hm t) 2 = c := hP.partVertex_eq_of_mem (hm t)
              (edgeLabel_subset P (m t) ((hcov t).resolve_right hnot_d)) hc
            exact Finset.mem_union_left (B_d x)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h2c, h3y, hy.2⟩)
        have h2xy : 2 ≤ (A_c y).card + (B_d x).card :=
          hS_label_ge.trans ((Finset.card_le_card hsub_AB).trans (Finset.card_union_le _ _))
        obtain ⟨w, hwl, hwU⟩ := hUcov (edgeLabel P e) ⟨x, hx, y, hy, h2xy, edgeLabel_eq_pair hP he⟩
        exact ⟨w, edgeLabel_subset P e hwl,
          Finset.mem_coe.mpr (Finset.mem_union_right {c, d} (Finset.mem_coe.mp hwU))⟩
  have hcard5 : (({c, d} : Finset V) ∪ U).card ≤ 5 :=
    (Finset.card_union_le {c, d} U).trans (Nat.add_le_add Finset.card_le_two hUcard)
  have hle6 : H.vertexCoverNum ≤ 6 :=
    vertexCoverNum_le_of_finset_isVertexCover (k := 6) hHcov (hcard5.trans (by decide))
  exact absurd (hτ.trans hle6 : (7 : ℕ∞) ≤ 6) (by decide)

end StepsFourAndFive

section MainTheorems

/-- Every `4`-partite hypergraph with finite vertex set and matching number at most `2` has
vertex-cover number at most `6`. -/
theorem ryser_four_of_matchingNum_le_two_finite {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 2) :
    H.vertexCoverNum ≤ 6 := by
  classical
  by_contra! hlt
  have hτ : 7 ≤ H.vertexCoverNum := Order.add_one_le_of_lt hlt
  obtain ⟨P, hP⟩ := isPartite_iff_exists_isPartiteWith.mp hp
  obtain ⟨m, hm, hdisj⟩ := exists_seven_edges_disjoint_bases hV hP hτ
  obtain ⟨T, hTsub, hTcard, hTcov⟩ := exists_label_cover hV hP hν hm hdisj
  by_cases hT2 : (T : Set V) ⊆ P 2
  · exact step5_one_part hV hP hν hτ hm hdisj (Or.inl rfl) (Or.inr rfl) (by decide)
      hT2 hTcard hTcov
  · by_cases hT3 : (T : Set V) ⊆ P 3
    · exact step5_one_part hV hP hν hτ hm hdisj (Or.inr rfl) (Or.inl rfl) (by decide)
        hT3 hTcard hTcov
    · rw [Set.not_subset] at hT2 hT3
      obtain ⟨d, hdT, hd_not⟩ := hT2
      obtain ⟨c, hcT, hc_not⟩ := hT3
      have hc2 : c ∈ P 2 := (hTsub hcT).resolve_right hc_not
      have hd3 : d ∈ P 3 := (hTsub hdT).resolve_left hd_not
      have hcd : c ≠ d := fun heq ↦ hd_not (heq ▸ hc2)
      have hcT' : c ∈ T := Finset.mem_coe.mp hcT
      have hdT' : d ∈ T := Finset.mem_coe.mp hdT
      have hT_eq : T = {c, d} := by
        have hsub : ({c, d} : Finset V) ⊆ T := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard_eq : ({c, d} : Finset V).card = T.card := by
          rw [Finset.card_pair hcd]
          exact le_antisymm (by rw [← Finset.card_pair hcd]; exact Finset.card_le_card hsub) hTcard
        exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
      have hcov_cd : ∀ t : Fin 7, c ∈ edgeLabel P (m t) ∨ d ∈ edgeLabel P (m t) := by
        intro t
        obtain ⟨v, hvm, hvT⟩ := hTcov t
        rw [hT_eq] at hvT
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hvT
        rcases hvT with rfl | rfl
        · exact Or.inl hvm
        · exact Or.inr hvm
      exact step5_two_parts hV hP hν hτ hm hdisj hc2 hd3 hcov_cd

/-- Every `4`-partite hypergraph with finite vertex set and matching number `2` has vertex-cover
number at most `6`. -/
theorem ryser_four_two_finite {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 4) (hν : H.matchingNum = 2) :
    H.vertexCoverNum ≤ 6 :=
  ryser_four_of_matchingNum_le_two_finite hV hp hν.le

/-- Every `4`-partite hypergraph (on an arbitrary ground type `V : Type*`) with matching number at
most `2` has vertex-cover number at most `6`. -/
theorem ryser_four_of_matchingNum_le_two {V : Type*} {H : Hypergraph V}
    (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 2) :
    H.vertexCoverNum ≤ 6 :=
  vertexCoverNum_le_of_forall_finset_subhypergraph hp fun _ hV' _ hp' hν' ↦
    ryser_four_of_matchingNum_le_two_finite hV' hp' (hν'.trans hν)

/-- Every `4`-partite hypergraph (on an arbitrary ground type `V : Type*`) with matching number `2`
has vertex-cover number at most `6`. -/
theorem ryser_four_two {V : Type*} {H : Hypergraph V}
    (hp : H.IsPartite 4) (hν : H.matchingNum = 2) :
    H.vertexCoverNum ≤ 6 :=
  ryser_four_of_matchingNum_le_two hp hν.le

/-- Ryser's conjecture holds for every `4`-partite hypergraph on `Fin n` with matching number at
most `2`: `H.vertexCoverNum ≤ 3 * H.matchingNum`. -/
theorem ryserConjectureFor_four_of_matchingNum_le_two (n : ℕ) (H : Hypergraph (Fin n))
    (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 2) :
    H.vertexCoverNum ≤ 3 * H.matchingNum := by
  by_cases h1 : H.matchingNum ≤ 1
  · exact ryserConjectureFor_four_of_matchingNum_le_one n H hp h1
  · have h2_le : 2 ≤ H.matchingNum := Order.add_one_le_of_lt (lt_of_not_ge h1)
    have h2 : H.matchingNum = 2 := le_antisymm hν h2_le
    calc
      H.vertexCoverNum ≤ 6 := ryser_four_two hp h2
      _ = 3 * 2 := by decide
      _ = 3 * H.matchingNum := by rw [h2]

end MainTheorems

end Papers.arxiv_2609_14281
