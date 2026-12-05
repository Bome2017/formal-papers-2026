/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2609_02845.Defs
public import Papers.arxiv_2609_02845.Degeneracy

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Second-Tier Bound for $3$-Degenerate Graphs and Dense Endpoint Characterization

Formalization of the concluding results of Section 2 (`\label{sec:degenerate}`) of Xiaoxue Hu,
Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for $B$-colorings*
(`arXiv:2609.02845`), proved under standard Lean axioms in `namespace Papers.«arxiv-2609.02845»`.

## Main declarations

- **Improved $K_{3,\Delta}$-free $3$-degenerate bound and tightness**:
  `thm_three_degenerate_second`, `three_degenerate_tightness_completeBipartite`.
- **Dense endpoint characterization ($d = \Delta$)**:
  `rem_dense_endpoint`, `rem_dense_endpoint_no_component`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{thm:three-degenerate-second}`: `thm_three_degenerate_second` and the tightness check on
  $K_{3,\Delta-1}$ (`three_degenerate_tightness_completeBipartite`).
- `\label{rem:dense-endpoint}`: `rem_dense_endpoint` and `rem_dense_endpoint_no_component`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-! ### 1. Improved Bound for $K_{3,\Delta}$-Free $3$-Degenerate Graphs -/
section ThreeDegenerateSecond
variable {V : Type*}

private lemma degree_induce_bConflictGraph_eq {G : SimpleGraph V} (S : Set G.edgeSet)
    {e : G.edgeSet} (he : e ∈ S)
    [Fintype (((bConflictGraph G).induce S).neighborSet ⟨e, he⟩)] :
    ((bConflictGraph G).induce S).degree ⟨e, he⟩ =
      ({f ∈ S | (bConflictGraph G).Adj e f}).ncard := by
  rw [← ncard_neighborSet]
  have himg : Subtype.val '' ((bConflictGraph G).induce S).neighborSet ⟨e, he⟩ =
      {f ∈ S | (bConflictGraph G).Adj e f} := by
    ext f
    exact ⟨fun ⟨⟨_, hf'⟩, hadj, hval⟩ ↦ hval ▸ ⟨hf', hadj⟩,
      fun ⟨hfS, hadj⟩ ↦ ⟨⟨f, hfS⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma star_edge_conflict_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ord : Fin n ≃ V) {i : Fin n} (S : Set G.edgeSet)
    (hSmin : ∀ f ∈ S, i ≤ edgeMinIdx ord f) {W : Finset V}
    (hW : ∀ w, w ∈ W ↔ w ∈ laterNeighbors G ord i ∧
      ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S)
    {u : V} (huU : u ∈ laterNeighbors G ord i) (huv : G.Adj (ord i) u)
    (huS : (⟨s(ord i, u), huv⟩ : G.edgeSet) ∈ S) :
    ({f ∈ S | (bConflictGraph G).Adj ⟨s(ord i, u), huv⟩ f}).ncard ≤
      (W.card - 1) + (G.degree u - 1) +
        ∑ w ∈ (laterNeighbors G ord i).erase u,
          ((G.neighborFinset u ∩ G.neighborFinset w).card - 1) := by
  let U := laterNeighbors G ord i
  have hiu : i < ord.symm u := (mem_laterNeighbors.mp huU).2
  have huW : u ∈ W := (hW u).mpr ⟨huU, huv, huS⟩
  have hsub : {w ∈ (U : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u), huv⟩}} ⊆
      (W.erase u : Set V) := by
    rintro w ⟨hwU, h, hwS, hne⟩
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hwu ↦ hne ?_,
      (hW w).mpr ⟨hwU, h, hwS⟩⟩)
    exact Set.mem_singleton_iff.mpr (Subtype.ext (by subst hwu; rfl))
  have hW_le : ({w ∈ (U : Set V) | ∃ h : G.Adj (ord i) w,
      (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u), huv⟩}}).ncard ≤ W.card - 1 := by
    calc ({w ∈ (U : Set V) | ∃ h : G.Adj (ord i) w,
            (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S \ {⟨s(ord i, u), huv⟩}}).ncard
        ≤ ((W.erase u : Finset V) : Set V).ncard :=
          Set.ncard_le_ncard hsub (W.erase u).finite_toSet
      _ = (W.erase u).card := Set.ncard_coe_finset _
      _ = W.card - 1 := Finset.card_erase_of_mem huW
  refine (conflictBound_of_ge_minIdx ord huv hiu S hSmin).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right hW_le _) _

private lemma neighborFinset_eq_of_inter_card_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {Δ : ℕ}
    (hx : G.degree x ≤ Δ) (hy : G.degree y ≤ Δ)
    (hinter : (G.neighborFinset x ∩ G.neighborFinset y).card = Δ) :
    G.neighborFinset x = G.neighborFinset y := by
  have h1 : G.neighborFinset x ∩ G.neighborFinset y = G.neighborFinset x :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hinter, card_neighborFinset_eq_degree]; exact hx)
  have h2 : G.neighborFinset x ∩ G.neighborFinset y = G.neighborFinset y :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hinter, card_neighborFinset_eq_degree]; exact hy)
  exact h1.symm.trans h2

private lemma isContained_K3_of_codegree_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u₁ : V} {Δ : ℕ}
    (hUc : U.card = 3) (hΔ : G.maxDegree ≤ Δ) (hdu₁ : G.degree u₁ = Δ)
    (hcod : ∀ u ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset u).card = Δ) :
    completeBipartiteGraph (Fin 3) (Fin Δ) ⊑ G := by
  have hnbr : ∀ u ∈ U, G.neighborFinset u = G.neighborFinset u₁ := fun u hu ↦ by
    by_cases heq : u = u₁
    · rw [heq]
    · exact (neighborFinset_eq_of_inter_card_eq hdu₁.le
        ((G.degree_le_maxDegree u).trans hΔ)
        (hcod u (Finset.mem_erase.mpr ⟨heq, hu⟩))).symm
  refine completeBipartiteGraph_isContained_iff.mpr ⟨U, G.neighborFinset u₁,
    by simpa using hUc, by simpa [card_neighborFinset_eq_degree] using hdu₁,
    fun u hu y hy ↦ ?_⟩
  exact (mem_neighborFinset G u y).mp ((hnbr u hu) ▸ hy)

private lemma three_block_contradiction [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n Δ : ℕ} (ord : Fin n ≃ V) {i : Fin n} {u₁ : V}
    (hΔ3 : 3 ≤ Δ) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin 3) (Fin Δ) ⊑ G))
    (hUc : (laterNeighbors G ord i).card = 3) (hu₁U : u₁ ∈ laterNeighbors G ord i)
    (hbd : ∀ u ∈ laterNeighbors G ord i,
      3 * Δ - 2 ≤ 2 + (G.degree u - 1) +
        ∑ w ∈ (laterNeighbors G ord i).erase u,
          ((G.neighborFinset u ∩ G.neighborFinset w).card - 1)) : False := by
  let U := laterNeighbors G ord i
  have hsum3 : ∀ u ∈ U, 3 * Δ - 1 ≤ G.degree u +
      ∑ w ∈ U.erase u, (G.neighborFinset u ∩ G.neighborFinset w).card := fun u hu ↦ by
    have huv : G.Adj (ord i) u := (mem_laterNeighbors.mp hu).1
    have hdu_pos : 1 ≤ G.degree u := huv.symm.degree_pos_left
    have her_card : ((laterNeighbors G ord i).erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu, hUc]
    have hsum_eq := laterNeighbors_erase_card_add_sum_sub_one huv (ord := ord)
    rw [her_card] at hsum_eq
    change 2 + ∑ w ∈ U.erase u, ((G.neighborFinset u ∩ G.neighborFinset w).card - 1) =
      ∑ w ∈ U.erase u, (G.neighborFinset u ∩ G.neighborFinset w).card at hsum_eq
    have hbd_u : 3 * Δ - 2 ≤ 2 + (G.degree u - 1) +
        ∑ w ∈ U.erase u, ((G.neighborFinset u ∩ G.neighborFinset w).card - 1) := hbd u hu
    omega
  have hu₁U' : u₁ ∈ U := hu₁U
  have her₁_card : (U.erase u₁).card = 2 := by rw [Finset.card_erase_of_mem hu₁U', hUc]
  obtain ⟨u₂, u₃, hu₂₃, her₁⟩ := Finset.card_eq_two.mp her₁_card
  have hu₂_er : u₂ ∈ U.erase u₁ := by simp [her₁]
  have hu₃_er : u₃ ∈ U.erase u₁ := by simp [her₁]
  have hu₁₂ : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂_er).1.symm
  have hu₁₃ : u₁ ≠ u₃ := (Finset.mem_erase.mp hu₃_er).1.symm
  have hu₂U : u₂ ∈ U := Finset.mem_of_mem_erase hu₂_er
  have hu₃U : u₃ ∈ U := Finset.mem_of_mem_erase hu₃_er
  have hU_eq : U = {u₁, u₂, u₃} := by rw [← Finset.insert_erase hu₁U', her₁]
  have her₂ : U.erase u₂ = {u₁, u₃} := by
    ext x
    simp only [hU_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rcases hx with rfl | rfl
      · exact ⟨hu₁₂, Or.inl rfl⟩
      · exact ⟨hu₂₃.symm, Or.inr (Or.inr rfl)⟩
  have her₃ : U.erase u₃ = {u₁, u₂} := by
    ext x
    simp only [hU_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rcases hx with rfl | rfl
      · exact ⟨hu₁₃, Or.inl rfl⟩
      · exact ⟨hu₂₃, Or.inr (Or.inl rfl)⟩
  set d₁ := G.degree u₁; set d₂ := G.degree u₂; set d₃ := G.degree u₃
  set c₁₂ := (G.neighborFinset u₁ ∩ G.neighborFinset u₂).card
  set c₁₃ := (G.neighborFinset u₁ ∩ G.neighborFinset u₃).card
  set c₂₃ := (G.neighborFinset u₂ ∩ G.neighborFinset u₃).card
  have hin₁ : 3 * Δ - 1 ≤ d₁ + (c₁₂ + c₁₃) := by
    simpa [her₁, Finset.sum_pair hu₂₃, d₁, c₁₂, c₁₃] using hsum3 u₁ hu₁U'
  have hin₂ : 3 * Δ - 1 ≤ d₂ + (c₁₂ + c₂₃) := by
    simpa [her₂, Finset.sum_pair hu₁₃, Finset.inter_comm (G.neighborFinset u₂)
      (G.neighborFinset u₁), d₂, c₁₂, c₂₃] using hsum3 u₂ hu₂U
  have hin₃ : 3 * Δ - 1 ≤ d₃ + (c₁₃ + c₂₃) := by
    simpa [her₃, Finset.sum_pair hu₁₂, Finset.inter_comm (G.neighborFinset u₃)
      (G.neighborFinset u₁), Finset.inter_comm (G.neighborFinset u₃) (G.neighborFinset u₂),
      d₃, c₁₃, c₂₃] using hsum3 u₃ hu₃U
  have hd₁ : d₁ ≤ Δ := (G.degree_le_maxDegree u₁).trans hΔ
  have hd₂ : d₂ ≤ Δ := (G.degree_le_maxDegree u₂).trans hΔ
  have hd₃ : d₃ ≤ Δ := (G.degree_le_maxDegree u₃).trans hΔ
  have hc₁₂_₁ : c₁₂ ≤ d₁ := by
    simpa [c₁₂, d₁, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset u₁)
        (s₂ := G.neighborFinset u₂))
  have hc₁₂_₂ : c₁₂ ≤ d₂ := by
    simpa [c₁₂, d₂, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u₁)
        (s₂ := G.neighborFinset u₂))
  have hc₁₃_₁ : c₁₃ ≤ d₁ := by
    simpa [c₁₃, d₁, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset u₁)
        (s₂ := G.neighborFinset u₃))
  have hc₁₃_₃ : c₁₃ ≤ d₃ := by
    simpa [c₁₃, d₃, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u₁)
        (s₂ := G.neighborFinset u₃))
  have hc₂₃_₂ : c₂₃ ≤ d₂ := by
    simpa [c₂₃, d₂, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset u₂)
        (s₂ := G.neighborFinset u₃))
  have hc₂₃_₃ : c₂₃ ≤ d₃ := by
    simpa [c₂₃, d₃, card_neighborFinset_eq_degree] using
      Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u₂)
        (s₂ := G.neighborFinset u₃))
  let a₁ := Δ - d₁; let a₂ := Δ - d₂; let a₃ := Δ - d₃
  let b₁₂ := Δ - c₁₂; let b₁₃ := Δ - c₁₃; let b₂₃ := Δ - c₂₃
  have hdef₁ : a₁ + b₁₂ + b₁₃ ≤ 1 := by omega
  have hdef₂ : a₂ + b₁₂ + b₂₃ ≤ 1 := by omega
  have hdef₃ : a₃ + b₁₃ + b₂₃ ≤ 1 := by omega
  have hd_all : d₁ = Δ ∧ d₂ = Δ ∧ d₃ = Δ := by omega
  have hb₁₂ : b₁₂ = 0 := by
    by_contra hpos
    have hc_eq : c₁₃ = Δ ∧ c₂₃ = Δ ∧ b₁₂ = 1 := by omega
    have hn13 := neighborFinset_eq_of_inter_card_eq hd₁ hd₃ hc_eq.1
    have hn23 := neighborFinset_eq_of_inter_card_eq hd₂ hd₃ hc_eq.2.1
    have hc12_eq : c₁₂ = Δ := by
      rw [show c₁₂ = (G.neighborFinset u₁ ∩ G.neighborFinset u₂).card from rfl,
        hn13.trans hn23.symm, Finset.inter_self, card_neighborFinset_eq_degree]
      exact hd_all.2.1
    omega
  have hb₁₃ : b₁₃ = 0 := by
    by_contra hpos
    have hc_eq : c₁₂ = Δ ∧ c₂₃ = Δ ∧ b₁₃ = 1 := by omega
    have hn12 := neighborFinset_eq_of_inter_card_eq hd₁ hd₂ hc_eq.1
    have hn23 := neighborFinset_eq_of_inter_card_eq hd₂ hd₃ hc_eq.2.1
    have hc13_eq : c₁₃ = Δ := by
      rw [show c₁₃ = (G.neighborFinset u₁ ∩ G.neighborFinset u₃).card from rfl,
        hn12.trans hn23, Finset.inter_self, card_neighborFinset_eq_degree]
      exact hd_all.2.2
    omega
  have hcod : ∀ u ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset u).card = Δ := by
    intro u hu
    rw [her₁] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · change c₁₂ = Δ; omega
    · rw [Finset.mem_singleton.mp hu']; change c₁₃ = Δ; omega
  exact hfree (isContained_K3_of_codegree_eq hUc hΔ hd_all.1 hcod)

/-- Improved second-tier bound for $3$-degenerate graphs (`\label{thm:three-degenerate-second}`):
for `3 ≤ Δ`, every finite simple `3`-subgraph-degenerate graph `G` with `G.maxDegree ≤ Δ` and
no copy of `K_{3, Δ}` satisfies `bChromaticNumber G ≤ 3 * Δ - 2`. -/
theorem thm_three_degenerate_second [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ3 : 3 ≤ Δ) (hdeg : G.IsSubgraphDegenerate 3) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin 3) (Fin Δ) ⊑ G)) :
    bChromaticNumber G ≤ 3 * Δ - 2 := by
  classical
  by_contra hgt; push Not at hgt
  have hb : 3 * Δ - 1 ≤ bChromaticNumber G := by omega
  have hq_pos : 1 ≤ bChromaticNumber G := by omega
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  obtain ⟨S, hJ⟩ := exists_induce_isVertexCritical (chromaticNumber_bConflictGraph_of_finite G)
  have hS_ne : S.Nonempty := (hJ.connected hq_pos).nonempty.elim fun x ↦ ⟨x.1, x.2⟩
  obtain ⟨ord, hord⟩ := exists_laterNeighbors_card_le hdeg
  obtain ⟨eOrd, heOrd⟩ := exists_isEdgeMinOrder (G := G) ord
  let K := Finset.univ.filter fun k : Fin (Fintype.card G.edgeSet) ↦ eOrd k ∈ S
  have hKne : K.Nonempty :=
    let ⟨e, he⟩ := hS_ne; ⟨eOrd.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
  let k₀ := K.min' hKne
  have hk₀S : eOrd k₀ ∈ S := (Finset.mem_filter.mp (Finset.min'_mem K hKne)).2
  obtain ⟨i, u₁, huv₁, hiu₁, heq₁, _⟩ := exists_eq_mk_of_edge ord (eOrd k₀)
  have hSmin : ∀ f ∈ S, i ≤ edgeMinIdx ord f := fun f hf ↦ by
    have hk_le : k₀ ≤ eOrd.symm f := Finset.min'_le K (eOrd.symm f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩)
    have hle : edgeMinIdx ord (eOrd k₀) ≤ edgeMinIdx ord f := by
      rcases eq_or_lt_of_le hk_le with heqk | hltk
      · rw [heqk, eOrd.apply_symm_apply]
      · simpa using isEdgeMinOrder_iff.mp heOrd k₀ (eOrd.symm f) hltk
    rwa [heq₁, edgeMinIdx_mk, ord.symm_apply_apply, min_eq_left hiu₁.le] at hle
  let U := laterNeighbors G ord i
  let W := U.filter fun w ↦ ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S
  have hW_mem : ∀ w, w ∈ W ↔ w ∈ laterNeighbors G ord i ∧
      ∃ h : G.Adj (ord i) w, (⟨s(ord i, w), h⟩ : G.edgeSet) ∈ S := fun _ ↦ Finset.mem_filter
  have hu₁U : u₁ ∈ U := mem_laterNeighbors.mpr ⟨huv₁, hiu₁⟩
  have hu₁S : (⟨s(ord i, u₁), huv₁⟩ : G.edgeSet) ∈ S := heq₁ ▸ hk₀S
  have hu₁W : u₁ ∈ W := Finset.mem_filter.mpr ⟨hu₁U, huv₁, hu₁S⟩
  have hW_sub : W ⊆ U := Finset.filter_subset _ U
  have hWc_le : W.card ≤ U.card := Finset.card_le_card hW_sub
  have hWc_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨u₁, hu₁W⟩
  have hUc_le : U.card ≤ 3 := hord i
  have hUc_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u₁, hu₁U⟩
  have hbd_u₁ : 3 * Δ - 2 ≤ (W.card - 1) + (G.degree u₁ - 1) +
      ∑ w ∈ U.erase u₁, ((G.neighborFinset u₁ ∩ G.neighborFinset w).card - 1) := by
    have hdegJ := hJ.sub_one_le_degree ⟨⟨s(ord i, u₁), huv₁⟩, hu₁S⟩
    rw [degree_induce_bConflictGraph_eq S hu₁S] at hdegJ
    exact (by omega : 3 * Δ - 2 ≤ bChromaticNumber G - 1).trans
      (hdegJ.trans (star_edge_conflict_le ord S hSmin hW_mem hu₁U huv₁ hu₁S))
  have hdu₁_le : G.degree u₁ ≤ Δ := (G.degree_le_maxDegree u₁).trans hΔ
  have hsum_le : ∑ w ∈ U.erase u₁, ((G.neighborFinset u₁ ∩ G.neighborFinset w).card - 1) ≤
      (U.card - 1) * (Δ - 1) := by
    have hterm : ∀ w ∈ U.erase u₁,
        (G.neighborFinset u₁ ∩ G.neighborFinset w).card - 1 ≤ Δ - 1 := fun w _ ↦ by
      have hc : (G.neighborFinset u₁ ∩ G.neighborFinset w).card ≤ G.degree u₁ := by
        simpa [card_neighborFinset_eq_degree] using
          Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset u₁)
            (s₂ := G.neighborFinset w))
      omega
    exact (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem hu₁U, smul_eq_mul])
  have hUc : U.card = 3 := by
    rcases (by omega : U.card = 1 ∨ U.card = 2 ∨ U.card = 3) with h1 | h2 | h3
    · rw [h1, Nat.sub_self, zero_mul] at hsum_le; rw [h1] at hWc_le; omega
    · rw [h2, show 2 - 1 = 1 from rfl, one_mul] at hsum_le; rw [h2] at hWc_le; omega
    · exact h3
  have hWc_ge2 : 2 ≤ W.card := by
    rw [hUc] at hsum_le; omega
  rcases (by omega : W.card = 2 ∨ W.card = 3) with hW2 | hW3
  · have hdu₁_pos : 1 ≤ G.degree u₁ := huv₁.symm.degree_pos_left
    have her_card : ((laterNeighbors G ord i).erase u₁).card = 2 := by
      rw [Finset.card_erase_of_mem hu₁U, hUc]
    have hsum_eq := laterNeighbors_erase_card_add_sum_sub_one huv₁ (ord := ord)
    rw [her_card] at hsum_eq
    change 2 + ∑ w ∈ U.erase u₁, ((G.neighborFinset u₁ ∩ G.neighborFinset w).card - 1) =
      ∑ w ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset w).card at hsum_eq
    have h3Δ : 3 * Δ ≤ G.degree u₁ +
        ∑ w ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset w).card := by omega
    have hsplit : ∑ w ∈ U.erase u₁, (Δ - (G.neighborFinset u₁ ∩ G.neighborFinset w).card) +
        ∑ w ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset w).card = 2 * Δ := by
      rw [← Finset.sum_add_distrib]
      calc ∑ w ∈ U.erase u₁,
            ((Δ - (G.neighborFinset u₁ ∩ G.neighborFinset w).card) +
              (G.neighborFinset u₁ ∩ G.neighborFinset w).card)
          = ∑ _ ∈ U.erase u₁, Δ := Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel
              ((Finset.card_le_card Finset.inter_subset_left).trans
                (by simpa [card_neighborFinset_eq_degree] using hdu₁_le))
        _ = 2 * Δ := by rw [Finset.sum_const, her_card, smul_eq_mul]
    have hdu₁_eq : G.degree u₁ = Δ := by omega
    have hdef_zero :
        ∑ w ∈ U.erase u₁, (Δ - (G.neighborFinset u₁ ∩ G.neighborFinset w).card) = 0 := by omega
    have hcod : ∀ w ∈ U.erase u₁, (G.neighborFinset u₁ ∩ G.neighborFinset w).card = Δ := by
      intro w hw
      have hw0 := (Finset.sum_eq_zero_iff.mp hdef_zero) w hw
      have hw_le : (G.neighborFinset u₁ ∩ G.neighborFinset w).card ≤ Δ :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (by simpa [card_neighborFinset_eq_degree] using hdu₁_le)
      omega
    exact hfree (isContained_K3_of_codegree_eq hUc hΔ hdu₁_eq hcod)
  · have hWU : W = U := Finset.eq_of_subset_of_card_le hW_sub (by omega)
    refine three_block_contradiction ord hΔ3 hΔ hfree hUc hu₁U fun u hu ↦ ?_
    have huW : u ∈ W := hWU ▸ hu
    obtain ⟨_, huv, huS⟩ := Finset.mem_filter.mp huW
    have hdegJ := hJ.sub_one_le_degree ⟨⟨s(ord i, u), huv⟩, huS⟩
    rw [degree_induce_bConflictGraph_eq S huS] at hdegJ
    have hbd := (by omega : 3 * Δ - 2 ≤ bChromaticNumber G - 1).trans
      (hdegJ.trans (star_edge_conflict_le ord S hSmin hW_mem hu huv huS))
    simpa [hW3] using hbd

/-- Tightness up to one at $K_{3,\Delta-1}$ for `\label{thm:three-degenerate-second}`: when
`3 ≤ Δ`, `completeBipartiteGraph (Fin 3) (Fin (Δ - 1))` is `3`-subgraph-degenerate, has maximum
degree at most `Δ`, contains no copy of `K_{3, Δ}`, and has $B$-chromatic index `3 * Δ - 3`. -/
theorem three_degenerate_tightness_completeBipartite {Δ : ℕ} (hΔ3 : 3 ≤ Δ)
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))).IsSubgraphDegenerate 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))).maxDegree ≤ Δ ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin Δ) ⊑
          completeBipartiteGraph (Fin 3) (Fin (Δ - 1))) ∧
      bChromaticNumber (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))) = 3 * Δ - 3 := by
  refine ⟨(isDegenerate_completeBipartiteGraph 3 (Δ - 1)).isSubgraphDegenerate, ?_, ?_, ?_⟩
  · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rcases v with i | j
    · rw [← ncard_neighborSet,
        show (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))).neighborSet (.inl i) =
          Set.range .inr from by ext (a | b) <;> simp,
        Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
      omega
    · rw [← ncard_neighborSet,
        show (completeBipartiteGraph (Fin 3) (Fin (Δ - 1))).neighborSet (.inr j) =
          Set.range .inl from by ext (a | b) <;> simp,
        Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
      exact hΔ3
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  · rw [bChromaticNumber_completeBipartiteGraph]
    omega

end ThreeDegenerateSecond

/-! ### 2. Dense Endpoint Characterization ($d = \Delta$) -/
section DenseEndpoint
variable {V : Type*}

private lemma exists_component_iso_of_isContained_completeBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ)
    (hcopy : completeBipartiteGraph (Fin Δ) (Fin Δ) ⊑ G) :
    ∃ C : G.ConnectedComponent,
      Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := by
  classical
  obtain ⟨X, Y, hXc, hYc, hcomp⟩ := completeBipartiteGraph_isContained_iff.mp hcopy
  have hXc' : X.card = Δ := by simpa using hXc
  have hYc' : Y.card = Δ := by simpa using hYc
  have hdisj : Disjoint X Y :=
    Finset.disjoint_left.mpr fun v hvX hvY ↦ G.loopless.irrefl v (hcomp hvX hvY)
  have hX_nbr : ∀ x ∈ X, G.neighborFinset x = Y := fun x hx ↦ by
    have hsub : Y ⊆ G.neighborFinset x := fun y hy ↦ (mem_neighborFinset G x y).mpr (hcomp hx hy)
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hYc']; exact (G.degree_le_maxDegree x).trans hΔ)).symm
  have hY_nbr : ∀ y ∈ Y, G.neighborFinset y = X := fun y hy ↦ by
    have hsub : X ⊆ G.neighborFinset y :=
      fun x hx ↦ (mem_neighborFinset G y x).mpr (hcomp hx hy).symm
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hXc']; exact (G.degree_le_maxDegree y).trans hΔ)).symm
  have hadj_closed : ∀ {a b : V}, a ∈ X ∪ Y → G.Adj a b → b ∈ X ∪ Y := fun {a b} ha hab ↦ by
    rcases Finset.mem_union.mp ha with haX | haY
    · exact Finset.mem_union_right X (hX_nbr a haX ▸ (mem_neighborFinset G a b).mpr hab)
    · exact Finset.mem_union_left Y (hY_nbr a haY ▸ (mem_neighborFinset G a b).mpr hab)
  have hwalk_closed : ∀ {a b : V}, G.Walk a b → a ∈ X ∪ Y → b ∈ X ∪ Y := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hadj_closed ha hadj)
  let eX : Fin Δ ≃ X := (Fintype.equivFinOfCardEq (by simpa using hXc')).symm
  let eY : Fin Δ ≃ Y := (Fintype.equivFinOfCardEq (by simpa using hYc')).symm
  let x₀ : V := (eX ⟨0, hΔ1⟩).1
  let y₀ : V := (eY ⟨0, hΔ1⟩).1
  have hx₀ : x₀ ∈ X := (eX ⟨0, hΔ1⟩).2
  have hy₀ : y₀ ∈ Y := (eY ⟨0, hΔ1⟩).2
  let C : G.ConnectedComponent := G.connectedComponentMk x₀
  have hsupp : ∀ v : V, v ∈ C.supp ↔ v ∈ X ∪ Y := fun v ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    refine ⟨fun hreach ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨p⟩ := hreach.symm
      exact hwalk_closed p (Finset.mem_union_left Y hx₀)
    · rcases Finset.mem_union.mp hv with hvX | hvY
      · exact (hcomp hvX hy₀).reachable.trans (hcomp hx₀ hy₀).symm.reachable
      · exact (hcomp hx₀ hvY).symm.reachable
  let f : Fin Δ ⊕ Fin Δ → C.supp := fun s ↦ match s with
    | .inl i => ⟨(eX i).1, (hsupp _).mpr (Finset.mem_union_left Y (eX i).2)⟩
    | .inr j => ⟨(eY j).1, (hsupp _).mpr (Finset.mem_union_right X (eY j).2)⟩
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (eX.injective (Subtype.ext (Subtype.mk.inj heq)))
    · exact False.elim (Finset.disjoint_left.mp hdisj (eX i₁).2
        ((Subtype.mk.inj heq : (eX i₁).1 = (eY j₂).1) ▸ (eY j₂).2))
    · exact False.elim (Finset.disjoint_left.mp hdisj (eX i₂).2
        ((Subtype.mk.inj heq : (eY j₁).1 = (eX i₂).1).symm ▸ (eY j₁).2))
    · exact congrArg Sum.inr (eY.injective (Subtype.ext (Subtype.mk.inj heq)))
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hvC⟩
    rcases Finset.mem_union.mp ((hsupp v).mp hvC) with hvX | hvY
    · refine ⟨.inl (eX.symm ⟨v, hvX⟩), Subtype.ext ?_⟩
      exact congrArg (Subtype.val : X → V) (eX.apply_symm_apply ⟨v, hvX⟩)
    · refine ⟨.inr (eY.symm ⟨v, hvY⟩), Subtype.ext ?_⟩
      exact congrArg (Subtype.val : Y → V) (eY.apply_symm_apply ⟨v, hvY⟩)
  let φ : completeBipartiteGraph (Fin Δ) (Fin Δ) ≃g G.induce C.supp :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := by
        rintro (i₁ | j₁) (i₂ | j₂)
        · change G.Adj (eX i₁).1 (eX i₂).1 ↔ _
          exact ⟨fun hadj ↦ False.elim (Finset.disjoint_left.mp hdisj (eX i₂).2
            (hX_nbr _ (eX i₁).2 ▸ (mem_neighborFinset G _ _).mpr hadj)), fun h ↦ by simp at h⟩
        · change G.Adj (eX i₁).1 (eY j₂).1 ↔ _
          exact ⟨fun _ ↦ by simp, fun _ ↦ hcomp (eX i₁).2 (eY j₂).2⟩
        · change G.Adj (eY j₁).1 (eX i₂).1 ↔ _
          exact ⟨fun _ ↦ by simp, fun _ ↦ (hcomp (eX i₂).2 (eY j₁).2).symm⟩
        · change G.Adj (eY j₁).1 (eY j₂).1 ↔ _
          exact ⟨fun hadj ↦ False.elim (Finset.disjoint_left.mp hdisj
            (hY_nbr _ (eY j₁).2 ▸ (mem_neighborFinset G _ _).mpr hadj) (eY j₂).2),
            fun h ↦ by simp at h⟩ }
  exact ⟨C, ⟨φ.symm⟩⟩

/-- Dense endpoint remark (`\label{rem:dense-endpoint}`): for `1 ≤ Δ`, every finite simple graph
`G` with `G.maxDegree ≤ Δ` is `Δ`-subgraph-degenerate and satisfies `bChromaticNumber G ≤ Δ ^ 2`,
with equality if and only if `G` contains a copy of `K_{Δ, Δ}`, if and only if `G` has a connected
component isomorphic to `K_{Δ, Δ}`. -/
theorem rem_dense_endpoint [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    G.IsSubgraphDegenerate Δ ∧
      bChromaticNumber G ≤ Δ ^ 2 ∧
      [ bChromaticNumber G = Δ ^ 2,
        completeBipartiteGraph (Fin Δ) (Fin Δ) ⊑ G,
        ∃ C : G.ConnectedComponent,
          Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) ].TFAE := by
  have hdeg : G.IsSubgraphDegenerate Δ := G.isSubgraphDegenerate_maxDegree.mono hΔ
  have hsq : Δ * Δ = Δ ^ 2 := (sq Δ).symm
  have hle : bChromaticNumber G ≤ Δ ^ 2 := by
    have hbd := thm_deg_codeg hΔ1 le_rfl hdeg hΔ
    exact hbd.1.trans (hbd.2.trans_eq hsq)
  have htfae₀ := cor_deg_equality hΔ1 le_rfl hdeg hΔ
  refine ⟨hdeg, hle, ?_⟩
  tfae_have 1 → 2 := fun h1 ↦ (htfae₀.out 1 2).mp (h1.trans hsq.symm)
  tfae_have 2 → 3 := exists_component_iso_of_isContained_completeBipartite hΔ1 hΔ
  tfae_have 3 → 1 := by
    rintro ⟨C, ⟨iso⟩⟩
    have hcopy : completeBipartiteGraph (Fin Δ) (Fin Δ) ⊑ G :=
      ⟨((Embedding.induce C.supp).comp iso.symm.toEmbedding).toCopy⟩
    have hEq : bChromaticNumber G = Δ * Δ := (htfae₀.out 2 1).mp hcopy
    exact hEq.trans hsq
  tfae_finish

/-- Consequence of `\label{rem:dense-endpoint}`: for `1 ≤ Δ`, any finite simple graph `G` with
`G.maxDegree ≤ Δ` and no connected component isomorphic to `K_{Δ, Δ}` satisfies
`bChromaticNumber G ≤ Δ ^ 2 - 1`. -/
theorem rem_dense_endpoint_no_component [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ)
    (hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) :
    bChromaticNumber G ≤ Δ ^ 2 - 1 := by
  obtain ⟨_, hle, htfae⟩ := rem_dense_endpoint hΔ1 hΔ
  have hne : bChromaticNumber G ≠ Δ ^ 2 := fun heq ↦ by
    obtain ⟨C, ⟨iso⟩⟩ := (htfae.out 1 3).mp heq
    exact (hno C).false iso
  have hpos : 1 ≤ Δ ^ 2 := Nat.pow_pos (by omega)
  omega

end DenseEndpoint

end Papers.arxiv_2609_02845
