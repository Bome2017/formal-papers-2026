module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.IncidenceChoosability.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Multigraph Incidence Choosability: Reducible Configurations for Kang--Park's Theorem

This module provides the internal list-coloring lemmas (`color_p4_saving`), the adjacent-pair
deletion connectivity lemma (`exists_adj_connected_induce_compl_pair`), and the reducible
configurations for minimal counterexamples to Kang--Park's `6`-choosability theorem: degree-`1`
vertices (`incidence_degree_one_case`), degree-`2` vertices (`incidence_degree_two_case`), and
parallel edges (`incidence_parallel_case`).

## Main declarations

* `Papers.arxiv_2610_09565.Internal.color_p4_saving`: saves two colors across a `P₄`
  configuration.
* `Papers.arxiv_2610_09565.Internal.exists_adj_connected_induce_compl_pair`: in a connected
  finite `3`-regular simple graph, there exists an edge whose removal leaves a connected graph.
* `Papers.arxiv_2610_09565.Internal.incidenceSet_eq_triple_of_pair`: canonical `3`-element
  decomposition of the incidence set at a degree-`3` vertex.
* `Papers.arxiv_2610_09565.Internal.incidence_degree_one_case`,
  `Papers.arxiv_2610_09565.Internal.incidence_degree_two_case`,
  `Papers.arxiv_2610_09565.Internal.incidence_parallel_case`: reductions for degree-`1`,
  degree-`2`, and parallel-edge configurations.

## Source correspondence

Source file: `sections/cubic.tex` (Theorem `\label{thm:kang-park}`,
citing Kang and Park 2019).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09565.Internal

open Set
open scoped Graph

private lemma color_subcase2b_lists (Lx Lq1 Lq2 Lpu Lp1 Lp2 : Finset ℕ)
    (hx : 2 ≤ Lx.card) (hq1 : 4 ≤ Lq1.card) (hq2 : 4 ≤ Lq2.card)
    (hpu : 4 ≤ Lpu.card) (hp1 : 5 ≤ Lp1.card) (hp2 : 5 ≤ Lp2.card) :
    ∃ cx ∈ Lx, ∃ cq1 ∈ Lq1, ∃ cq2 ∈ Lq2, ∃ cpu ∈ Lpu, ∃ cp1 ∈ Lp1, ∃ cp2 ∈ Lp2,
      cx ≠ cpu ∧ cx ≠ cp1 ∧ cx ≠ cp2 ∧ [cq1, cq2, cpu, cp1, cp2].Nodup := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Lx.card)
  have havoid5 : ∀ c₀ ∈ Lx, c₀ ∉ Lq1 → c₀ ∉ Lq2 → 5 ≤ (Lp2 \ {c₀}).card →
      ∃ cx ∈ Lx, ∃ cq1 ∈ Lq1, ∃ cq2 ∈ Lq2, ∃ cpu ∈ Lpu, ∃ cp1 ∈ Lp1, ∃ cp2 ∈ Lp2,
        cx ≠ cpu ∧ cx ≠ cp1 ∧ cx ≠ cp2 ∧ [cq1, cq2, cpu, cp1, cp2].Nodup := by
    intro c₀ hc₀x _ _ h5
    obtain ⟨cpu, hcpu, hcpu_ne⟩ := exists_mem_sdiff_singleton Lpu (by omega) c₀
    obtain ⟨cq1, hcq1, _⟩ := exists_mem_sdiff_singleton Lq1 (by omega) cpu
    obtain ⟨cq2, hcq2, _, _⟩ := exists_mem_sdiff_pair Lq2 (by omega) cpu cq1
    have h1' : 3 < (Lp1 \ {c₀}).card := by have := card_sdiff_ge Lp1 {c₀}; simp at this; omega
    obtain ⟨cp1, hcp1, _, _, _⟩ := exists_mem_sdiff_triple (Lp1 \ {c₀}) h1' cpu cq1 cq2
    obtain ⟨cp2, hcp2, _, _, _, _⟩ :=
      exists_mem_sdiff_quad (Lp2 \ {c₀}) (by omega) cpu cq1 cq2 cp1
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hcp1 hcp2
    refine ⟨c₀, hc₀x, cq1, hcq1, cq2, hcq2, cpu, hcpu, cp1, hcp1.1, cp2, hcp2.1,
      Ne.symm hcpu_ne, Ne.symm hcp1.2, Ne.symm hcp2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  by_cases ha1 : a ∈ Lq1
  · obtain ⟨cpu, hcpu, cq2, hcq2, cp1, hcp1, cp2, hcp2, hnod⟩ :=
      greedy_four_avoid (A := Lpu) (B := Lq2) (C := Lp1) (D := Lp2) a
        (by omega) (by omega) (by omega) (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    refine ⟨a, ha, a, ha1, cq2, hcq2, cpu, hcpu, cp1, hcp1, cp2, hcp2,
      hnod.1.1, hnod.1.2.2.1, hnod.1.2.2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  by_cases ha2 : a ∈ Lq2
  · obtain ⟨cpu, hcpu, cq1, hcq1, cp1, hcp1, cp2, hcp2, hnod⟩ :=
      greedy_four_avoid (A := Lpu) (B := Lq1) (C := Lp1) (D := Lp2) a
        (by omega) (by omega) (by omega) (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    refine ⟨a, ha, cq1, hcq1, a, ha2, cpu, hcpu, cp1, hcp1, cp2, hcp2,
      hnod.1.1, hnod.1.2.2.1, hnod.1.2.2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  by_cases hb1 : b ∈ Lq1
  · obtain ⟨cpu, hcpu, cq2, hcq2, cp1, hcp1, cp2, hcp2, hnod⟩ :=
      greedy_four_avoid (A := Lpu) (B := Lq2) (C := Lp1) (D := Lp2) b
        (by omega) (by omega) (by omega) (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    refine ⟨b, hb, b, hb1, cq2, hcq2, cpu, hcpu, cp1, hcp1, cp2, hcp2,
      hnod.1.1, hnod.1.2.2.1, hnod.1.2.2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  by_cases hb2 : b ∈ Lq2
  · obtain ⟨cpu, hcpu, cq1, hcq1, cp1, hcp1, cp2, hcp2, hnod⟩ :=
      greedy_four_avoid (A := Lpu) (B := Lq1) (C := Lp1) (D := Lp2) b
        (by omega) (by omega) (by omega) (by omega)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    refine ⟨b, hb, cq1, hcq1, b, hb2, cpu, hcpu, cp1, hcp1, cp2, hcp2,
      hnod.1.1, hnod.1.2.2.1, hnod.1.2.2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  by_cases hsub : ∃ z ∈ Lq2, z ∉ Lp2 \ {b}
  · obtain ⟨z, hz2, hzp2⟩ := hsub
    have hpu_b : 2 < (Lpu \ {b}).card := by have := card_sdiff_ge Lpu {b}; simp at this; omega
    have hp1_b : 3 < (Lp1 \ {b}).card := by have := card_sdiff_ge Lp1 {b}; simp at this; omega
    have hp2_b : 3 < (Lp2 \ {b}).card := by have := card_sdiff_ge Lp2 {b}; simp at this; omega
    obtain ⟨cpu, hcpu, _⟩ := exists_mem_sdiff_singleton (Lpu \ {b}) (by omega) z
    obtain ⟨cq1, hcq1, _, _⟩ := exists_mem_sdiff_pair Lq1 (by omega) z cpu
    obtain ⟨cp1, hcp1, _, _, _⟩ := exists_mem_sdiff_triple (Lp1 \ {b}) hp1_b z cpu cq1
    obtain ⟨cp2, hcp2, _, _, _⟩ := exists_mem_sdiff_triple (Lp2 \ {b}) hp2_b cpu cq1 cp1
    have hcp2z : z ≠ cp2 := fun heq ↦ hzp2 (heq ▸ hcp2)
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hcpu hcp1 hcp2
    refine ⟨b, hb, cq1, hcq1, z, hz2, cpu, hcpu.1, cp1, hcp1.1, cp2, hcp2.1,
      Ne.symm hcpu.2, Ne.symm hcp1.2, Ne.symm hcp2.2, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]; tauto
  · push Not at hsub
    by_cases h5b : 5 ≤ (Lp2 \ {b}).card
    · exact havoid5 b hb hb1 hb2 h5b
    · have heq_sub : Lq2 = Lp2 \ {b} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have ha_not : a ∉ Lp2 := fun haLp2 ↦
        ha2 (heq_sub ▸ Finset.mem_sdiff.mpr ⟨haLp2, Finset.notMem_singleton.mpr hab⟩)
      have h5a : 5 ≤ (Lp2 \ {a}).card := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha_not]; exact hp2
      exact havoid5 a ha ha1 ha2 h5a

private lemma exists_pair_avoiding {A B U V : Finset ℕ}
    (hdisj : Disjoint A B) (hA : 5 ≤ A.card) (hB : 5 ≤ B.card)
    (hU : U.card = 6) (hV : V.card = 6) :
    ∃ x ∈ A, ∃ y ∈ B, (x ∉ U ∨ y ∉ U) ∧ (x ∉ V ∨ y ∉ V) := by
  have hnotU : ¬ (A ⊆ U ∧ B ⊆ U) := fun ⟨hAU, hBU⟩ ↦ by
    have h1 := Finset.card_le_card (Finset.union_subset hAU hBU)
    rw [Finset.card_union_of_disjoint hdisj] at h1; omega
  have hnotV : ¬ (A ⊆ V ∧ B ⊆ V) := fun ⟨hAV, hBV⟩ ↦ by
    have h1 := Finset.card_le_card (Finset.union_subset hAV hBV)
    rw [Finset.card_union_of_disjoint hdisj] at h1; omega
  have hsub_hit : ∀ {X Y W Z : Finset ℕ}, Disjoint X Y → Y ⊆ W → Y ⊆ Z → W.card = 6 → Z.card = 6 →
      5 ≤ X.card → 5 ≤ Y.card → ∃ x ∈ X, x ∉ W ∧ x ∉ Z := fun {X Y W Z} hXY hYW hYZ hW hZ hX hY ↦ by
    have h1 := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.inter_subset_right,
      Finset.disjoint_of_subset_left Finset.inter_subset_left hXY⟩ : X ∩ W ⊆ W \ Y)
    have h2 := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.inter_subset_right,
      Finset.disjoint_of_subset_left Finset.inter_subset_left hXY⟩ : X ∩ Z ⊆ Z \ Y)
    rw [Finset.card_sdiff_of_subset hYW] at h1
    rw [Finset.card_sdiff_of_subset hYZ] at h2
    have hYW_card := Finset.card_le_card hYW
    have h3 := card_sdiff_ge X ((X ∩ W) ∪ (X ∩ Z))
    have hu := Finset.card_union_le (X ∩ W) (X ∩ Z)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (X \ ((X ∩ W) ∪ (X ∩ Z))).card)
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_inter, not_or] at hx
    exact ⟨x, hx.1, fun hw ↦ hx.2.1 ⟨hx.1, hw⟩, fun hz ↦ hx.2.2 ⟨hx.1, hz⟩⟩
  by_cases hAU : A ⊆ U
  · by_cases hAV : A ⊆ V
    · obtain ⟨y, hy, hyU, hyV⟩ := hsub_hit hdisj.symm hAU hAV hU hV hB hA
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact ⟨x, hx, y, hy, Or.inr hyU, Or.inr hyV⟩
    · obtain ⟨x, hxA, hxV⟩ := Finset.not_subset.mp hAV
      obtain ⟨y, hyB, hyU⟩ := Finset.not_subset.mp (fun hBU ↦ hnotU ⟨hAU, hBU⟩)
      exact ⟨x, hxA, y, hyB, Or.inr hyU, Or.inl hxV⟩
  · obtain ⟨x, hxA, hxU⟩ := Finset.not_subset.mp hAU
    by_cases hBV : B ⊆ V
    · obtain ⟨x', hx'A, hx'V⟩ := Finset.not_subset.mp (fun hAV ↦ hnotV ⟨hAV, hBV⟩)
      by_cases hBU : B ⊆ U
      · obtain ⟨x'', hx'', hx''U, hx''V⟩ := hsub_hit hdisj hBU hBV hU hV hA hB
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact ⟨x'', hx'', y, hy, Or.inl hx''U, Or.inl hx''V⟩
      · obtain ⟨y, hyB, hyU⟩ := Finset.not_subset.mp hBU
        exact ⟨x', hx'A, y, hyB, Or.inr hyU, Or.inl hx'V⟩
    · obtain ⟨y, hyB, hyV⟩ := Finset.not_subset.mp hBV
      exact ⟨x, hxA, y, hyB, Or.inl hxU, Or.inr hyV⟩

private lemma card_sdiff_sub_pair_ge_four {U S : Finset ℕ} (a b : ℕ) (hU : U.card = 6)
    (hsub : S ⊆ ({a, b} : Finset ℕ)) : 4 ≤ (U \ S).card := by
  have hi : (U ∩ S).card ≤ 2 :=
    (Finset.card_le_card (Finset.inter_subset_right.trans hsub)).trans Finset.card_le_two
  have hsplit := @Finset.card_inter_add_card_sdiff _ _ U S
  omega

private lemma card_sdiff_triple_ge_four {U : Finset ℕ} (a b c : ℕ) (hU : U.card = 6)
    (hmiss : a ∉ U ∨ b ∉ U ∨ c ∉ U) : 4 ≤ (U \ {a, b, c}).card := by
  have hi : (U ∩ {a, b, c}).card ≤ 2 := by
    rcases hmiss with h | h | h
    · refine (Finset.card_le_card (s := U ∩ {a, b, c}) (t := {b, c}) fun x hx ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl; exacts [absurd hx.1 h, Or.inl rfl, Or.inr rfl]
    · refine (Finset.card_le_card (s := U ∩ {a, b, c}) (t := {a, c}) fun x hx ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl; exacts [Or.inl rfl, absurd hx.1 h, Or.inr rfl]
    · refine (Finset.card_le_card (s := U ∩ {a, b, c}) (t := {a, b}) fun x hx ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl, absurd hx.1 h]
  have hsplit := @Finset.card_inter_add_card_sdiff _ _ U {a, b, c}
  omega

private lemma card_sdiff_quad_ge_four {U : Finset ℕ} (a b c d : ℕ) (hU : U.card = 6)
    (h1 : a ∉ U ∨ c ∉ U) (h2 : b ∉ U) : 4 ≤ (U \ {a, b, c, d}).card := by
  have hi : (U ∩ {a, b, c, d}).card ≤ 2 := by
    rcases h1 with h | h
    · refine (Finset.card_le_card (s := U ∩ {a, b, c, d}) (t := {c, d}) fun x hx ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl
      exacts [absurd hx.1 h, absurd hx.1 h2, Or.inl rfl, Or.inr rfl]
    · refine (Finset.card_le_card (s := U ∩ {a, b, c, d}) (t := {a, d}) fun x hx ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.2 with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hx.1 h2, absurd hx.1 h, Or.inr rfl]
  have hsplit := @Finset.card_inter_add_card_sdiff _ _ U {a, b, c, d}
  omega

lemma color_p4_saving (Uu_in Uv_in L1_in L2_in L3_in L4_in : Finset ℕ)
    (hUu_in : 6 ≤ Uu_in.card) (hUv_in : 6 ≤ Uv_in.card)
    (hL1_in : 6 ≤ L1_in.card) (hL2_in : 6 ≤ L2_in.card)
    (hL3_in : 6 ≤ L3_in.card) (hL4_in : 6 ≤ L4_in.card) :
    ∃ c1 ∈ L1_in, ∃ c2 ∈ L2_in, ∃ c3 ∈ L3_in, ∃ c4 ∈ L4_in,
      c1 ≠ c2 ∧ c2 ≠ c3 ∧ c3 ≠ c4 ∧
      4 ≤ (Uu_in \ {c1, c2, c3, c4}).card ∧ 4 ≤ (Uv_in \ {c1, c3, c4}).card := by
  obtain ⟨Uu, hUu_sub, hUu⟩ := Finset.exists_subset_card_eq hUu_in
  obtain ⟨Uv, hUv_sub, hUv⟩ := Finset.exists_subset_card_eq hUv_in
  obtain ⟨L1, hL1_sub, hL1⟩ := Finset.exists_subset_card_eq hL1_in
  obtain ⟨L2, hL2_sub, hL2⟩ := Finset.exists_subset_card_eq hL2_in
  obtain ⟨L3, hL3_sub, hL3⟩ := Finset.exists_subset_card_eq hL3_in
  obtain ⟨L4, hL4_sub, hL4⟩ := Finset.exists_subset_card_eq hL4_in
  have lift : ∀ {c1 c2 c3 c4}, c1 ∈ L1 → c2 ∈ L2 → c3 ∈ L3 → c4 ∈ L4 →
      c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 →
      4 ≤ (Uu \ {c1, c2, c3, c4}).card → 4 ≤ (Uv \ {c1, c3, c4}).card →
      ∃ c1 ∈ L1_in, ∃ c2 ∈ L2_in, ∃ c3 ∈ L3_in, ∃ c4 ∈ L4_in,
        c1 ≠ c2 ∧ c2 ≠ c3 ∧ c3 ≠ c4 ∧
        4 ≤ (Uu_in \ {c1, c2, c3, c4}).card ∧ 4 ≤ (Uv_in \ {c1, c3, c4}).card :=
    fun h1 h2 h3 h4 h12 h23 h34 hu hv ↦
      ⟨_, hL1_sub h1, _, hL2_sub h2, _, hL3_sub h3, _, hL4_sub h4, h12, h23, h34,
        hu.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff hUu_sub Subset.rfl)),
        hv.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff hUv_sub Subset.rfl))⟩
  by_cases h13 : (L1 ∩ L3).Nonempty
  · obtain ⟨a, ha13⟩ := h13; rw [Finset.mem_inter] at ha13
    by_cases h24 : ((L2 ∩ L4) \ {a}).Nonempty
    · obtain ⟨b, hb24⟩ := h24
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton] at hb24
      exact lift ha13.1 hb24.1.1 ha13.2 hb24.1.2 (Ne.symm hb24.2) hb24.2 (Ne.symm hb24.2)
        (card_sdiff_sub_pair_ge_four a b hUu (fun x hx ↦ by simp_all))
        (card_sdiff_sub_pair_ge_four a b hUv (fun x hx ↦ by simp_all))
    · have hdisj24 : Disjoint (L2 \ {a}) (L4 \ {a}) := Finset.disjoint_left.mpr fun x h2 h4 ↦
        h24 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp h2).1, (Finset.mem_sdiff.mp h4).1⟩, (Finset.mem_sdiff.mp h2).2⟩⟩
      have hcard2 : 5 ≤ (L2 \ {a}).card := by have := card_sdiff_ge L2 {a}; simp at this; omega
      have hcard4 : 5 ≤ (L4 \ {a}).card := by have := card_sdiff_ge L4 {a}; simp at this; omega
      have hnot_sub : ¬ ((L2 \ {a}) ∪ (L4 \ {a}) ⊆ Uu) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj24] at hc; omega
      obtain ⟨z, hzU, hz_not⟩ := Finset.not_subset.mp hnot_sub
      rcases Finset.mem_union.mp hzU with hz2 | hz4
      · obtain ⟨c4, hc4⟩ := Finset.card_pos.mp (by omega : 0 < (L4 \ {a}).card)
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hz2 hc4
        have hu : 4 ≤ (Uu \ {a, z, a, c4}).card := by
          have hsub : {a, z, a, c4} ⊆ ({a, z, c4} : Finset ℕ) := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          exact (card_sdiff_triple_ge_four a z c4 hUu (Or.inr (Or.inl hz_not))).trans
            (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub))
        exact lift ha13.1 hz2.1 ha13.2 hc4.1 (Ne.symm hz2.2) hz2.2 (Ne.symm hc4.2) hu
          (card_sdiff_sub_pair_ge_four a c4 hUv (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
      · obtain ⟨c2, hc2⟩ := Finset.card_pos.mp (by omega : 0 < (L2 \ {a}).card)
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hc2 hz4
        have hu : 4 ≤ (Uu \ {a, c2, a, z}).card := by
          have hsub : {a, c2, a, z} ⊆ ({a, c2, z} : Finset ℕ) := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          exact (card_sdiff_triple_ge_four a c2 z hUu (Or.inr (Or.inr hz_not))).trans
            (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub))
        exact lift ha13.1 hc2.1 ha13.2 hz4.1 (Ne.symm hc2.2) hc2.2 (Ne.symm hz4.2) hu
          (card_sdiff_sub_pair_ge_four a z hUv (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
  · have hdisj13 : Disjoint L1 L3 :=
      Finset.disjoint_left.mpr fun x h1 h3 ↦ h13 ⟨x, Finset.mem_inter.mpr ⟨h1, h3⟩⟩
    by_cases h24 : (L2 ∩ L4).Nonempty
    · obtain ⟨b, hb24⟩ := h24; rw [Finset.mem_inter] at hb24
      have hcard1 : 5 ≤ (L1 \ {b}).card := by have := card_sdiff_ge L1 {b}; simp at this; omega
      have hcard3 : 5 ≤ (L3 \ {b}).card := by have := card_sdiff_ge L3 {b}; simp at this; omega
      obtain ⟨c1, hc1, c3, hc3, hUmiss, hVmiss⟩ := exists_pair_avoiding
        (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj13)
        hcard1 hcard3 hUu hUv
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hc1 hc3
      have hu : 4 ≤ (Uu \ {c1, b, c3, b}).card := by
        have hsub : {c1, b, c3, b} ⊆ ({c1, b, c3} : Finset ℕ) := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        exact (card_sdiff_triple_ge_four c1 b c3 hUu (by tauto)).trans
          (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hsub))
      exact lift hc1.1 hb24.1 hc3.1 hb24.2 hc1.2 (Ne.symm hc3.2) hc3.2 hu
        (card_sdiff_triple_ge_four c1 c3 b hUv (by tauto))
    · have hdisj24 : Disjoint L2 L4 :=
        Finset.disjoint_left.mpr fun x h2 h4 ↦ h24 ⟨x, Finset.mem_inter.mpr ⟨h2, h4⟩⟩
      obtain ⟨c1, hc1, c3, hc3, hUmiss, hVmiss⟩ :=
        exists_pair_avoiding hdisj13 (by omega) (by omega) hUu hUv
      let B2 := L2 \ {c1, c3}
      let B4 := L4 \ {c3}
      have hdisjB : Disjoint B2 B4 := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj24
      have hcardB2 : 4 ≤ B2.card := by
        dsimp [B2]
        have h1 := card_sdiff_ge L2 {c1, c3}
        have h2 := Finset.card_le_two (a := c1) (b := c3); omega
      have hcardB4 : 5 ≤ B4.card := by
        dsimp [B4]; have := card_sdiff_ge L4 {c3}; simp at this; omega
      have hnot_sub : ¬ (B2 ∪ B4 ⊆ Uu) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjB] at hc; omega
      obtain ⟨z, hzB, hz_not⟩ := Finset.not_subset.mp hnot_sub
      rcases Finset.mem_union.mp hzB with hzB2 | hzB4
      · obtain ⟨c4, hc4⟩ := Finset.card_pos.mp (by omega : 0 < B4.card)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hzB2
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hc4
        exact lift hc1 hzB2.1 hc3 hc4.1 (Ne.symm hzB2.2.1) hzB2.2.2 (Ne.symm hc4.2)
          (card_sdiff_quad_ge_four c1 z c3 c4 hUu hUmiss hz_not)
          (card_sdiff_triple_ge_four c1 c3 c4 hUv (by tauto))
      · obtain ⟨c2, hc2⟩ := Finset.card_pos.mp (by omega : 0 < B2.card)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hzB4
        have hu : 4 ≤ (Uu \ {c1, c2, c3, z}).card := by
          have hsub : {c1, c2, c3, z} = ({c1, z, c3, c2} : Finset ℕ) := by
            ext x; simp [or_comm, or_left_comm]
          rw [hsub]
          exact card_sdiff_quad_ge_four c1 z c3 c2 hUu hUmiss hz_not
        exact lift hc1 hc2.1 hc3 hzB4.1 (Ne.symm hc2.2.1) hc2.2.2 (Ne.symm hzB4.2) hu
          (card_sdiff_triple_ge_four c1 c3 z hUv (by tauto))

private lemma dist_lt_of_mem_shortest_walk {W : Type*} {S : SimpleGraph W}
    {a b z : W} (p : S.Walk a b) (hp : p.length = S.dist a b)
    (hz : z ∈ p.support) (hzb : z ≠ b) : S.dist a z < S.dist a b := by
  classical
  let q := p.takeUntil z hz
  let t := p.dropUntil z hz
  have hlen : q.length + t.length = p.length := by
    rw [← SimpleGraph.Walk.length_append, p.take_spec hz]
  have ht_pos : 0 < t.length := by
    cases t with
    | nil => exact absurd rfl hzb
    | cons _ _ => simp
  have hd : S.dist a z ≤ q.length := SimpleGraph.dist_le q
  omega

lemma exists_adj_connected_induce_compl_pair {W : Type*} [Fintype W]
    {S : SimpleGraph W} [DecidableRel S.Adj] (hconn : S.Connected)
    (hreg : S.IsRegularOfDegree 3) :
    ∃ u₀ v₀ : W, S.Adj u₀ v₀ ∧ (S.induce ({u₀, v₀}ᶜ : Set W)).Connected := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨umax, _, humax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset W) (S.dist r) ⟨r, Finset.mem_univ r⟩
  let d := S.dist r umax
  have hr_ne : (S.neighborFinset r).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hreg r]; omega
  obtain ⟨r₁, hr₁⟩ := hr_ne
  rw [SimpleGraph.mem_neighborFinset] at hr₁
  have hd_pos : 1 ≤ d := by
    simpa [d, SimpleGraph.dist_eq_one_iff_adj.mpr hr₁] using humax r₁ (Finset.mem_univ r₁)
  by_cases hpair : ∃ x y : W, S.Adj x y ∧ S.dist r x = d ∧ S.dist r y = d
  · obtain ⟨x, y, hxy, hdx, hdy⟩ := hpair
    have hr_not : r ∈ ({x, y}ᶜ : Set W) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by
          have h0 : S.dist r r = 0 := SimpleGraph.dist_self; rw [← h, h0] at hdx; omega,
        fun h ↦ by
          have h0 : S.dist r r = 0 := SimpleGraph.dist_self; rw [← h, h0] at hdy; omega⟩
    have hreach : ∀ w : ({x, y}ᶜ : Set W),
        (S.induce ({x, y}ᶜ : Set W)).Reachable ⟨r, hr_not⟩ w := by
      intro w
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r w.1
      refine ⟨p.induce ({x, y}ᶜ : Set W) fun z hz ↦ ?_⟩
      by_cases hzw : z = w.1
      · exact hzw ▸ w.2
      · have hdz := dist_lt_of_mem_shortest_walk p hp hz hzw
        have hdw := humax w.1 (Finset.mem_univ w.1)
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by rw [h, hdx] at hdz; omega, fun h ↦ by rw [h, hdy] at hdz; omega⟩
    have : Nonempty ({x, y}ᶜ : Set W) := ⟨⟨r, hr_not⟩⟩
    exact ⟨x, y, hxy, ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩⟩
  · push Not at hpair
    have hd_ge2 : 2 ≤ d := by
      by_contra! hd1
      have hd_eq1 : d = 1 := by omega
      have hu_sub : S.neighborFinset umax ⊆ {r} := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hz_le : S.dist r z ≤ 1 := hd_eq1 ▸ humax z (Finset.mem_univ z)
        have hz_ne : S.dist r z ≠ 1 := fun h1 ↦ hpair umax z hz rfl (h1.trans hd_eq1.symm)
        have hz0 : S.dist r z = 0 := by omega
        simpa using ((hconn r z).dist_eq_zero_iff.mp hz0).symm
      have hcard := Finset.card_le_card hu_sub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg umax, Finset.card_singleton] at hcard
      omega
    obtain ⟨p₀, hp₀⟩ := hconn.exists_walk_length_eq_dist r umax
    have hru_ne : r ≠ umax := fun hru ↦ by
      have hd0 : d = 0 := by change S.dist r umax = 0; rw [← hru]; exact SimpleGraph.dist_self
      omega
    have hp₀_nnil : ¬ p₀.Nil := SimpleGraph.Walk.not_nil_of_ne hru_ne
    let v₀ := p₀.penultimate
    have hv₀_adj : S.Adj v₀ umax := p₀.adj_penultimate hp₀_nnil
    have hv₀_lt : S.dist r v₀ < d :=
      dist_lt_of_mem_shortest_walk p₀ hp₀ (p₀.getVert_mem_support _) hv₀_adj.ne
    have htri : d ≤ S.dist r v₀ + S.dist v₀ umax := hconn.dist_triangle
    have hv₀_u : S.dist v₀ umax = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv₀_adj
    have hv₀_dist : S.dist r v₀ = d - 1 := by omega
    have hr_not : r ∈ ({umax, v₀}ᶜ : Set W) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ by
          have h0 : S.dist r r = 0 := SimpleGraph.dist_self
          have hd0 : d = 0 := by change S.dist r umax = 0; rw [← h]; exact h0
          omega,
        fun h ↦ by
          have h0 : S.dist r r = 0 := SimpleGraph.dist_self
          rw [← h, h0] at hv₀_dist; omega⟩
    have hreach_lt : ∀ z : W, ∀ hz : z ∈ ({umax, v₀}ᶜ : Set W), S.dist r z < d →
        (S.induce ({umax, v₀}ᶜ : Set W)).Reachable ⟨r, hr_not⟩ ⟨z, hz⟩ := by
      intro z hz hzd
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r z
      refine ⟨p.induce ({umax, v₀}ᶜ : Set W) fun y hy ↦ ?_⟩
      by_cases hyz : y = z
      · exact hyz ▸ hz
      · have hdy := dist_lt_of_mem_shortest_walk p hp hy hyz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by rw [h] at hdy; change d < S.dist r z at hdy; omega,
          fun h ↦ by rw [h, hv₀_dist] at hdy; omega⟩
    have hreach : ∀ w : ({umax, v₀}ᶜ : Set W),
        (S.induce ({umax, v₀}ᶜ : Set W)).Reachable ⟨r, hr_not⟩ w := by
      intro w
      have hdw_le := humax w.1 (Finset.mem_univ w.1)
      by_cases hdw : S.dist r w.1 < d
      · exact hreach_lt w.1 w.2 hdw
      · have hdw_eq : S.dist r w.1 = d := by omega
        have h1 := card_sdiff_ge (S.neighborFinset w.1) {umax, v₀}
        have h2 : ({umax, v₀} : Finset W).card ≤ 2 := Finset.card_le_two
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w.1] at h1
        obtain ⟨z, hz⟩ :=
          Finset.card_pos.mp (by omega : 0 < (S.neighborFinset w.1 \ {umax, v₀}).card)
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hz
        have hzd_le : S.dist r z ≤ d := humax z (Finset.mem_univ z)
        have hzd_ne : S.dist r z ≠ d := fun hzd ↦ hpair w.1 z hz.1 hdw_eq hzd
        exact (hreach_lt z (by simp [hz.2.1, hz.2.2]) (lt_of_le_of_ne hzd_le hzd_ne)).trans
          (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hz.1.symm))
    have : Nonempty ({umax, v₀}ᶜ : Set W) := ⟨⟨r, hr_not⟩⟩
    exact ⟨umax, v₀, hv₀_adj.symm, ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩⟩

lemma incidenceSet_eq_triple_of_pair {α β : Type*} (H : Graph α β) [H.Loopless]
    [Finite E(H)] {u : α} (hdu : H.degree u = 3) {e₁ e₂ : β} (h12 : e₁ ≠ e₂)
    (he₁ : e₁ ∈ H.incidenceSet u) (he₂ : e₂ ∈ H.incidenceSet u) :
    ∃ e₃ : β, e₃ ∉ ({e₁, e₂} : Set β) ∧ H.incidenceSet u = {e₃, e₁, e₂} := by
  have hsub : {e₁, e₂} ⊂ H.incidenceSet u := ssubset_iff_subset_ne.mpr
    ⟨fun e he ↦ by rcases he with rfl | rfl <;> assumption, fun heq ↦ by
      have h2 : (H.incidenceSet u).ncard = 2 := by rw [← heq, Set.ncard_pair h12]
      rw [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount] at h2; omega⟩
  obtain ⟨e₃, he₃_in, he₃_not⟩ := Set.exists_of_ssubset hsub
  refine ⟨e₃, he₃_not, (Set.eq_of_subset_of_ncard_le (fun e he ↦ by
    rcases he with rfl | rfl | rfl <;> assumption) ?_ (H.finite_incidenceSet u)).symm⟩
  rw [Set.ncard_insert_of_notMem he₃_not, Set.ncard_pair h12,
    ← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount]; omega

lemma incidence_degree_one_case {α β : Type*} (H : Graph α β) [H.Loopless] [Finite E(H)]
    (hdeg : ∀ w ∈ V(H), H.degree w ≤ 3) (v : α) (hv : H.degree v = 1)
    (hIH : ∀ F : Set β, (E(H) ∩ F).Nonempty → IsIncidenceChoosable (H.deleteEdges F) 6) :
    IsIncidenceChoosable H 6 := by
  classical
  cases nonempty_fintype (Incidence H)
  have hnc : (H.incidenceSet v).ncard = 1 := by
    rwa [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount]
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hnc
  have he_inc : H.Inc e v := by rw [← Graph.mem_incidenceSet, he_eq]; exact Set.mem_singleton e
  let u := he_inc.other
  have huv : H.IsLink e v u := he_inc.isLink_other
  have hm : 1 ≤ H.edgeMultiplicity u v := by
    have hpos : 0 < (H.linkEdgeSet u v).ncard :=
      (Set.ncard_pos ((H.finite_incidenceSet u).subset
        (Graph.linkEdgeSet_subset_incidenceSet_left H u v))).mpr
        ((Graph.mem_linkEdgeSet_iff H u v e).mpr huv.symm |> fun h ↦ ⟨e, h⟩)
    rw [Graph.edgeMultiplicity_def]; omega
  intro L hL
  let S₀ := Finset.univ.filter (fun p : Incidence H ↦ p.edge ∉ ({e} : Set β))
  obtain ⟨φ₀, hφ₀⟩ := partialColoring_of_deleteEdges {e} L S₀
    (fun p ↦ by simp [S₀]) (hIH {e} ⟨e, huv.edge_mem, Set.mem_singleton e⟩) hL
  have hdeg5 : ∀ r ∉ S₀, (incidenceGraph H).degree r ≤ 5 := by
    intro r hr
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, Set.mem_singleton_iff, not_not,
      true_and] at hr
    have hle := degree_incidenceGraph_le r
    rcases r.inc.eq_or_eq_of_isLink (hr ▸ huv) with hrv | hru
    · have hother_eq : r.other = u := r.isLink_other.right_unique (hr ▸ hrv ▸ huv)
      have hdu := hdeg u huv.right_mem
      rw [hrv, hother_eq, Graph.edgeMultiplicity_symm] at hle; omega
    · have hother_eq : r.other = v := r.isLink_other.right_unique (hr ▸ hru ▸ huv.symm)
      have hdu := hdeg u huv.right_mem
      rw [hru, hother_eq, hv] at hle; omega
  obtain ⟨φ, hφ⟩ := extend_partial_all_of_deg_le_five S₀ hL hdeg5 _ S₀ φ₀ Subset.rfl rfl hφ₀
  exact ⟨φ, fun p ↦ hφ.1 p (Finset.mem_univ p), fun p q hpq ↦
    hφ.2 (Finset.mem_univ p) (Finset.mem_univ q) ((incidenceGraph_adj H p q).mpr hpq)⟩

lemma incidence_degree_two_case {α β : Type*} (H : Graph α β) [H.Loopless] [Finite E(H)]
    (hdeg : ∀ w ∈ V(H), H.degree w ≤ 3) (v : α) (hv : H.degree v = 2)
    (hIH : ∀ F : Set β, (E(H) ∩ F).Nonempty → IsIncidenceChoosable (H.deleteEdges F) 6) :
    IsIncidenceChoosable H 6 := by
  classical
  cases nonempty_fintype (Incidence H)
  have hnc : (H.incidenceSet v).ncard = 2 := by
    rwa [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount]
  obtain ⟨e₁, e₂, he12, he_eq⟩ := Set.ncard_eq_two.mp hnc
  have he₁_inc : H.Inc e₁ v := by
    rw [← Graph.mem_incidenceSet, he_eq]; exact Set.mem_insert _ _
  have he₂_inc : H.Inc e₂ v := by
    rw [← Graph.mem_incidenceSet, he_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  let u := he₁_inc.other; let w := he₂_inc.other
  have huv : H.IsLink e₁ v u := he₁_inc.isLink_other
  have hwv : H.IsLink e₂ v w := he₂_inc.isLink_other
  intro L hL
  let S₀ := Finset.univ.filter (fun p : Incidence H ↦ p.edge ∉ ({e₁, e₂} : Set β))
  obtain ⟨φ₀, hφ₀⟩ := partialColoring_of_deleteEdges {e₁, e₂} L S₀
    (fun p ↦ by simp [S₀]) (hIH {e₁, e₂} ⟨e₁, huv.edge_mem, Set.mem_insert _ _⟩) hL
  let p₁ : Incidence H := ⟨u, e₁, huv.inc_right⟩
  let p₂ : Incidence H := ⟨w, e₂, hwv.inc_right⟩
  let q₁ : Incidence H := ⟨v, e₁, huv.inc_left⟩
  let q₂ : Incidence H := ⟨v, e₂, hwv.inc_left⟩
  have hq12 : q₁ ≠ q₂ := fun h ↦ he12 (congrArg Incidence.edge h)
  have hq_not0 : ∀ q ∈ ({q₁, q₂} : Finset (Incidence H)), q ∉ S₀ := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [S₀, q₁]
    · rw [Finset.mem_singleton.mp hq]; simp [S₀, q₂]
  have hdeg_p₁ : (incidenceGraph H).degree p₁ ≤ 6 := by
    have hle := degree_incidenceGraph_le p₁
    have hdu := hdeg u huv.right_mem
    have hm : 1 ≤ H.edgeMultiplicity u v := by
      have hpos : 0 < (H.linkEdgeSet u v).ncard :=
        (Set.ncard_pos ((H.finite_incidenceSet u).subset
          (Graph.linkEdgeSet_subset_incidenceSet_left H u v))).mpr
          ⟨e₁, (Graph.mem_linkEdgeSet_iff H u v e₁).mpr huv.symm⟩
      rw [Graph.edgeMultiplicity_def]; omega
    rw [p₁.isLink_other.right_unique huv.symm, hv] at hle
    change (incidenceGraph H).degree p₁ ≤ 2 * H.degree u + 2 - 1 - H.edgeMultiplicity u v at hle
    omega
  have hU₁ : ({q₁, q₂} : Finset (Incidence H)) ⊆ (incidenceGraph H).neighborFinset p₁ :=
    fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨fun h ↦ huv.ne (congrArg Incidence.vertex h).symm, Or.inr (Or.inl rfl)⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨fun h ↦ huv.ne (congrArg Incidence.vertex h).symm, Or.inr (Or.inr (Or.inl huv.symm))⟩
  obtain ⟨φ₁, hφ₁, _⟩ := exists_extend_partial_of_avoiding hφ₀ p₁
    (by rw [Finset.mem_filter]; simp [p₁]) hU₁
    (Finset.disjoint_left.mpr fun x hx ↦ hq_not0 x hx)
    (by rw [Finset.card_pair hq12]; have := hL p₁; omega)
  let S₁ := insert p₁ S₀
  have hdeg_p₂ : (incidenceGraph H).degree p₂ ≤ 6 := by
    have hle := degree_incidenceGraph_le p₂
    have hdw := hdeg w hwv.right_mem
    have hm : 1 ≤ H.edgeMultiplicity w v := by
      have hpos : 0 < (H.linkEdgeSet w v).ncard :=
        (Set.ncard_pos ((H.finite_incidenceSet w).subset
          (Graph.linkEdgeSet_subset_incidenceSet_left H w v))).mpr
          ⟨e₂, (Graph.mem_linkEdgeSet_iff H w v e₂).mpr hwv.symm⟩
      rw [Graph.edgeMultiplicity_def]; omega
    rw [p₂.isLink_other.right_unique hwv.symm, hv] at hle
    change (incidenceGraph H).degree p₂ ≤ 2 * H.degree w + 2 - 1 - H.edgeMultiplicity w v at hle
    omega
  have hU₂ : ({q₁, q₂} : Finset (Incidence H)) ⊆ (incidenceGraph H).neighborFinset p₂ :=
    fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨fun h ↦ hwv.ne (congrArg Incidence.vertex h).symm, Or.inr (Or.inr (Or.inl hwv.symm))⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨fun h ↦ hwv.ne (congrArg Incidence.vertex h).symm, Or.inr (Or.inl rfl)⟩
  have hdisj₂ : Disjoint ({q₁, q₂} : Finset (Incidence H)) S₁ :=
    Finset.disjoint_left.mpr fun x hx hx1 ↦ by
    rcases Finset.mem_insert.mp hx1 with rfl | hx0
    · rcases Finset.mem_insert.mp hx with h | h
      · exact huv.ne (congrArg Incidence.vertex h).symm
      · exact huv.ne (congrArg Incidence.vertex (Finset.mem_singleton.mp h)).symm
    · exact hq_not0 x hx hx0
  obtain ⟨φ₂, hφ₂, _⟩ := exists_extend_partial_of_avoiding hφ₁ p₂
    (by simp [S₀, p₂, p₁, he12.symm]) hU₂ hdisj₂
    (by rw [Finset.card_pair hq12]; have := hL p₂; omega)
  let S₂ := insert p₂ S₁
  have hdeg5 : ∀ r ∉ S₂, (incidenceGraph H).degree r ≤ 5 := by
    intro r hr
    simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, true_and] at hr
    rcases hr with ⟨hr_p2, hr_p1, hr_e⟩
    push Not at hr_e
    have hle := degree_incidenceGraph_le r
    by_cases hr1 : r.edge = e₁
    · have hrv : r.vertex = v := (r.inc.eq_or_eq_of_isLink (hr1 ▸ huv)).resolve_right
        (fun hru ↦ hr_p1 (Incidence.ext hru hr1))
      have hdu := hdeg u huv.right_mem
      have hm : 1 ≤ H.edgeMultiplicity v u := by
        have hpos : 0 < (H.linkEdgeSet v u).ncard :=
          (Set.ncard_pos ((H.finite_incidenceSet v).subset
            (Graph.linkEdgeSet_subset_incidenceSet_left H v u))).mpr
            ⟨e₁, (Graph.mem_linkEdgeSet_iff H v u e₁).mpr huv⟩
        rw [Graph.edgeMultiplicity_def]; omega
      have hlink_r : H.IsLink r.edge r.vertex u := by simpa [hr1, hrv] using huv
      rw [hrv, r.isLink_other.right_unique hlink_r, hv] at hle; omega
    · have hr2 : r.edge = e₂ := hr_e hr1
      have hrv : r.vertex = v := (r.inc.eq_or_eq_of_isLink (hr2 ▸ hwv)).resolve_right
        (fun hrw ↦ hr_p2 (Incidence.ext hrw hr2))
      have hdw := hdeg w hwv.right_mem
      have hm : 1 ≤ H.edgeMultiplicity v w := by
        have hpos : 0 < (H.linkEdgeSet v w).ncard :=
          (Set.ncard_pos ((H.finite_incidenceSet v).subset
            (Graph.linkEdgeSet_subset_incidenceSet_left H v w))).mpr
            ⟨e₂, (Graph.mem_linkEdgeSet_iff H v w e₂).mpr hwv⟩
        rw [Graph.edgeMultiplicity_def]; omega
      have hlink_r : H.IsLink r.edge r.vertex w := by simpa [hr2, hrv] using hwv
      rw [hrv, r.isLink_other.right_unique hlink_r, hv] at hle; omega
  obtain ⟨φ, hφ⟩ := extend_partial_all_of_deg_le_five S₂ hL hdeg5 _ S₂ φ₂ Subset.rfl rfl hφ₂
  exact ⟨φ, fun p ↦ hφ.1 p (Finset.mem_univ p), fun p q hpq ↦
    hφ.2 (Finset.mem_univ p) (Finset.mem_univ q) ((incidenceGraph_adj H p q).mpr hpq)⟩

lemma incidence_parallel_case {α β : Type*} (H : Graph α β) [H.Loopless] [Finite E(H)]
    (hdeg3 : ∀ w ∈ V(H), H.degree w = 0 ∨ H.degree w = 3)
    (u v : α) (hm2 : 2 ≤ H.edgeMultiplicity u v)
    (hIH : ∀ F : Set β, (E(H) ∩ F).Nonempty → IsIncidenceChoosable (H.deleteEdges F) 6) :
    IsIncidenceChoosable H 6 := by
  classical
  cases nonempty_fintype (Incidence H)
  have hm_le_du : H.edgeMultiplicity u v ≤ H.degree u := by
    rw [Graph.edgeMultiplicity_def, H.degree_eq_incidenceCount, Graph.incidenceCount_def]
    exact Set.ncard_le_ncard (Graph.linkEdgeSet_subset_incidenceSet_left H u v)
      (H.finite_incidenceSet u)
  have hm_le_dv : H.edgeMultiplicity u v ≤ H.degree v := by
    rw [Graph.edgeMultiplicity_symm, Graph.edgeMultiplicity_def, H.degree_eq_incidenceCount,
      Graph.incidenceCount_def]
    exact Set.ncard_le_ncard (Graph.linkEdgeSet_subset_incidenceSet_left H v u)
      (H.finite_incidenceSet v)
  have huV : u ∈ V(H) := by
    have hpos : 0 < (H.incidenceSet u).ncard := by
      rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def] at hm_le_du; omega
    obtain ⟨_, he⟩ := (Set.ncard_pos (H.finite_incidenceSet u)).mp hpos
    exact he.vertex_mem
  have hvV : v ∈ V(H) := by
    have hpos : 0 < (H.incidenceSet v).ncard := by
      rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def] at hm_le_dv; omega
    obtain ⟨_, he⟩ := (Set.ncard_pos (H.finite_incidenceSet v)).mp hpos
    exact he.vertex_mem
  have hdu : H.degree u = 3 := (hdeg3 u huV).resolve_left (by omega)
  have hdv : H.degree v = 3 := (hdeg3 v hvV).resolve_left (by omega)
  by_cases hm3 : H.edgeMultiplicity u v = 3
  · rw [Graph.edgeMultiplicity_def] at hm3
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hlink⟩ := Set.ncard_eq_three.mp hm3
    have h1 : H.IsLink e₁ u v := (Graph.mem_linkEdgeSet_iff H u v e₁).mp (by rw [hlink]; simp)
    have h2 : H.IsLink e₂ u v := (Graph.mem_linkEdgeSet_iff H u v e₂).mp (by rw [hlink]; simp)
    have h3 : H.IsLink e₃ u v := (Graph.mem_linkEdgeSet_iff H u v e₃).mp (by rw [hlink]; simp)
    intro L hL
    let S₀ := Finset.univ.filter (fun p : Incidence H ↦ p.edge ∉ ({e₁, e₂, e₃} : Set β))
    obtain ⟨φ₀, hφ₀⟩ := partialColoring_of_deleteEdges {e₁, e₂, e₃} L S₀
      (fun p ↦ by simp [S₀]) (hIH {e₁, e₂, e₃} ⟨e₁, h1.edge_mem, Set.mem_insert _ _⟩) hL
    have hdeg5 : ∀ r ∉ S₀, (incidenceGraph H).degree r ≤ 5 := by
      intro r hr
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_not, true_and] at hr
      have hle := degree_incidenceGraph_le r
      have hhl : H.IsLink r.edge u v := by
        rcases hr with hr | hr | hr <;> rw [hr] <;> assumption
      rcases r.inc.eq_or_eq_of_isLink hhl with hru | hrv
      · rw [hru, r.isLink_other.right_unique (hru ▸ hhl), hdu, hdv, Graph.edgeMultiplicity_def,
          hm3] at hle; omega
      · rw [hrv, r.isLink_other.right_unique (hrv ▸ hhl.symm), hdu, hdv,
          Graph.edgeMultiplicity_symm, Graph.edgeMultiplicity_def, hm3] at hle; omega
    obtain ⟨φ, hφ⟩ := extend_partial_all_of_deg_le_five S₀ hL hdeg5 _ S₀ φ₀ Subset.rfl rfl hφ₀
    exact ⟨φ, fun p ↦ hφ.1 p (Finset.mem_univ p), fun p q hpq ↦
      hφ.2 (Finset.mem_univ p) (Finset.mem_univ q) ((incidenceGraph_adj H p q).mpr hpq)⟩
  · have hm_eq2 : H.edgeMultiplicity u v = 2 := by omega
    rw [Graph.edgeMultiplicity_def] at hm_eq2
    obtain ⟨e₁, e₂, h12, hlink⟩ := Set.ncard_eq_two.mp hm_eq2
    have h1 : H.IsLink e₁ u v := (Graph.mem_linkEdgeSet_iff H u v e₁).mp (by rw [hlink]; simp)
    have h2 : H.IsLink e₂ u v := (Graph.mem_linkEdgeSet_iff H u v e₂).mp (by rw [hlink]; simp)
    have huv : u ≠ v := h1.ne
    obtain ⟨eu, heu_not, hinc_u⟩ :=
      incidenceSet_eq_triple_of_pair H hdu h12 h1.inc_left h2.inc_left
    obtain ⟨ev, hev_not, hinc_v⟩ :=
      incidenceSet_eq_triple_of_pair H hdv h12 h1.inc_right h2.inc_right
    have heu_inc : H.Inc eu u := by
      rw [← Graph.mem_incidenceSet, hinc_u]; exact Set.mem_insert _ _
    have hev_inc : H.Inc ev v := by
      rw [← Graph.mem_incidenceSet, hinc_v]; exact Set.mem_insert _ _
    let x := heu_inc.other; let y := hev_inc.other
    have hux : H.IsLink eu u x := heu_inc.isLink_other
    have hvy : H.IsLink ev v y := hev_inc.isLink_other
    have hxu : x ≠ u := hux.ne.symm
    have hxv : x ≠ v := fun hxv ↦ heu_not (by
      rw [← hlink, Graph.mem_linkEdgeSet_iff]; exact hxv ▸ hux)
    have heu1 : eu ≠ e₁ := fun h ↦ heu_not (h ▸ Set.mem_insert _ _)
    have heu2 : eu ≠ e₂ := fun h ↦ heu_not (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hdx : H.degree x = 3 := by
      have hpos : 0 < H.degree x := by
        rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def,
          Set.ncard_pos (H.finite_incidenceSet x)]
        exact ⟨eu, hux.inc_right⟩
      exact (hdeg3 x hux.right_mem).resolve_left (by omega)
    intro L hL
    let D : Set β := {e₁, e₂, eu}
    let S₀ := Finset.univ.filter (fun p : Incidence H ↦ p.edge ∉ D)
    obtain ⟨φ₀, hφ₀⟩ := partialColoring_of_deleteEdges D L S₀
      (fun p ↦ by simp [S₀]) (hIH D ⟨e₁, h1.edge_mem, Set.mem_insert _ _⟩) hL
    let px : Incidence H := ⟨x, eu, hux.inc_right⟩
    let pu : Incidence H := ⟨u, eu, hux.inc_left⟩
    let p₁ : Incidence H := ⟨u, e₁, h1.inc_left⟩
    let p₂ : Incidence H := ⟨u, e₂, h2.inc_left⟩
    let q₁ : Incidence H := ⟨v, e₁, h1.inc_right⟩
    let q₂ : Incidence H := ⟨v, e₂, h2.inc_right⟩
    let Lr (r : Incidence H) : Finset ℕ := L r \ ((incidenceGraph H).neighborFinset r ∩ S₀).image φ₀
    have res_ge : ∀ r : Incidence H, ∀ m : ℕ,
        ((incidenceGraph H).neighborFinset r ∩ S₀).card ≤ m →
        (L r).card - m ≤ (Lr r).card := fun r m hm ↦ by
      dsimp only [Lr]
      have h1' := Finset.card_image_le (f := φ₀) (s := (incidenceGraph H).neighborFinset r ∩ S₀)
      have h2' := card_sdiff_ge (L r) (((incidenceGraph H).neighborFinset r ∩ S₀).image φ₀)
      omega
    have hcard_Lx : 2 ≤ (Lr px).card := by
      have hdeg_px : (incidenceGraph H).degree px ≤ 7 := by
        have hle := degree_incidenceGraph_le px
        have hm : 1 ≤ H.edgeMultiplicity x u := by
          have hpos : 0 < (H.linkEdgeSet x u).ncard :=
            (Set.ncard_pos ((H.finite_incidenceSet x).subset
              (Graph.linkEdgeSet_subset_incidenceSet_left H x u))).mpr
              ⟨eu, (Graph.mem_linkEdgeSet_iff H x u eu).mpr hux.symm⟩
          rw [Graph.edgeMultiplicity_def]; omega
        rw [px.isLink_other.right_unique hux.symm, hdx, hdu] at hle
        change (incidenceGraph H).degree px ≤ 2 * 3 + 3 - 1 - H.edgeMultiplicity x u at hle
        omega
      have hU : ({pu, p₁, p₂} : Finset (Incidence H)) ⊆ (incidenceGraph H).neighborFinset px := by
        intro r hr
        rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def]
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ⟨fun h ↦ hxu (congrArg Incidence.vertex h), Or.inr (Or.inl rfl)⟩
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨fun h ↦ hxu (congrArg Incidence.vertex h), Or.inr (Or.inr (Or.inl hux.symm))⟩
          · rw [Finset.mem_singleton.mp hr]
            exact ⟨fun h ↦ hxu (congrArg Incidence.vertex h), Or.inr (Or.inr (Or.inl hux.symm))⟩
      have hdisj : Disjoint ({pu, p₁, p₂} : Finset (Incidence H)) S₀ :=
        Finset.disjoint_left.mpr fun r hr ↦ by
          rcases Finset.mem_insert.mp hr with rfl | hr
          · simp [S₀, pu, D]
          · rcases Finset.mem_insert.mp hr with rfl | hr
            · simp [S₀, p₁, D]
            · rw [Finset.mem_singleton.mp hr]; simp [S₀, p₂, D]
      have hsub := card_neighborFinset_inter_le_sub px hU hdisj
      have h3 : ({pu, p₁, p₂} : Finset (Incidence H)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact fun h ↦ h12 (congrArg Incidence.edge h)
        · simp [pu, p₁, p₂, heu1, heu2, Incidence.ext_iff]
      rw [h3] at hsub
      exact le_trans (by have := hL px; omega) (res_ge px 4 (by omega))
    have hcard_Lpu : 4 ≤ (Lr pu).card := by
      have hfin : (H.incidenceSet x \ {eu}).Finite := (H.finite_incidenceSet x).sdiff
      have hsub : ∀ r ∈ (incidenceGraph H).neighborFinset pu ∩ S₀,
          r.vertex = x ∧ r.edge ∈ H.incidenceSet x \ {eu} := by
        intro r hr
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
          incidenceAdj_def] at hr
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨⟨_, hru | hre | hlink1 | hlink2⟩, hrD⟩
        · have hinc : r.edge ∈ H.incidenceSet u := by
            change H.Inc r.edge pu.vertex; rw [hru]; exact r.inc
          rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
          exfalso; rcases hinc with he | he | he <;> simp [D, he] at hrD
        · exact absurd hre.symm (fun h ↦ hrD (by simp [D, h, pu]))
        · have hrx : r.vertex = x := (hux.right_unique hlink1).symm
          exact ⟨hrx, hrx ▸ r.inc, fun hmem ↦ hrD (by simp [D, Set.mem_singleton_iff.mp hmem])⟩
        · have hinc : r.edge ∈ H.incidenceSet u := hlink2.inc_left
          rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
          exfalso; rcases hinc with he | he | he <;> simp [D, he] at hrD
      have hle : ((incidenceGraph H).neighborFinset pu ∩ S₀).card ≤ hfin.toFinset.card :=
        Finset.card_le_card_of_injOn Incidence.edge
          (fun r hr ↦ (Set.Finite.mem_toFinset hfin).mpr (hsub r hr).2)
          (fun r₁ hr₁ r₂ hr₂ heq ↦ Incidence.ext
            ((hsub r₁ hr₁).1.trans (hsub r₂ hr₂).1.symm) heq)
      rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset,
        Set.ncard_sdiff_singleton_of_mem ((Graph.mem_incidenceSet x eu).mpr hux.inc_right),
        ← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount, hdx] at hle
      exact le_trans (by have := hL pu; omega) (res_ge pu 2 (by omega))
    let qev1 : Incidence H := ⟨v, ev, hvy.inc_left⟩
    let qev2 : Incidence H := ⟨y, ev, hvy.inc_right⟩
    have hq_adj_sub : ∀ (q : Incidence H), q.vertex = v → q.edge ∈ ({e₁, e₂} : Set β) →
        ∀ r ∈ (incidenceGraph H).neighborFinset q ∩ S₀, r = qev1 ∨ r = qev2 := by
      intro q hqv hqe r hr
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hqe
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
        incidenceAdj_def] at hr
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨⟨_, hrv | hre | hlink1 | hlink2⟩, hrD⟩
      · have hinc : r.edge ∈ H.incidenceSet v := by
          change H.Inc r.edge v; rw [← hqv, hrv]; exact r.inc
        rw [hinc_v, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        rcases hinc with he | he | he
        · exact Or.inl (Incidence.ext (x := r) (y := qev1) (hrv.symm.trans hqv) he)
        · exact absurd (by simp [D, he]) hrD
        · exact absurd (by simp [D, he]) hrD
      · exfalso; rcases hqe with hqe | hqe <;> simp [D, ← hre, hqe] at hrD
      · exfalso
        have hru : r.vertex = u := by
          rcases hqe with hqe | hqe
          · exact (h1.symm.right_unique (by rw [← hqe, ← hqv]; exact hlink1)).symm
          · exact (h2.symm.right_unique (by rw [← hqe, ← hqv]; exact hlink1)).symm
        have hinc : r.edge ∈ H.incidenceSet u := by
          change H.Inc r.edge u; rw [← hru]; exact r.inc
        rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        rcases hinc with he | he | he <;> simp [D, he] at hrD
      · have hinc : r.edge ∈ H.incidenceSet v :=
          (by rw [← hqv]; exact hlink2 : H.IsLink r.edge v r.vertex).inc_left
        rw [hinc_v, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        rcases hinc with he | he | he
        · rcases r.inc.eq_or_eq_of_isLink (he ▸ hvy) with h | h
          exacts [Or.inl (Incidence.ext (x := r) (y := qev1) h he),
            Or.inr (Incidence.ext (x := r) (y := qev2) h he)]
        · exact absurd (by simp [D, he]) hrD
        · exact absurd (by simp [D, he]) hrD
    have hcard_Lq1 : 4 ≤ (Lr q₁).card := by
      have hle := (Finset.card_le_card (s := (incidenceGraph H).neighborFinset q₁ ∩ S₀)
        (t := {qev1, qev2}) (fun r hr ↦ by
          rcases hq_adj_sub q₁ rfl (Set.mem_insert _ _) r hr with rfl | rfl <;> simp)).trans
        Finset.card_le_two
      exact le_trans (by have := hL q₁; omega) (res_ge q₁ 2 hle)
    have hcard_Lq2 : 4 ≤ (Lr q₂).card := by
      have hle := (Finset.card_le_card (s := (incidenceGraph H).neighborFinset q₂ ∩ S₀)
        (t := {qev1, qev2}) (fun r hr ↦ by
          rcases hq_adj_sub q₂ rfl (Set.mem_insert_of_mem _ (Set.mem_singleton _)) r hr with
            rfl | rfl <;> simp)).trans Finset.card_le_two
      exact le_trans (by have := hL q₂; omega) (res_ge q₂ 2 hle)
    have hp_adj_sub : ∀ (p : Incidence H), p.vertex = u → p.edge = e₁ ∨ p.edge = e₂ →
        ∀ r ∈ (incidenceGraph H).neighborFinset p ∩ S₀, r = qev1 := by
      intro p hpu hpe r hr
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
        incidenceAdj_def] at hr
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨⟨_, hru | hre | hlink1 | hlink2⟩, hrD⟩
      · have hinc : r.edge ∈ H.incidenceSet u := by
          change H.Inc r.edge u; rw [← hpu, hru]; exact r.inc
        rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        exfalso; rcases hinc with he | he | he <;> simp [D, he] at hrD
      · exfalso; rcases hpe with hpe | hpe <;> simp [D, ← hre, hpe] at hrD
      · have hrv : r.vertex = v := by
          rcases hpe with hpe | hpe
          · exact (h1.right_unique (by rw [← hpe, ← hpu]; exact hlink1)).symm
          · exact (h2.right_unique (by rw [← hpe, ← hpu]; exact hlink1)).symm
        have hinc : r.edge ∈ H.incidenceSet v := by
          change H.Inc r.edge v; rw [← hrv]; exact r.inc
        rw [hinc_v, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        rcases hinc with he | he | he
        · exact Incidence.ext (x := r) (y := qev1) hrv he
        · exact absurd (by simp [D, he]) hrD
        · exact absurd (by simp [D, he]) hrD
      · have hinc : r.edge ∈ H.incidenceSet u :=
          (by rw [← hpu]; exact hlink2 : H.IsLink r.edge u r.vertex).inc_left
        rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        exfalso; rcases hinc with he | he | he <;> simp [D, he] at hrD
    have hcard_Lp1 : 5 ≤ (Lr p₁).card := by
      have hle : ((incidenceGraph H).neighborFinset p₁ ∩ S₀).card ≤ 1 :=
        (Finset.card_le_card (s := (incidenceGraph H).neighborFinset p₁ ∩ S₀) (t := {qev1})
          fun r hr ↦ Finset.mem_singleton.mpr (hp_adj_sub p₁ rfl (Or.inl rfl) r hr)).trans (by simp)
      exact le_trans (by have := hL p₁; omega) (res_ge p₁ 1 hle)
    have hcard_Lp2 : 5 ≤ (Lr p₂).card := by
      have hle : ((incidenceGraph H).neighborFinset p₂ ∩ S₀).card ≤ 1 :=
        (Finset.card_le_card (s := (incidenceGraph H).neighborFinset p₂ ∩ S₀) (t := {qev1})
          fun r hr ↦ Finset.mem_singleton.mpr (hp_adj_sub p₂ rfl (Or.inr rfl) r hr)).trans (by simp)
      exact le_trans (by have := hL p₂; omega) (res_ge p₂ 1 hle)
    obtain ⟨cx, hcx, cq1, hcq1, cq2, hcq2, cpu, hcpu, cp1, hcp1, cp2, hcp2,
        hcx_pu, hcx_p1, hcx_p2, hnodup⟩ :=
      color_subcase2b_lists (Lr px) (Lr q₁) (Lr q₂) (Lr pu) (Lr p₁) (Lr p₂)
        hcard_Lx hcard_Lq1 hcard_Lq2 hcard_Lpu hcard_Lp1 hcard_Lp2
    have hnot_adj_xq1 : ¬ IncidenceAdj H px q₁ := fun hadj ↦ by
      rcases hadj.2 with hv | he | hl1 | hl2
      exacts [hxv hv, heu1 he, huv (hux.symm.right_unique hl1),
        hxu (h1.symm.right_unique hl2.symm).symm]
    have hnot_adj_xq2 : ¬ IncidenceAdj H px q₂ := fun hadj ↦ by
      rcases hadj.2 with hv | he | hl1 | hl2
      exacts [hxv hv, heu2 he, huv (hux.symm.right_unique hl1),
        hxu (h2.symm.right_unique hl2.symm).symm]
    have hpx_q1 : px ≠ q₁ := fun h ↦ hxv (congrArg Incidence.vertex h)
    have hpx_q2 : px ≠ q₂ := fun h ↦ hxv (congrArg Incidence.vertex h)
    have hpx_pu : px ≠ pu := fun h ↦ hxu (congrArg Incidence.vertex h)
    have hpx_p1 : px ≠ p₁ := fun h ↦ hxu (congrArg Incidence.vertex h)
    have hpx_p2 : px ≠ p₂ := fun h ↦ hxu (congrArg Incidence.vertex h)
    have hq1_q2 : q₁ ≠ q₂ := fun h ↦ h12 (congrArg Incidence.edge h)
    have hq1_pu : q₁ ≠ pu := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hq1_p1 : q₁ ≠ p₁ := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hq1_p2 : q₁ ≠ p₂ := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hq2_pu : q₂ ≠ pu := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hq2_p1 : q₂ ≠ p₁ := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hq2_p2 : q₂ ≠ p₂ := fun h ↦ huv.symm (congrArg Incidence.vertex h)
    have hpu_p1 : pu ≠ p₁ := fun h ↦ heu1 (congrArg Incidence.edge h)
    have hpu_p2 : pu ≠ p₂ := fun h ↦ heu2 (congrArg Incidence.edge h)
    have hp1_p2 : p₁ ≠ p₂ := fun h ↦ h12 (congrArg Incidence.edge h)
    let U : Finset (Incidence H) := {px, q₁, q₂, pu, p₁, p₂}
    let val : Incidence H → ℕ := fun r ↦
      if r = px then cx else if r = q₁ then cq1 else if r = q₂ then cq2
      else if r = pu then cpu else if r = p₁ then cp1 else cp2
    let φ : Incidence H → ℕ := fun r ↦ if r ∈ U then val r else φ₀ r
    have hφ_px : φ px = cx := by simp [φ, U, val]
    have hφ_q1 : φ q₁ = cq1 := by simp [φ, U, val, hpx_q1.symm]
    have hφ_q2 : φ q₂ = cq2 := by simp [φ, U, val, hpx_q2.symm, hq1_q2.symm]
    have hφ_pu : φ pu = cpu := by simp [φ, U, val, hpx_pu.symm, hq1_pu.symm, hq2_pu.symm]
    have hφ_p1 : φ p₁ = cp1 := by
      simp [φ, U, val, hpx_p1.symm, hq1_p1.symm, hq2_p1.symm, hpu_p1.symm]
    have hφ_p2 : φ p₂ = cp2 := by
      simp [φ, U, val, hpx_p2.symm, hq1_p2.symm, hq2_p2.symm, hpu_p2.symm, hp1_p2.symm]
    have hcov : ∀ r : Incidence H, r ∈ U ∨ r ∈ S₀ := fun r ↦ by
      by_cases hrD : r.edge ∈ D
      · left
        rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hrD
        rcases hrD with he | he | he
        · rcases r.inc.eq_or_eq_of_isLink (he ▸ h1) with hru | hrv
          · rw [Incidence.ext (x := r) (y := p₁) hru he]; simp [U]
          · rw [Incidence.ext (x := r) (y := q₁) hrv he]; simp [U]
        · rcases r.inc.eq_or_eq_of_isLink (he ▸ h2) with hru | hrv
          · rw [Incidence.ext (x := r) (y := p₂) hru he]; simp [U]
          · rw [Incidence.ext (x := r) (y := q₂) hrv he]; simp [U]
        · rcases r.inc.eq_or_eq_of_isLink (he ▸ hux) with hru | hrx
          · rw [Incidence.ext (x := r) (y := pu) hru he]; simp [U]
          · rw [Incidence.ext (x := r) (y := px) hrx he]; simp [U]
      · right; simp [S₀, hrD]
    have hU_disj : ∀ r ∈ S₀, r ∉ U := fun r hr hru ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hru
      simp only [S₀, D, Finset.mem_filter, Finset.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, not_or] at hr
      rcases hru with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hr.2.2 rfl, hr.1 rfl, hr.2.1 rfl, hr.2.2 rfl, hr.1 rfl, hr.2.1 rfl]
    have hLr_mem : ∀ z, ∀ c ∈ Lr z, c ∈ L z ∧ ∀ r ∈ S₀, (incidenceGraph H).Adj z r → c ≠ φ₀ r :=
      fun z c hc ↦ ⟨(Finset.mem_sdiff.mp hc).1, fun r hr hadj heq ↦ (Finset.mem_sdiff.mp hc).2
        (Finset.mem_image.mpr ⟨r, Finset.mem_inter.mpr ⟨by simpa using hadj, hr⟩, heq.symm⟩)⟩
    have hU_mem_Lr : ∀ r ∈ U, φ r ∈ Lr r := fun r hr ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hφ_px ▸ hcx, hφ_q1 ▸ hcq1, hφ_q2 ▸ hcq2, hφ_pu ▸ hcpu, hφ_p1 ▸ hcp1, hφ_p2 ▸ hcp2]
    have hU_adj : ∀ a ∈ U, ∀ b ∈ U, IncidenceAdj H a b → φ a ≠ φ b := by
      intro a ha b hb hab
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hφ_px, hφ_q1, hφ_q2, hφ_pu, hφ_p1, hφ_p2] <;>
        first
        | exact absurd rfl hab.1
        | exact absurd hab hnot_adj_xq1 | exact absurd hab.symm hnot_adj_xq1
        | exact absurd hab hnot_adj_xq2 | exact absurd hab.symm hnot_adj_xq2
        | exact hcx_pu | exact hcx_pu.symm | exact hcx_p1 | exact hcx_p1.symm
        | exact hcx_p2 | exact hcx_p2.symm
        | (intro heq; simp only [heq, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, true_or, or_true, not_true_eq_false, false_and,
            and_false] at hnodup)
    refine ⟨φ, fun r ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases hcov r with hrU | hrS
      · exact (hLr_mem r (φ r) (hU_mem_Lr r hrU)).1
      · simp only [φ, hU_disj r hrS, ↓reduceIte]; exact hφ₀.1 r hrS
    · rcases hcov a with haU | haS <;> rcases hcov b with hbU | hbS
      · exact hU_adj a haU b hbU hab
      · simp only [φ, hU_disj b hbS, ↓reduceIte]
        exact (hLr_mem a (φ a) (hU_mem_Lr a haU)).2 b hbS ((incidenceGraph_adj H a b).mpr hab)
      · simp only [φ, hU_disj a haS, ↓reduceIte]
        exact ((hLr_mem b (φ b) (hU_mem_Lr b hbU)).2 a haS
          ((incidenceGraph_adj H b a).mpr hab.symm)).symm
      · simp only [φ, hU_disj a haS, hU_disj b hbS, ↓reduceIte]
        exact hφ₀.2 haS hbS ((incidenceGraph_adj H a b).mpr hab)

end Papers.arxiv_2610_09565.Internal
