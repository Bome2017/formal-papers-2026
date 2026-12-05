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

public import Papers.arxiv_2609_29903.BipartiteBounds
public import Papers.arxiv_2609_29903.ForbiddenGraphs

import Papers.arxiv_2609_29903.BaseOrders
import Papers.arxiv_2609_29903.CliqueExclusion
import Papers.arxiv_2609_29903.CliqueLinks
import Papers.arxiv_2609_29903.EqualityBipartition
import Papers.arxiv_2609_29903.SevenVertices
import Papers.arxiv_2609_29903.SixVertexLinks

/-!
# Exact Turán Number of $F^-_{4,3}$ and Resolution of the Frankl–Huang–Rödl Conjecture

This module completes Chunqiu Fang's determination of the exact Turán number and unique extremal
configuration for $F^-_{4,3}$ across all orders $n \ge 8$, deduces the complete all-order formula
and Turán density for $F^-_{4,3}$, and resolves the Frankl–Huang–Rödl conjecture for
$\{R_1, R_2\}$ with sharp threshold $m_0 = 3$ (`arXiv:2609.29903v1`):

1. **Combined four-vertex deletion equality characterization**:
   `card_edges_eq_balancedBipartiteCount_iff_of_delete_four` combines five-clique exclusion at
   equality with the missing-pair bipartition theorem to show that under the complete four-set
   deletion bound on $n \ge 8$ vertices, `#H.edges = balancedBipartiteCount n` holds if and only if
   `H` is isomorphic to `balancedBipartite3 n`.
2. **Base orders `8 ≤ n ≤ 11`**:
   `card_edges_le_balancedBipartiteCount_of_le_eleven` and
   `card_edges_eq_balancedBipartiteCount_iff_of_le_eleven` settle the four initial orders of the
   four-step induction: order `8` directly from four-vertex deletion, orders `9` and `11` from the
   six-set and five-clique base estimates, and order `10` by double-counting single-vertex deletions
   to order `9` and deducing five-clique freeness at equality.
3. **Main exact Turán theorem, all-order formula, and Turán density for $F^-_{4,3}$**:
   `card_edges_le_balancedBipartiteCount` and `card_edges_eq_balancedBipartiteCount_iff` establish
   `#H.edges ≤ balancedBipartiteCount n` with equality iff `H.IsIso (balancedBipartite3 n)` for
   every $F^-_{4,3}$-free `3`-graph on $n \ge 8$ vertices by four-step strong induction; this yields
   `singleTuranNumber_f43Minus`, `card_edges_eq_singleTuranNumber_f43Minus_iff`, the complete
   all-order piece-wise formula `singleTuranNumber_f43Minus_eq`, and
   `singleTuranDensity_f43Minus : singleTuranDensity f43Minus = 3 / 4`.
4. **Frankl–Huang–Rödl corollary and sharp threshold $m_0 = 3$**:
   since every `fhrFamily`-free `3`-graph is $F^-_{4,3}$-free and `balancedBipartite3 n` is
   `fhrFamily`-free, `turanNumber_fhrFamily` and `card_edges_eq_turanNumber_fhrFamily_iff` extend
   both the exact Turán number and unique extremal characterization to `fhrFamily` for $n \ge 8$,
   giving `turanNumber_fhrFamily_two_mul`, `exists_threshold_turanNumber_fhrFamily_two_mul`,
   sharpness at $m = 3$ (`turanNumber_fhrFamily_six` and `turanNumber_fhrFamily_two_mul_three_ne`),
   and `turanDensity_fhrFamily`.
5. **Intended-domain joint non-vacuity witness**:
   `balancedBipartite3_eight_extremal_witness` verifies on `balancedBipartite3 8` that `fhrFamily`-
   freeness, $F^-_{4,3}$-freeness, complete four-set existence, and the four-set deletion bound all
   hold simultaneously at the `48`-edge extremal threshold.

## Main declarations

- `TauCeti.UniformHypergraph.card_edges_eq_balancedBipartiteCount_iff_of_delete_four`
- `TauCeti.UniformHypergraph.card_edges_le_balancedBipartiteCount_of_le_eleven`,
  `TauCeti.UniformHypergraph.card_edges_eq_balancedBipartiteCount_iff_of_le_eleven`
- `TauCeti.UniformHypergraph.card_edges_le_balancedBipartiteCount`,
  `TauCeti.UniformHypergraph.card_edges_eq_balancedBipartiteCount_iff`,
  `TauCeti.UniformHypergraph.singleTuranNumber_f43Minus`,
  `TauCeti.UniformHypergraph.card_edges_eq_singleTuranNumber_f43Minus_iff`,
  `TauCeti.UniformHypergraph.singleTuranNumber_f43Minus_eq`,
  `TauCeti.UniformHypergraph.singleTuranDensity_f43Minus`
- `TauCeti.UniformHypergraph.card_edges_le_balancedBipartiteCount_of_isFree_fhrFamily`,
  `TauCeti.UniformHypergraph.card_edges_eq_balancedBipartiteCount_iff_of_isFree_fhrFamily`,
  `TauCeti.UniformHypergraph.turanNumber_fhrFamily`,
  `TauCeti.UniformHypergraph.card_edges_eq_turanNumber_fhrFamily_iff`,
  `TauCeti.UniformHypergraph.turanNumber_fhrFamily_two_mul`,
  `TauCeti.UniformHypergraph.exists_threshold_turanNumber_fhrFamily_two_mul`,
  `TauCeti.UniformHypergraph.turanNumber_fhrFamily_six`,
  `TauCeti.UniformHypergraph.turanNumber_fhrFamily_two_mul_three_ne`,
  `TauCeti.UniformHypergraph.turanDensity_fhrFamily`
- `TauCeti.UniformHypergraph.balancedBipartite3_eight_extremal_witness`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{lem:engine}`: `card_edges_eq_balancedBipartiteCount_iff_of_delete_four`,
  `balancedBipartite3_eight_extremal_witness`.
- `\label{lem:bases}`: `card_edges_le_balancedBipartiteCount_of_le_eleven`,
  `card_edges_eq_balancedBipartiteCount_iff_of_le_eleven`.
- `\label{thm:main}`: `card_edges_le_balancedBipartiteCount`,
  `card_edges_eq_balancedBipartiteCount_iff`, `singleTuranNumber_f43Minus`,
  `card_edges_eq_singleTuranNumber_f43Minus_iff`.
- `\label{sec:introduction}` and `\label{sec:prelim}` (all-order formula and Turán density):
  `singleTuranNumber_f43Minus_eq`, `singleTuranDensity_f43Minus`, `turanDensity_fhrFamily`.
- `\label{conj:FHR}` and `\label{cor:R}`:
  `card_edges_le_balancedBipartiteCount_of_isFree_fhrFamily`,
  `card_edges_eq_balancedBipartiteCount_iff_of_isFree_fhrFamily`,
  `turanNumber_fhrFamily`, `card_edges_eq_turanNumber_fhrFamily_iff`,
  `turanNumber_fhrFamily_two_mul`, `exists_threshold_turanNumber_fhrFamily_two_mul`,
  `turanNumber_fhrFamily_six`, `turanNumber_fhrFamily_two_mul_three_ne`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Restriction and deletion double-counting helpers -/

section Helpers

private lemma card_edges_eq_balancedBipartiteCount_of_isIso {V : Type*} {n : ℕ}
    {H : UniformHypergraph 3 V} (hiso : H.IsIso (balancedBipartite3 n)) :
    #H.edges = balancedBipartiteCount n := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [φ.card_edges_eq, card_balancedBipartite3_edges]

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {U f : Finset V} (hfU : f ⊆ U) :
    (f.subtype (· ∈ U)).image Subtype.val = f := by
  ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩

private def restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : UniformHypergraph 3 ↥U where
  edges := (H.induce U).edges.image (Finset.subtype (· ∈ U))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rw [← card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq hfU]
    exact H.edge_card f hfH

private lemma card_edges_restrictToFinset {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : #(restrictToFinset H U).edges = #(H.induce U).edges :=
  card_image_of_injOn fun _ h₁ _ h₂ hEq ↦ by
    rw [← subtype_image_val_eq (mem_induce_edges_iff.mp h₁).2,
      ← subtype_image_val_eq (mem_induce_edges_iff.mp h₂).2, hEq]

private lemma restrictToFinset_embeds {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (U : Finset V) : (restrictToFinset H U).Embeds H :=
  embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr ⟨Subtype.val_injective, isHom_iff.mpr fun _ he ↦ by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfU⟩
    rwa [subtype_image_val_eq hfU]⟩⟩

private lemma not_embeds_of_embeds {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph 3 U} {H' : UniformHypergraph 3 V} {H : UniformHypergraph 3 W}
    (hfree : ¬ F.Embeds H) (hemb : H'.Embeds H) : ¬ F.Embeds H' := fun hF ↦ by
  rcases embeds_iff.mp hF with ⟨_, hf⟩
  rcases embeds_iff.mp hemb with ⟨_, hg⟩
  exact hfree (hg.comp hf).embeds

private lemma sum_card_induce_erase_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    ∑ v : V, #(H.induce (univ.erase v)).edges = (Fintype.card V - 3) * #H.edges := by
  have h1 : ∀ v : V, #(H.induce (univ.erase v)).edges =
      ∑ e ∈ H.edges, if e ⊆ univ.erase v then 1 else 0 := fun v ↦ by
    rw [edges_induce, card_eq_sum_ones, sum_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ e ∈ H.edges,
      (∑ v : V, if e ⊆ univ.erase v then 1 else 0) = Fintype.card V - 3 := fun e he ↦ by
    have hiff : ∀ v : V, e ⊆ univ.erase v ↔ v ∉ e := fun v ↦
      ⟨fun hsub hve ↦ notMem_erase v univ (hsub hve),
        fun hvnot x hxe ↦ mem_erase.mpr ⟨fun hxv ↦ hvnot (hxv ▸ hxe), mem_univ x⟩⟩
    simp_rw [hiff]
    have hfilt : (univ : Finset V).filter (fun v ↦ v ∉ e) = univ \ e := by ext v; simp
    rw [← sum_filter, hfilt, ← card_eq_sum_ones, card_sdiff_of_subset (subset_univ e), card_univ,
      H.edge_card e he]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

end Helpers

/-! ### Combined four-vertex deletion equality characterization -/

section DeletionCharacterization

/-- In an `f43Minus`-free `3`-uniform hypergraph `H` on at least `8` vertices, if deleting any
complete `4`-element vertex set `R` leaves at most `balancedBipartiteCount (Fintype.card V - 4)`
hyperedges, then `#H.edges = balancedBipartiteCount (Fintype.card V)` holds if and only if `H` is
isomorphic to `balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_balancedBipartiteCount_iff_of_delete_four
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H)
    (hdel : ∀ R : Finset V, #R = 4 → H.IsCompleteSet R →
      #(H.induce (univ \ R)).edges ≤ balancedBipartiteCount (Fintype.card V - 4)) :
    #H.edges = balancedBipartiteCount (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) :=
  ⟨fun hcard ↦ isIso_balancedBipartite3_of_card_eq_of_not_embeds_complete_five hn hfree hdel hcard
    (not_embeds_complete_five_of_card_eq_of_delete_four hn hfree hdel hcard),
    card_edges_eq_balancedBipartiteCount_of_isIso⟩

end DeletionCharacterization

/-! ### Base orders `8 ≤ n ≤ 11` -/

section BaseOrders

private lemma card_edges_le_of_card_nine_or_eleven {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hn : Fintype.card V = 9 ∨ Fintype.card V = 11)
    (hfree : ¬ f43Minus.Embeds H) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) := by
  by_contra hgt
  have hn8 : 8 ≤ Fintype.card V := by rcases hn with h9 | h11 <;> omega
  have hge : balancedBipartiteCount (Fintype.card V) ≤ #H.edges := by omega
  have hle := card_edges_le_balancedBipartiteCount_of_delete_four hn8 hfree fun R hR _ ↦
    card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven hn hfree hge hR
  omega

private lemma isIso_balancedBipartite3_of_card_nine_or_eleven
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 11) (hfree : ¬ f43Minus.Embeds H)
    (hcard : #H.edges = balancedBipartiteCount (Fintype.card V)) :
    H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  have hn8 : 8 ≤ Fintype.card V := by rcases hn with h9 | h11 <;> omega
  exact (card_edges_eq_balancedBipartiteCount_iff_of_delete_four hn8 hfree fun R hR _ ↦
    card_induce_compl_le_balancedBipartiteCount_of_card_nine_or_eleven hn hfree hcard.symm.le
      hR).mp hcard

private lemma card_induce_erase_le_seventy_of_card_ten {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (h10 : Fintype.card V = 10) (hfree : ¬ f43Minus.Embeds H)
    (v : V) : #(H.induce (univ.erase v)).edges ≤ 70 := by
  let H_v := restrictToFinset H (univ.erase v)
  have hcard9 : Fintype.card ↥(univ.erase v) = 9 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ, h10]
  have hfree_v : ¬ f43Minus.Embeds H_v :=
    not_embeds_of_embeds hfree (restrictToFinset_embeds H (univ.erase v))
  have hle := card_edges_le_of_card_nine_or_eleven (Or.inl hcard9) hfree_v
  rwa [card_edges_restrictToFinset, hcard9, balancedBipartiteCount_nine] at hle

private lemma not_embeds_complete_five_of_forall_erase_isIso_nine
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (h10 : Fintype.card V = 10)
    (hiso : ∀ v : V, (restrictToFinset H (univ.erase v)).IsIso (balancedBipartite3 9)) :
    ¬ (complete 3 (Fin 5)).Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset V := (univ : Finset (Fin 5)).image f
  have hScard : #S = 5 := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  have hpos : 0 < #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, h10, hScard]; omega
  rcases card_pos.mp hpos with ⟨v, hv⟩
  have hvnotS : v ∉ S := (mem_sdiff.mp hv).2
  have hfv : ∀ i : Fin 5, f i ∈ univ.erase v := fun i ↦
    mem_erase.mpr ⟨fun hEq ↦ hvnotS (hEq ▸ mem_image_of_mem f (mem_univ i)), mem_univ (f i)⟩
  let g : Fin 5 → ↥(univ.erase v) := fun i ↦ ⟨f i, hfv i⟩
  have hginj : Function.Injective g := fun i j hEq ↦ hfinj (congrArg Subtype.val hEq)
  have hemb_v : (complete 3 (Fin 5)).Embeds (restrictToFinset H (univ.erase v)) := by
    refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    have heH : e.image f ∈ H.edges := (isHom_iff.mp hfhom) e he
    have heSub : e.image f ⊆ univ.erase v := fun w hw ↦ by
      rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact hfv i
    have himg : (e.image f).subtype (· ∈ univ.erase v) = e.image g := by
      ext ⟨w, hw⟩
      simp only [g, mem_subtype, mem_image, Subtype.mk.injEq]
    exact mem_image.mpr ⟨e.image f, mem_induce_edges_iff.mpr ⟨heH, heSub⟩, himg⟩
  rcases isIso_iff.mp (hiso v) with ⟨φ⟩
  rcases embeds_iff.mp hemb_v with ⟨_, hg⟩
  exact not_embeds_complete_five_balancedBipartite3 9 (φ.isInducedEmbed.isEmbed.comp hg).embeds

/-- Every `f43Minus`-free `3`-uniform hypergraph `H` on `8 ≤ Fintype.card V ≤ 11` vertices has at
most `balancedBipartiteCount (Fintype.card V)` hyperedges. -/
theorem card_edges_le_balancedBipartiteCount_of_le_eleven
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn8 : 8 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11)
    (hfree : ¬ f43Minus.Embeds H) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) := by
  rcases (by omega : Fintype.card V = 8 ∨ (Fintype.card V = 9 ∨ Fintype.card V = 11) ∨
      Fintype.card V = 10) with h8 | h911 | h10
  · exact card_edges_le_balancedBipartiteCount_of_delete_four hn8 hfree fun _ hR _ ↦
      card_induce_compl_le_balancedBipartiteCount_of_card_eight h8 hR
  · exact card_edges_le_of_card_nine_or_eleven h911 hfree
  · have hsum := sum_card_induce_erase_eq H
    have hle700 : ∑ v : V, #(H.induce (univ.erase v)).edges ≤ 700 :=
      calc ∑ v : V, #(H.induce (univ.erase v)).edges
          ≤ ∑ _v : V, 70 := sum_le_sum fun v _ ↦
            card_induce_erase_le_seventy_of_card_ten h10 hfree v
        _ = 700 := by rw [sum_const, card_univ, h10, smul_eq_mul]
    rw [h10] at hsum ⊢
    rw [balancedBipartiteCount_ten]
    omega

/-- Among `f43Minus`-free `3`-uniform hypergraphs `H` on `8 ≤ Fintype.card V ≤ 11` vertices,
`#H.edges = balancedBipartiteCount (Fintype.card V)` holds if and only if `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_balancedBipartiteCount_iff_of_le_eleven
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn8 : 8 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11)
    (hfree : ¬ f43Minus.Embeds H) :
    #H.edges = balancedBipartiteCount (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  refine ⟨fun hcard ↦ ?_, card_edges_eq_balancedBipartiteCount_of_isIso⟩
  rcases (by omega : Fintype.card V = 8 ∨ (Fintype.card V = 9 ∨ Fintype.card V = 11) ∨
      Fintype.card V = 10) with h8 | h911 | h10
  · exact (card_edges_eq_balancedBipartiteCount_iff_of_delete_four hn8 hfree fun _ hR _ ↦
      card_induce_compl_le_balancedBipartiteCount_of_card_eight h8 hR).mp hcard
  · exact isIso_balancedBipartite3_of_card_nine_or_eleven h911 hfree hcard
  · have hsum := sum_card_induce_erase_eq H
    rw [hcard, h10, balancedBipartiteCount_ten] at hsum
    have hall70 : ∀ v : V, #(H.induce (univ.erase v)).edges = 70 := fun v ↦ by
      by_contra hne70
      have hlt70 : #(H.induce (univ.erase v)).edges ≤ 69 := by
        have hle := card_induce_erase_le_seventy_of_card_ten h10 hfree v; omega
      have her : ∑ w ∈ univ.erase v, #(H.induce (univ.erase w)).edges ≤ 630 :=
        calc ∑ w ∈ univ.erase v, #(H.induce (univ.erase w)).edges
            ≤ ∑ _w ∈ univ.erase v, 70 := sum_le_sum fun w _ ↦
              card_induce_erase_le_seventy_of_card_ten h10 hfree w
          _ = 630 := by rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, h10, smul_eq_mul]
      have hadd := add_sum_erase univ (fun w : V ↦ #(H.induce (univ.erase w)).edges) (mem_univ v)
      omega
    have hiso_v : ∀ v : V, (restrictToFinset H (univ.erase v)).IsIso (balancedBipartite3 9) :=
      fun v ↦ by
        have hcard9 : Fintype.card ↥(univ.erase v) = 9 := by
          rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ, h10]
        have hfree_v : ¬ f43Minus.Embeds (restrictToFinset H (univ.erase v)) :=
          not_embeds_of_embeds hfree (restrictToFinset_embeds H (univ.erase v))
        have hedg9 : #(restrictToFinset H (univ.erase v)).edges =
            balancedBipartiteCount (Fintype.card ↥(univ.erase v)) := by
          rw [card_edges_restrictToFinset, hall70 v, hcard9, balancedBipartiteCount_nine]
        have hiso := isIso_balancedBipartite3_of_card_nine_or_eleven (Or.inl hcard9) hfree_v hedg9
        rwa [hcard9] at hiso
    have hK5 : ¬ (complete 3 (Fin 5)).Embeds H :=
      not_embeds_complete_five_of_forall_erase_isIso_nine h10 hiso_v
    refine (card_edges_eq_balancedBipartiteCount_iff_of_delete_four hn8 hfree fun R hR _ ↦ ?_).mp
      hcard
    rw [h10, show 10 - 4 = 6 by omega, balancedBipartiteCount_six]
    by_contra hgt18
    exact hK5 (embeds_complete_five_of_nineteen_le_card_induce
      (Y := univ \ R) (by rw [card_sdiff_of_subset (subset_univ R), card_univ, h10, hR])
      (by omega))

end BaseOrders

/-! ### Main exact Turán theorem, all-order formula, and Turán density for $F^-_{4,3}$ -/

section MainTheorem

/-- Every `f43Minus`-free `3`-uniform hypergraph `H` on at least `8` vertices has at most
`balancedBipartiteCount (Fintype.card V)` hyperedges. -/
theorem card_edges_le_balancedBipartiteCount
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) := by
  suffices hmain : ∀ n : ℕ, 8 ≤ n → ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (G : UniformHypergraph 3 W), Fintype.card W = n → ¬ f43Minus.Embeds G →
      #G.edges ≤ balancedBipartiteCount n from
    hmain (Fintype.card V) hn H rfl hfree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn8 W _ _ G hW hGfree
    by_cases hn11 : n ≤ 11
    · rw [← hW]
      exact card_edges_le_balancedBipartiteCount_of_le_eleven (hW ▸ hn8) (hW ▸ hn11) hGfree
    · rw [← hW]
      refine card_edges_le_balancedBipartiteCount_of_delete_four (hW ▸ hn8) hGfree fun R hR _ ↦ ?_
      let G' := restrictToFinset G (univ \ R)
      have hcard' : Fintype.card ↥(univ \ R) = n - 4 := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ R), card_univ, hW, hR]
      have hfree' : ¬ f43Minus.Embeds G' :=
        not_embeds_of_embeds hGfree (restrictToFinset_embeds G (univ \ R))
      rw [← card_edges_restrictToFinset G (univ \ R), hW]
      exact ih (n - 4) (by omega) (by omega) G' hcard' hfree'

/-- Among `f43Minus`-free `3`-uniform hypergraphs `H` on at least `8` vertices,
`#H.edges = balancedBipartiteCount (Fintype.card V)` holds if and only if `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_balancedBipartiteCount_iff
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H) :
    #H.edges = balancedBipartiteCount (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  by_cases hn11 : Fintype.card V ≤ 11
  · exact card_edges_eq_balancedBipartiteCount_iff_of_le_eleven hn hn11 hfree
  · refine card_edges_eq_balancedBipartiteCount_iff_of_delete_four hn hfree fun R hR _ ↦ ?_
    let H' := restrictToFinset H (univ \ R)
    have hcard' : Fintype.card ↥(univ \ R) = Fintype.card V - 4 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ R), card_univ, hR]
    have hfree' : ¬ f43Minus.Embeds H' :=
      not_embeds_of_embeds hfree (restrictToFinset_embeds H (univ \ R))
    rw [← card_edges_restrictToFinset H (univ \ R), ← hcard']
    exact card_edges_le_balancedBipartiteCount (by omega) hfree'

/-- For every `n ≥ 8`, the exact Turán number `singleTuranNumber f43Minus n` equals
`balancedBipartiteCount n`. -/
theorem singleTuranNumber_f43Minus {n : ℕ} (hn : 8 ≤ n) :
    singleTuranNumber f43Minus n = balancedBipartiteCount n := by
  have hnot_empty : ¬ f43Minus.Embeds (empty 3 (Fin n)) := fun hemb ↦ by
    rcases f43Minus_edges_nonempty with ⟨e, he⟩
    rcases embeds_iff.mp hemb with ⟨_, hf⟩
    have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
    rw [edges_empty] at hedge
    exact notMem_empty _ hedge
  rcases exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with ⟨H, hHfree, hHcard⟩
  have hup : singleTuranNumber f43Minus n ≤ balancedBipartiteCount n := by
    rw [← hHcard]
    simpa only [Fintype.card_fin] using
      card_edges_le_balancedBipartiteCount (by rw [Fintype.card_fin]; exact hn) hHfree
  have hlo : balancedBipartiteCount n ≤ singleTuranNumber f43Minus n := by
    have h := card_edges_le_singleTuranNumber (not_embeds_f43Minus_balancedBipartite3 n)
    rwa [card_balancedBipartite3_edges] at h
  exact le_antisymm hup hlo

/-- Among `f43Minus`-free `3`-uniform hypergraphs `H` on at least `8` vertices,
`#H.edges = singleTuranNumber f43Minus (Fintype.card V)` holds if and only if `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_singleTuranNumber_f43Minus_iff
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : ¬ f43Minus.Embeds H) :
    #H.edges = singleTuranNumber f43Minus (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  rw [singleTuranNumber_f43Minus hn]
  exact card_edges_eq_balancedBipartiteCount_iff hn hfree

/-- Complete all-order formula for `singleTuranNumber f43Minus n`: `n.choose 3` for `n ≤ 6`, `31`
at `n = 7`, and `balancedBipartiteCount n` for `n ≥ 8`. -/
theorem singleTuranNumber_f43Minus_eq (n : ℕ) :
    singleTuranNumber f43Minus n =
      if n ≤ 6 then n.choose 3 else if n = 7 then 31 else balancedBipartiteCount n := by
  by_cases h6 : n ≤ 6
  · simp only [h6, ↓reduceIte, singleTuranNumber_f43Minus_of_le_six h6]
  · by_cases h7 : n = 7
    · subst h7
      simp only [show ¬ (7 : ℕ) ≤ 6 by omega, ↓reduceIte, singleTuranNumber_f43Minus_seven]
    · simp only [h6, h7, ↓reduceIte]
      exact singleTuranNumber_f43Minus (by omega)

/-- The Turán density `singleTuranDensity f43Minus` of `f43Minus` equals `3 / 4`. -/
theorem singleTuranDensity_f43Minus : singleTuranDensity f43Minus = 3 / 4 := by
  refine tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose f43Minus)
    (tendsto_balancedBipartiteCount_div_choose.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 8] with n hn
  rw [singleTuranNumber_f43Minus hn]

end MainTheorem

/-! ### Frankl–Huang–Rödl corollary and sharp threshold $m_0 = 3$ -/

section FranklHuangRodl

/-- Every `fhrFamily`-free `3`-uniform hypergraph `H` on at least `8` vertices has at most
`balancedBipartiteCount (Fintype.card V)` hyperedges. -/
theorem card_edges_le_balancedBipartiteCount_of_isFree_fhrFamily
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : H.IsFree fhrFamily) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) :=
  card_edges_le_balancedBipartiteCount hn (not_embeds_f43Minus_of_isFree_fhrFamily hfree)

/-- Among `fhrFamily`-free `3`-uniform hypergraphs `H` on at least `8` vertices,
`#H.edges = balancedBipartiteCount (Fintype.card V)` holds if and only if `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_balancedBipartiteCount_iff_of_isFree_fhrFamily
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : H.IsFree fhrFamily) :
    #H.edges = balancedBipartiteCount (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) :=
  card_edges_eq_balancedBipartiteCount_iff hn (not_embeds_f43Minus_of_isFree_fhrFamily hfree)

/-- For every `n ≥ 8`, the exact Turán number `turanNumber 3 fhrFamily n` equals
`balancedBipartiteCount n`. -/
theorem turanNumber_fhrFamily {n : ℕ} (hn : 8 ≤ n) :
    turanNumber 3 fhrFamily n = balancedBipartiteCount n := by
  have hempty : (empty 3 (Fin n)).IsFree fhrFamily :=
    (isFree_fhrFamily_balancedBipartite3 n).mono_edges (by simp)
  rcases exists_isFree_card_edges_eq_turanNumber hempty with ⟨H, hHfree, hHcard⟩
  have hup : turanNumber 3 fhrFamily n ≤ balancedBipartiteCount n := by
    rw [← hHcard]
    simpa only [Fintype.card_fin] using
      card_edges_le_balancedBipartiteCount_of_isFree_fhrFamily
        (by rw [Fintype.card_fin]; exact hn) hHfree
  have hlo : balancedBipartiteCount n ≤ turanNumber 3 fhrFamily n := by
    have h := card_edges_le_turanNumber (isFree_fhrFamily_balancedBipartite3 n)
    rwa [card_balancedBipartite3_edges] at h
  exact le_antisymm hup hlo

/-- Among `fhrFamily`-free `3`-uniform hypergraphs `H` on at least `8` vertices,
`#H.edges = turanNumber 3 fhrFamily (Fintype.card V)` holds if and only if `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem card_edges_eq_turanNumber_fhrFamily_iff
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 8 ≤ Fintype.card V) (hfree : H.IsFree fhrFamily) :
    #H.edges = turanNumber 3 fhrFamily (Fintype.card V) ↔
      H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  rw [turanNumber_fhrFamily hn]
  exact card_edges_eq_balancedBipartiteCount_iff_of_isFree_fhrFamily hn hfree

/-- For every `m > 3`, `turanNumber 3 fhrFamily (2 * m) = (2 * m).choose 3 - 2 * m.choose 3`. -/
theorem turanNumber_fhrFamily_two_mul {m : ℕ} (hm : 3 < m) :
    turanNumber 3 fhrFamily (2 * m) = (2 * m).choose 3 - 2 * m.choose 3 := by
  rw [turanNumber_fhrFamily (by omega), balancedBipartiteCount_two_mul]

/-- There exists a threshold `m₀` such that for every `m > m₀`,
`turanNumber 3 fhrFamily (2 * m) = (2 * m).choose 3 - 2 * m.choose 3` (namely `m₀ = 3`). -/
theorem exists_threshold_turanNumber_fhrFamily_two_mul :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m →
      turanNumber 3 fhrFamily (2 * m) = (2 * m).choose 3 - 2 * m.choose 3 :=
  ⟨3, fun _ hm ↦ turanNumber_fhrFamily_two_mul hm⟩

/-- At order `6`, `turanNumber 3 fhrFamily 6 = 20` because neither `7`-vertex member of `fhrFamily`
can embed into `complete 3 (Fin 6)`. -/
theorem turanNumber_fhrFamily_six : turanNumber 3 fhrFamily 6 = 20 := by
  have hup : turanNumber 3 fhrFamily 6 ≤ 20 :=
    (turanNumber_le_choose 3 fhrFamily 6).trans_eq (by decide)
  have hfree : (complete 3 (Fin 6)).IsFree fhrFamily := by
    refine isFree_fhrFamily_iff.mpr ⟨fun hemb ↦ ?_, fun hemb ↦ ?_⟩
    · rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
      simp only [Fintype.card_fin] at hcard; omega
    · rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
      simp only [Fintype.card_fin] at hcard; omega
  have hlo : 20 ≤ turanNumber 3 fhrFamily 6 := by
    have h := card_edges_le_turanNumber hfree
    rw [card_edges_complete, Fintype.card_fin] at h
    exact (show 20 = (6 : ℕ).choose 3 by decide).trans_le h
  exact le_antisymm hup hlo

/-- Sharpness of the threshold `m₀ = 3` in `turanNumber_fhrFamily_two_mul`: at `m = 3`,
`turanNumber 3 fhrFamily (2 * 3)` (`= 20`) differs from `(2 * 3).choose 3 - 2 * 3.choose 3`
(`= 18`). -/
theorem turanNumber_fhrFamily_two_mul_three_ne :
    turanNumber 3 fhrFamily (2 * 3) ≠ (2 * 3).choose 3 - 2 * (3 : ℕ).choose 3 := by
  rw [show 2 * 3 = 6 from rfl, turanNumber_fhrFamily_six]
  decide

/-- The Turán density `turanDensity 3 fhrFamily` of `fhrFamily` equals `3 / 4`. -/
theorem turanDensity_fhrFamily : turanDensity 3 fhrFamily = 3 / 4 := by
  refine tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity 3 fhrFamily)
    (tendsto_balancedBipartiteCount_div_choose.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 8] with n hn
  rw [turanNumber_fhrFamily hn]

end FranklHuangRodl

/-! ### Intended-domain joint non-vacuity witness -/

section NonVacuityWitness

/-- Joint extremal witness on `balancedBipartite3 8` (`48` hyperedges on `Fin 8`), confirming
simultaneously `fhrFamily`-freeness, `f43Minus`-freeness, the four-vertex deletion bound on all
complete `4`-sets, and the existence of complete `4`-sets exercising that deletion hypothesis. -/
theorem balancedBipartite3_eight_extremal_witness :
    #(balancedBipartite3 8).edges = 48 ∧
      (balancedBipartite3 8).IsFree fhrFamily ∧
      ¬ f43Minus.Embeds (balancedBipartite3 8) ∧
      (∀ R : Finset (Fin 8), #R = 4 → (balancedBipartite3 8).IsCompleteSet R →
        #((balancedBipartite3 8).induce (univ \ R)).edges ≤ balancedBipartiteCount 4) ∧
      (∃ R : Finset (Fin 8), #R = 4 ∧ (balancedBipartite3 8).IsCompleteSet R) := by
  refine ⟨by rw [card_balancedBipartite3_edges, balancedBipartiteCount_eight],
    isFree_fhrFamily_balancedBipartite3 8,
    not_embeds_f43Minus_balancedBipartite3 8,
    fun R hR _ ↦ ?_,
    exists_complete_four_set_of_three_mul_choose_lt (by simp) ?_⟩
  · simpa only [Fintype.card_fin] using
      card_induce_compl_le_balancedBipartiteCount_of_card_eight
        (H := balancedBipartite3 8) (Fintype.card_fin 8) hR
  · rw [card_balancedBipartite3_edges, balancedBipartiteCount_eight, Fintype.card_fin]
    decide

end NonVacuityWitness

end TauCeti.UniformHypergraph
