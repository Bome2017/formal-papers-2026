module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2608_24740.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_24740.BipartiteRegularity
import Papers.arxiv_2608_24740.ConspiracyRemoval
import Papers.arxiv_2608_24740.CountingLemma2
import Papers.arxiv_2608_24740.CrowdedTriads
import Papers.arxiv_2608_24740.GraphSparseRemoval
import Papers.arxiv_2608_24740.SparseRegularity
import Papers.arxiv_2608_24740.TriadPartitions

/-!
# Sparse Removal Lemma for $\mathcal{C}_7^-$ (`arXiv:2608.24740v1`)

This module formalizes Theorem 1.3 (`sparse_removal_c7Minus`), the
sparse removal lemma for $\mathcal{C}_7^-$ in $K_{1,2,2}$-free `3`-uniform hypergraphs, following
Section 2 of Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`) under standard Lean axioms. It also supplies
joint non-vacuity and non-triviality witnesses (`sparse_removal_c7Minus_nonvacuous` and
`c4_free_c5_sparse_removal_nonvacuous`) for Theorems 1.3 and 1.2.

## Main declarations

- `Papers.arxiv_2608_24740.sparse_removal_c7Minus`: Theorem 1.3,
  sparse removal lemma for $\mathcal{C}_7^-$ in $K_{1,2,2}$-free `3`-uniform hypergraphs.
- `Papers.arxiv_2608_24740.sparse_removal_c7Minus_nonvacuous`: genuine joint non-vacuity and
  non-trivial deletion witness for `sparse_removal_c7Minus` at $\mu = 1 / 2$.
- `Papers.arxiv_2608_24740.c4_free_c5_sparse_removal_nonvacuous`: genuine joint non-vacuity and
  non-trivial deletion witness for `c4_free_c5_sparse_removal` at $\mu = 1 / 2$.

## Source correspondence

- Section 1 (`sparse-removal.tex`, lines 395–403, Theorem 1.3 `\label{thm:spremovalmain}`):
  `sparse_removal_c7Minus`.
- Section 2 (`sparse-removal.tex`, lines 676–843, Proof of Theorem 1.3 assuming Propositions 2.3,
  2.4, 2.7, and 2.8): `sparse_removal_c7Minus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Power Identities and Hyperedge-Deletion Bounds -/

section Helpers

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_half_mul_pow_three {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 2) * x ^ 3 = x ^ ((5 : ℝ) / 2) := by
  rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]
  norm_num

private lemma rpow_neg_half_pow_six_mul_pow_seven {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 : ℝ) / 2)) ^ 6 * x ^ 7 = x ^ 4 := by
  rw [← Real.rpow_natCast (x ^ (-(1 : ℝ) / 2)) 6, ← Real.rpow_mul hx.le,
    ← Real.rpow_natCast x 7, ← Real.rpow_add hx]
  norm_num

private lemma rpow_one_mul_three_halves {x : ℝ} (hx : 0 < x) :
    x * x ^ ((3 : ℝ) / 2) = x ^ ((5 : ℝ) / 2) := by
  calc
    x * x ^ ((3 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
    _ = x ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add hx]
      norm_num

private lemma rpow_five_halves_eq_sq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]
    norm_num

private lemma card_edges_V0_le {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ} {τ : ℝ}
    (hn : 1 ≤ Fintype.card V) {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) :
    (#(H.edges.filter fun e ↦ ¬ Disjoint e P.V₀) : ℝ) ≤
      τ * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : (H.edges.filter fun e ↦ ¬ Disjoint e P.V₀) ⊆ P.V₀.biUnion (H.incEdges ·) := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, hnd⟩
    rcases not_disjoint_iff.mp hnd with ⟨v, hve, hv0⟩
    exact mem_biUnion.mpr ⟨v, hv0, UniformHypergraph.mem_incEdges_iff.mpr ⟨heH, hve⟩⟩
  have hcard_nat : #(H.edges.filter fun e ↦ ¬ Disjoint e P.V₀) ≤ ∑ v ∈ P.V₀, H.degree v := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    exact le_of_eq (sum_congr rfl fun v _ ↦ (H.degree_def v).symm)
  have hsum_real : (∑ v ∈ P.V₀, (H.degree v : ℝ)) ≤ (#P.V₀ : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    calc
      ∑ v ∈ P.V₀, (H.degree v : ℝ)
        ≤ ∑ _v ∈ P.V₀, (n : ℝ) ^ ((3 : ℝ) / 2) :=
          sum_le_sum fun v _ ↦ degree_le_rpow_of_k122_free hfree v
      _ = (#P.V₀ : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [sum_const, nsmul_eq_mul]
  have hV0_le : (#P.V₀ : ℝ) ≤ τ * (n : ℝ) := (isPairPartition_iff.mp hP).2.2.2.2.2.2.1
  calc
    (#(H.edges.filter fun e ↦ ¬ Disjoint e P.V₀) : ℝ)
      ≤ ∑ v ∈ P.V₀, (H.degree v : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ (#P.V₀ : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := hsum_real
    _ ≤ (τ * (n : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hV0_le (Real.rpow_nonneg hn_pos.le _)
    _ = τ * (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [mul_assoc, rpow_one_mul_three_halves hn_pos]

private lemma card_edges_inter_part_eq_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H) (S : Finset V) :
    (#(H.edges.filter fun e ↦ #(e ∩ S) = 2) : ℝ) ≤
      (1 / 2 : ℝ) * (#S : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) +
        (1 / 2 : ℝ) * (#S : ℝ) * (Fintype.card V : ℝ) := by
  classical
  set n := Fintype.card V
  set E2 := H.edges.filter fun e ↦ #(e ∩ S) = 2
  have hdouble : 2 * #E2 = ∑ u ∈ S, #(E2.filter (u ∈ ·)) := by
    have hlhs : 2 * #E2 = ∑ e ∈ E2, #(S.filter (· ∈ e)) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he ↦ ?_
      have hfilt : S.filter (· ∈ e) = e ∩ S := by
        ext v
        rw [mem_filter, mem_inter]
        exact and_comm
      rw [hfilt, (mem_filter.mp he).2]
    rw [hlhs]
    have hsum_e : ∀ e ∈ E2, #(S.filter (· ∈ e)) = ∑ u ∈ S, if u ∈ e then 1 else 0 := by
      intro e _
      rw [← sum_filter, card_eq_sum_ones]
    rw [sum_congr rfl hsum_e, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_filter, card_eq_sum_ones]
  have hu_bound : ∀ u ∈ S,
      (#(E2.filter (u ∈ ·)) : ℝ) ≤ (#S : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ) := by
    intro u hu
    let A_u : Finset {v : V // v ≠ u} := Finset.univ.filter fun x ↦ x.1 ∈ S
    let B_u : Finset {v : V // v ≠ u} := Finset.univ.filter fun x ↦ x.1 ∉ S
    let L_u : Finset ({v : V // v ≠ u} × {v : V // v ≠ u}) :=
      (B_u ×ˢ A_u).filter fun q ↦ (vertexLink H u).Adj q.1 q.2
    have hsub_img : E2.filter (u ∈ ·) ⊆ L_u.image fun q ↦ ({u, q.1.1, q.2.1} : Finset V) := by
      intro e he
      rcases mem_filter.mp he with ⟨he2, hue⟩
      rcases mem_filter.mp he2 with ⟨heH, hcard2⟩
      have he3 : #e = 3 := H.edge_card e heH
      have hu_inter : u ∈ e ∩ S := mem_inter.mpr ⟨hue, hu⟩
      have hcard_erase : #((e ∩ S).erase u) = 1 := by
        rw [card_erase_of_mem hu_inter, hcard2]
      rcases card_eq_one.mp hcard_erase with ⟨x, hx⟩
      have hx_mem : x ∈ (e ∩ S).erase u := hx ▸ mem_singleton_self x
      have hxu : x ≠ u := (mem_erase.mp hx_mem).1
      have hxe : x ∈ e := (mem_inter.mp (mem_erase.mp hx_mem).2).1
      have hxS : x ∈ S := (mem_inter.mp (mem_erase.mp hx_mem).2).2
      have hcard_sdiff : #(e \ S) = 1 := by
        have h := card_sdiff_add_card_inter e S
        omega
      rcases card_eq_one.mp hcard_sdiff with ⟨y, hy⟩
      have hy_mem : y ∈ e \ S := hy ▸ mem_singleton_self y
      have hye : y ∈ e := (mem_sdiff.mp hy_mem).1
      have hyS : y ∉ S := (mem_sdiff.mp hy_mem).2
      have hyu : y ≠ u := fun h ↦ hyS (h ▸ hu)
      have hyx : y ≠ x := fun h ↦ hyS (h ▸ hxS)
      have hsub3 : ({u, y, x} : Finset V) ⊆ e := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hcard_3 : #({u, y, x} : Finset V) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · exact mem_singleton.not.mpr hyx
        · rw [mem_insert, mem_singleton]
          push Not
          exact ⟨hyu.symm, hxu.symm⟩
      have hEq_e : ({u, y, x} : Finset V) = e :=
        eq_of_subset_of_card_le hsub3 (by rw [hcard_3, he3])
      refine mem_image.mpr ⟨(⟨y, hyu⟩, ⟨x, hxu⟩), mem_filter.mpr ⟨mem_product.mpr ?_, ?_⟩, hEq_e⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _, hyS⟩, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩
      · exact vertexLink_adj.mpr ⟨fun h ↦ hyx (congrArg Subtype.val h), hEq_e.symm ▸ heH⟩
    have hcard_le_bip : #(E2.filter (u ∈ ·)) ≤ bipEdgeCount (vertexLink H u) B_u A_u := by
      have hbip : #L_u = bipEdgeCount (vertexLink H u) B_u A_u := by
        rw [bipEdgeCount_def]
      exact (card_le_card hsub_img).trans (card_image_le.trans_eq hbip)
    have hA_le : #A_u ≤ #S := by
      have hsubA : A_u.image Subtype.val ⊆ S := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨x, hx, rfl⟩
        exact (mem_filter.mp hx).2
      rw [← card_image_of_injective A_u Subtype.val_injective]
      exact card_le_card hsubA
    have hB_le : #B_u ≤ n := by
      rw [← card_image_of_injective B_u Subtype.val_injective]
      exact card_le_univ _
    have hlink_free := (k122_free_iff_forall_vertexLink_c4_free H).mp hfree u
    have hc4 := c4_free_bipartite_edges_le hlink_free B_u A_u
    have hA_leR : (#A_u : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hA_le
    have hB_leR : (#B_u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le
    have hsqrt_le : Real.sqrt (#B_u : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hB_leR
    have hmul_le : (#A_u : ℝ) * Real.sqrt (#B_u : ℝ) ≤ (#S : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul hA_leR hsqrt_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    have hcardR : (#(E2.filter (u ∈ ·)) : ℝ) ≤ (bipEdgeCount (vertexLink H u) B_u A_u : ℝ) := by
      exact_mod_cast hcard_le_bip
    linarith
  have hsum_ub : (∑ u ∈ S, (#(E2.filter (u ∈ ·)) : ℝ)) ≤
      (#S : ℝ) * ((#S : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by
    calc
      ∑ u ∈ S, (#(E2.filter (u ∈ ·)) : ℝ)
        ≤ ∑ _u ∈ S, ((#S : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := sum_le_sum hu_bound
      _ = (#S : ℝ) * ((#S : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hdoubleR : (2 : ℝ) * (#E2 : ℝ) = ∑ u ∈ S, (#(E2.filter (u ∈ ·)) : ℝ) := by
    exact_mod_cast hdouble
  linarith

private lemma card_edges_part_two_or_more_le {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} (hn : 1 ≤ Fintype.card V) (ht : 1 ≤ t)
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) :
    (#(H.edges.filter fun e ↦ ∃ i : Fin t, 2 ≤ #(e ∩ P.part i)) : ℝ) ≤
      ((t : ℝ)⁻¹ + (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)) *
        (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  classical
  set n := Fintype.card V
  let i₀ : Fin t := ⟨0, ht⟩
  set m := #(P.part i₀)
  have hpart_eq : ∀ i : Fin t, #(P.part i) = m :=
    fun i ↦ (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.1 i i₀
  have htm_le : (t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.mul_card_part_le_card i₀
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have htm := hP.mul_card_part_le_card i₀
    exact_mod_cast le_trans (Nat.le_mul_of_pos_left m ht) htm
  let E_B := H.edges.filter fun e ↦ ∃ i : Fin t, 2 ≤ #(e ∩ P.part i)
  let E2 : Fin t → Finset (Finset V) := fun i ↦ H.edges.filter fun e ↦ #(e ∩ P.part i) = 2
  let E3 : Fin t → Finset (Finset V) := fun i ↦ H.edges.filter fun e ↦ #(e ∩ P.part i) = 3
  have hsub : E_B ⊆ Finset.univ.biUnion fun i ↦ E2 i ∪ E3 i := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, i, hi2⟩
    have hle3 : #(e ∩ P.part i) ≤ 3 :=
      (card_le_card inter_subset_left).trans_eq (H.edge_card e heH)
    refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    rcases Nat.lt_or_eq_of_le hle3 with hlt3 | heq3
    · exact mem_union_left _ (mem_filter.mpr ⟨heH, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heH, heq3⟩)
  have hi_bound : ∀ i : Fin t,
      (#(E2 i ∪ E3 i) : ℝ) ≤ (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) + (m : ℝ) * (n : ℝ) := by
    intro i
    have h2 : (#(E2 i) : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) +
        (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have h := card_edges_inter_part_eq_two_le hfree (P.part i)
      rwa [hpart_eq i] at h
    have hE3_sub : E3 i ⊆ (H.induce (P.part i)).edges := by
      intro e he
      rcases mem_filter.mp he with ⟨heH, hcard3⟩
      refine UniformHypergraph.mem_induce_edges_iff.mpr ⟨heH, ?_⟩
      have hEq : e ∩ P.part i = e :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hcard3, H.edge_card e heH])
      exact hEq ▸ inter_subset_right
    have h3 : (#(E3 i) : ℝ) ≤ (1 / 3 : ℝ) * (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      have h_ind := card_induce_edges_le_rpow_of_k122_free hfree (P.part i)
      have h_card : (#(E3 i) : ℝ) ≤ (#(H.induce (P.part i)).edges : ℝ) := by
        exact_mod_cast card_le_card hE3_sub
      have hrpow : (#(P.part i) : ℝ) ^ ((5 : ℝ) / 2) = (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by
        rw [hpart_eq i, rpow_five_halves_eq_sq_sqrt (Nat.cast_nonneg m)]
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hm_le_n
      have h_m2_sqrt : (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)
      linarith [h_card, h_ind, hrpow, h_m2_sqrt]
    have huni : (#(E2 i ∪ E3 i) : ℝ) ≤ (#(E2 i) : ℝ) + (#(E3 i) : ℝ) := by
      exact_mod_cast card_union_le (E2 i) (E3 i)
    have hmn_nn : 0 ≤ (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by positivity
    have hmn2_nn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
    linarith
  have hsum_le : (#E_B : ℝ) ≤ (t : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt (n : ℝ) + (m : ℝ) * (n : ℝ)) := by
    have hcard_nat : #E_B ≤ ∑ i : Fin t, #(E2 i ∪ E3 i) :=
      (card_le_card hsub).trans card_biUnion_le
    calc
      (#E_B : ℝ) ≤ ∑ i : Fin t, (#(E2 i ∪ E3 i) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ _i : Fin t, ((m : ℝ) ^ 2 * Real.sqrt (n : ℝ) + (m : ℝ) * (n : ℝ)) :=
          sum_le_sum fun i _ ↦ hi_bound i
      _ = (t : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt (n : ℝ) + (m : ℝ) * (n : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hterm1 : (t : ℝ) * (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) ≤
      (t : ℝ)⁻¹ * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ ht_pos]
    have hsq : ((t : ℝ) * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htm_le 2
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (n : ℝ))
    rw [← rpow_five_halves_eq_sq_sqrt hn_pos.le] at hmul
    linarith
  have hterm2 : (t : ℝ) * ((m : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hle : (t : ℝ) * ((m : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have h1 : (t : ℝ) * (m : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right htm_le hn_pos.le
      linarith
    have hpow2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      norm_num
    exact hle.trans_eq hpow2
  linarith

private def triadQuintuples (t ℓ : ℕ) : Finset (Quintuple t ℓ) :=
  (Finset.univ : Finset (Quintuple t ℓ)).filter fun q ↦
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1

private lemma mem_triadQuintuples_iff {t ℓ : ℕ} {q : Quintuple t ℓ} :
    q ∈ triadQuintuples t ℓ ↔ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 := by
  simp only [triadQuintuples, mem_filter, mem_univ, true_and]

private lemma pairwiseDisjoint_triadPaths {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) :
    (triadQuintuples t ℓ : Set (Quintuple t ℓ)).PairwiseDisjoint
      fun q ↦ triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hp_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hg_disj := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.2.2.1
  intro q₁ hq₁ q₂ hq₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro tr htr₁ htr₂
  rw [mem_coe, mem_triadQuintuples_iff] at hq₁ hq₂
  rw [mem_triadPaths_iff] at htr₁ htr₂
  simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
    VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
    VertexPairPartition.triadOf_rightGraph] at htr₁ htr₂
  have hi : q₁.1 = q₂.1 := by
    by_contra h
    exact disjoint_left.mp (hp_disj h) htr₁.1 htr₂.1
  have hj : q₁.2.1 = q₂.2.1 := by
    by_contra h
    exact disjoint_left.mp (hp_disj h) htr₁.2.1 htr₂.2.1
  have hk : q₁.2.2.1 = q₂.2.2.1 := by
    by_contra h
    exact disjoint_left.mp (hp_disj h) htr₁.2.2.1 htr₂.2.2.1
  rcases q₁ with ⟨i₁, j₁, k₁, α₁, β₁⟩
  rcases q₂ with ⟨i₂, j₂, k₂, α₂, β₂⟩
  dsimp only at hi hj hk hq₁ htr₁ htr₂
  subst hi hj hk
  have hα : α₁ = α₂ := by
    by_contra h
    exact (hg_disj i₁ j₁ hq₁.1 h).le_bot ⟨htr₁.2.2.2.1, htr₂.2.2.2.1⟩
  have hβ : β₁ = β₂ := by
    by_contra h
    exact (hg_disj j₁ k₁ hq₁.2.2 h).le_bot ⟨htr₁.2.2.2.2, htr₂.2.2.2.2⟩
  subst hα hβ
  exact hne rfl

private lemma card_biUnion_low_density_triads_le {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ d p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (H : UniformHypergraph 3 V)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P) :
    (#(((triadQuintuples t ℓ).filter fun q ↦
        triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ d * p).biUnion
      fun q ↦ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
      d * p * (Fintype.card V : ℝ) ^ 3 := by
  classical
  set Q_low := (triadQuintuples t ℓ).filter fun q ↦
    triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ d * p
  have hbi :
      #(Q_low.biUnion fun q ↦
          supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
        ∑ q ∈ Q_low, supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    card_biUnion_le.trans_eq (sum_congr rfl fun q _ ↦ (supportedEdgeCount_def H _).symm)
  have hterm : ∀ q ∈ Q_low,
      (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) ≤
        d * p * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) := by
    intro q hq
    set P_q := P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hdens : triadDensity H P_q ≤ d * p := (mem_filter.mp hq).2
    by_cases h0 : #(triadPaths P_q) = 0
    · have hsupp0 : supportedEdgeCount H P_q = 0 :=
        Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H P_q).trans_eq h0)
      rw [hsupp0, h0, Nat.cast_zero, mul_zero]
    · have hpos : (0 : ℝ) < (#(triadPaths P_q) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [triadDensity_def] at hdens
      exact (div_le_iff₀ hpos).mp hdens
  have hsum_paths_nat :
      ∑ q ∈ triadQuintuples t ℓ,
          #(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
        (Fintype.card V) ^ 3 := by
    rw [← card_biUnion (pairwiseDisjoint_triadPaths hP)]
    refine (card_le_univ _).trans_eq ?_
    simp [pow_succ, mul_assoc]
  have hsum_sub :
      (∑ q ∈ Q_low, (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)) ≤
        (Fintype.card V : ℝ) ^ 3 := by
    have hnat : ∑ q ∈ Q_low, #(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
        (Fintype.card V) ^ 3 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _).trans
        hsum_paths_nat
    exact_mod_cast hnat
  calc
    (#(Q_low.biUnion fun q ↦
        supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)
      ≤ ∑ q ∈ Q_low,
          (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
          exact_mod_cast hbi
    _ ≤ ∑ q ∈ Q_low,
          d * p * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) :=
          sum_le_sum hterm
    _ = d * p *
          ∑ q ∈ Q_low, (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) :=
          (mul_sum _ _ _).symm
    _ ≤ d * p * (Fintype.card V : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum_sub (mul_nonneg hd hp)

private lemma card_biUnion_triads_not_crowded_le {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ ε C p α : ℝ} (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
    (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹) (hC : 0 ≤ C) (hp : 0 ≤ p)
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P) {Q : Finset (Quintuple t ℓ)}
    (hQ_sys : IsQuintupleSystem Q) (hQ_nc : ∀ q ∈ Q, q ∉ crowdedQuintuples H P C p)
    (hQ_card : (#Q : ℝ) ≤ α * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) :
    (#(Q.biUnion fun q ↦
      supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
      2 * C * α * p * (Fintype.card V : ℝ) ^ 3 := by
  set n := Fintype.card V
  rcases isEquitablePartition_iff.mp hP with ⟨hp_part, _, hreg⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hcoeff : 1 / (ℓ : ℝ) ^ 2 + 2 * ε ≤ 2 / (ℓ : ℝ) ^ 2 := by
    have h8 : (1 : ℝ) / (ℓ : ℝ) ^ 2 + 2 * (8 * (ℓ : ℝ) ^ 2)⁻¹ ≤ 2 / (ℓ : ℝ) ^ 2 := by
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
      field_simp
      norm_num
    linarith only [h8, hε]
  have hpart_bound : ∀ i : Fin t, (#(P.part i) : ℝ) ≤ (n : ℝ) / (t : ℝ) := fun i ↦ by
    rw [le_div_iff₀ ht_pos]
    have hmul : (t : ℝ) * (#(P.part i) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hp_part.mul_card_part_le_card i
    linarith only [hmul]
  have hbi :
      #(Q.biUnion fun q ↦
          supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
        ∑ q ∈ Q, supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    card_biUnion_le.trans_eq (sum_congr rfl fun q _ ↦ (supportedEdgeCount_def H _).symm)
  have hterm : ∀ q ∈ Q,
      (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) ≤
        2 * C * p * (n : ℝ) ^ 3 / ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) := by
    intro q hq
    obtain ⟨hij, hik, hjk⟩ := isQuintupleSystem_iff.mp hQ_sys q hq
    set P_q := P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hnot : ¬ (q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ C * p ≤ triadDensity H P_q) :=
      fun h ↦ hQ_nc q hq (mem_crowdedQuintuples_iff.mpr h)
    have hdens : triadDensity H P_q ≤ C * p := by
      by_contra! hgt
      exact hnot ⟨hij, hik, hjk, hgt.le⟩
    have hL : IsBipartiteRegular P_q.leftGraph P_q.X P_q.Y ε (1 / (ℓ : ℝ)) := by
      rw [VertexPairPartition.triadOf_leftGraph, VertexPairPartition.triadOf_X,
        VertexPairPartition.triadOf_Y]
      exact hreg q.1 q.2.1 hij q.2.2.2.1
    have hR : IsBipartiteRegular P_q.rightGraph P_q.Y P_q.Z ε (1 / (ℓ : ℝ)) := by
      rw [VertexPairPartition.triadOf_rightGraph, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z]
      exact hreg q.2.1 q.2.2.1 hjk q.2.2.2.2
    have hpaths_le := card_triadPaths_le_of_regular hℓ hL hR
    have hprod_le : (#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ) ≤ ((n : ℝ) / (t : ℝ)) ^ 3 := by
      have hx : (#P_q.X : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        dsimp only [P_q]
        rw [VertexPairPartition.triadOf_X]
        exact hpart_bound q.1
      have hy : (#P_q.Y : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        dsimp only [P_q]
        rw [VertexPairPartition.triadOf_Y]
        exact hpart_bound q.2.1
      have hz : (#P_q.Z : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        dsimp only [P_q]
        rw [VertexPairPartition.triadOf_Z]
        exact hpart_bound q.2.2.1
      have hxy : (#P_q.X : ℝ) * (#P_q.Y : ℝ) ≤ ((n : ℝ) / (t : ℝ)) * ((n : ℝ) / (t : ℝ)) :=
        mul_le_mul hx hy (Nat.cast_nonneg _) (by positivity)
      have hxyz : (#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ) ≤
          ((n : ℝ) / (t : ℝ)) * ((n : ℝ) / (t : ℝ)) * ((n : ℝ) / (t : ℝ)) :=
        mul_le_mul hxy hz (Nat.cast_nonneg _) (by positivity)
      exact hxyz.trans_eq (by ring)
    have hpaths_ub : (#(triadPaths P_q) : ℝ) ≤
        (2 / (ℓ : ℝ) ^ 2) * ((n : ℝ) / (t : ℝ)) ^ 3 := by
      have h1 : (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * (#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ) ≤
          (2 / (ℓ : ℝ) ^ 2) * (#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ) := by
        have hm3 : 0 ≤ (#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff hm3]
      have h2 : (2 / (ℓ : ℝ) ^ 2) * ((#P_q.X : ℝ) * (#P_q.Y : ℝ) * (#P_q.Z : ℝ)) ≤
          (2 / (ℓ : ℝ) ^ 2) * ((n : ℝ) / (t : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      nlinarith only [hpaths_le, h1, h2]
    have hsupp_le : (supportedEdgeCount H P_q : ℝ) ≤ C * p * (#(triadPaths P_q) : ℝ) := by
      by_cases h0 : #(triadPaths P_q) = 0
      · have hsupp0 : supportedEdgeCount H P_q = 0 :=
          Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H P_q).trans_eq h0)
        rw [hsupp0, h0, Nat.cast_zero, mul_zero]
      · have hpos : (0 : ℝ) < (#(triadPaths P_q) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [triadDensity_def] at hdens
        exact (div_le_iff₀ hpos).mp hdens
    calc
      (supportedEdgeCount H P_q : ℝ)
        ≤ C * p * (#(triadPaths P_q) : ℝ) := hsupp_le
      _ ≤ C * p * ((2 / (ℓ : ℝ) ^ 2) * ((n : ℝ) / (t : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hpaths_ub (mul_nonneg hC hp)
      _ = 2 * C * p * (n : ℝ) ^ 3 / ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) := by ring
  calc
    (#(Q.biUnion fun q ↦
        supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)
      ≤ ∑ q ∈ Q, (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
          exact_mod_cast hbi
    _ ≤ ∑ _q ∈ Q, (2 * C * p * (n : ℝ) ^ 3 / ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) := sum_le_sum hterm
    _ = (#Q : ℝ) * (2 * C * p * (n : ℝ) ^ 3 / ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (α * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) *
          (2 * C * p * (n : ℝ) ^ 3 / ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hQ_card (by positivity)
    _ = 2 * C * α * p * (n : ℝ) ^ 3 := by
          have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
          have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
          field_simp

private lemma not_embeds_c7Minus_of_avoiding_deletions {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ ε δ d C p : ℝ} {H H' : UniformHypergraph 3 V}
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    (hsub : H'.edges ⊆ H.edges)
    {Q' : Finset (Quintuple t ℓ)}
    (hQ'_free : conspiracies ((reducedQuintuples H P δ d p \ crowdedQuintuples H P C p) \ Q') = ∅)
    (hno_A : ∀ e ∈ H'.edges, Disjoint e P.V₀)
    (hno_B : ∀ e ∈ H'.edges, ∀ i : Fin t, #(e ∩ P.part i) < 2)
    (hno_C : ∀ e ∈ H'.edges, ∀ q ∈ triadQuintuples t ℓ,
      triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ d * p →
      e ∉ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hno_D : ∀ e ∈ H'.edges, ∀ q ∈ crowdedQuintuples H P C p,
      e ∉ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hno_E : ∀ e ∈ H'.edges, ∀ q ∈ irregularTriads H P δ p \ crowdedQuintuples H P C p,
      e ∉ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
    (hno_F : ∀ e ∈ H'.edges, ∀ q ∈ Q',
      e ∉ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :
    ¬ c7Minus.Embeds H' := by
  classical
  rw [UniformHypergraph.embeds_iff]
  rintro ⟨f, hf_emb⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
  have hp_part := hP.isPairPartition
  have hpart_disj := (isPairPartition_iff.mp hp_part).2.2.2.2.1
  have hcov := (isPairPartition_iff.mp hp_part).2.2.2.2.2.1
  let kOf : ZMod 7 → ZMod 7 := fun r ↦ if r = 0 then 1 else r
  have hkOf_ne : ∀ r : ZMod 7, kOf r ≠ 0 := fun r ↦ by
    dsimp only [kOf]
    split_ifs with hr <;> [decide; exact hr]
  have hkOf_mem : ∀ r : ZMod 7,
      r ∈ tightCycleEdge 7 (kOf r) ∧ r + 1 ∈ tightCycleEdge 7 (kOf r) := by
    intro r
    dsimp only [kOf]
    split_ifs with hr
    · subst hr
      rw [mem_tightCycleEdge_iff, mem_tightCycleEdge_iff]
      decide
    · rw [mem_tightCycleEdge_iff, mem_tightCycleEdge_iff]
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have hf_edge : ∀ k : ZMod 7, k ≠ 0 → (tightCycleEdge 7 k).image f ∈ H'.edges := fun k hk ↦
    hf_hom.image_mem (mem_c7Minus_edges_iff.mpr ⟨k, hk, rfl⟩)
  have hi_ex : ∀ r : ZMod 7, ∃ i : Fin t, f r ∈ P.part i := by
    intro r
    have hdisj := hno_A _ (hf_edge (kOf r) (hkOf_ne r))
    have hmem : f r ∈ (tightCycleEdge 7 (kOf r)).image f :=
      mem_image_of_mem f (hkOf_mem r).1
    have hnot0 : f r ∉ P.V₀ := disjoint_left.mp hdisj hmem
    rcases hcov (f r) with h0 | ⟨i, hi⟩
    · exact absurd h0 hnot0
    · exact ⟨i, hi⟩
  choose i hi_mem using hi_ex
  have hi_ne : ∀ {k r s : ZMod 7}, k ≠ 0 → r ≠ s →
      r ∈ tightCycleEdge 7 k → s ∈ tightCycleEdge 7 k → i r ≠ i s := by
    intro k r s hk hrs hr hs heq
    let e := (tightCycleEdge 7 k).image f
    have he_mem : e ∈ H'.edges := hf_edge k hk
    have hlt2 := hno_B e he_mem (i r)
    have hsub2 : ({f r, f s} : Finset V) ⊆ e ∩ P.part (i r) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact mem_inter.mpr ⟨mem_image_of_mem f hr, hi_mem r⟩
      · rw [mem_singleton.mp hv']
        exact mem_inter.mpr ⟨mem_image_of_mem f hs, heq ▸ hi_mem s⟩
    have hcard2 : #({f r, f s} : Finset V) = 2 := card_pair (hf_inj.ne hrs)
    have hle : 2 ≤ #(e ∩ P.part (i r)) := hcard2 ▸ card_le_card hsub2
    omega
  have hi_step : ∀ r : ZMod 7, i r ≠ i (r + 1) := fun r ↦
    hi_ne (hkOf_ne r)
      (by intro h; exact absurd (by linear_combination -h : (1 : ZMod 7) = 0) (by decide))
      (hkOf_mem r).1 (hkOf_mem r).2
  have hj_ex : ∀ r : ZMod 7, ∃ α : Fin ℓ, (P.pairGraph (i r) (i (r + 1)) α).Adj (f r) (f (r + 1)) :=
    fun r ↦ (hp_part.existsUnique_pairGraph_adj (hi_step r) (hi_mem r) (hi_mem (r + 1))).exists
  choose j hj_adj using hj_ex
  let c : Conspiracy t ℓ := (i, j)
  have hc_mem :
      c ∈ conspiracies ((reducedQuintuples H P δ d p \ crowdedQuintuples H P C p) \ Q') := by
    rw [mem_conspiracies_iff, isConspiracy_iff]
    intro k hk
    let q : Quintuple t ℓ := (i (k - 1), i k, i (k + 1), j (k - 1), j k)
    have hq12 : q.1 ≠ q.2.1 := by
      simpa only [q, sub_add_cancel] using hi_step (k - 1)
    have hq23 : q.2.1 ≠ q.2.2.1 := hi_step k
    have hq13 : q.1 ≠ q.2.2.1 := hi_ne hk
      (by intro h; exact absurd (by linear_combination -h : (2 : ZMod 7) = 0) (by decide))
      (mem_tightCycleEdge_iff.mpr (Or.inl rfl))
      (mem_tightCycleEdge_iff.mpr (Or.inr (Or.inr rfl)))
    have hq_triad : q ∈ triadQuintuples t ℓ := mem_triadQuintuples_iff.mpr ⟨hq12, hq13, hq23⟩
    let e := (tightCycleEdge 7 k).image f
    have he_mem : e ∈ H'.edges := hf_edge k hk
    have hpath : (f (k - 1), f k, f (k + 1)) ∈
        triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
      rw [mk_mem_triadPaths_iff, VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
        VertexPairPartition.triadOf_rightGraph]
      refine ⟨hi_mem (k - 1), hi_mem k, hi_mem (k + 1), ?_, hj_adj k⟩
      simpa only [q, sub_add_cancel] using hj_adj (k - 1)
    have hset : ({f (k - 1), f k, f (k + 1)} : Finset V) = e := by
      simp only [e, tightCycleEdge_def, image_insert, image_singleton]
    have hsupp : e ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
      mem_supportedEdges_iff.mpr ⟨hsub he_mem, f (k - 1), f k, f (k + 1), hpath, hset⟩
    have hnot_low : ¬ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ d * p :=
      fun hle ↦ hno_C e he_mem q hq_triad hle hsupp
    have hnot_cr : q ∉ crowdedQuintuples H P C p := fun hcr ↦ hno_D e he_mem q hcr hsupp
    have hnot_irr : q ∉ irregularTriads H P δ p := fun hir ↦
      hno_E e he_mem q (mem_sdiff.mpr ⟨hir, hnot_cr⟩) hsupp
    have hreg : IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
      by_contra hnr
      exact hnot_irr (mem_irregularTriads_iff.mpr ⟨hq12, hq13, hq23, hnr⟩)
    have hnot_Q' : q ∉ Q' := fun hq' ↦ hno_F e he_mem q hq' hsupp
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_reducedQuintuples_iff.mpr ?_, hnot_cr⟩, hnot_Q'⟩
    exact ⟨hq12, hq13, hq23, le_of_not_ge hnot_low, hreg⟩
  rw [hQ'_free] at hc_mem
  exact notMem_empty c hc_mem

end Helpers

/-! ### 2. Main Result: Theorem 1.3 (`sparse_removal_c7Minus`) -/

/-- **Theorem 1.3 (Sparse removal lemma for $\mathcal{C}_7^-$)**: for every $\mu > 0$, there exist
`c_SR > 0` and `n₀ ≥ 1` such that every $K_{1,2,2}$-free `3`-uniform hypergraph `H` on `n ≥ n₀`
vertices with at most `c_SR * p ^ 6 * n ^ 7` (`p = n ^ (-1 / 2)`) unlabeled copies of
$\mathcal{C}_7^-$ can be made $\mathcal{C}_7^-$-free by removing fewer than `μ * p * n ^ 3`
hyperedges. -/
theorem sparse_removal_c7Minus {μ : ℝ} (hμ : 0 < μ) :
    ∃ (c_SR : ℝ) (n₀ : ℕ), 0 < c_SR ∧ 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V],
        n₀ ≤ Fintype.card V →
        let p : ℝ := (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)
        ∀ (H : UniformHypergraph 3 V),
          ¬ k122.Embeds H →
          (copyCount c7Minus H : ℝ) ≤ c_SR * p ^ 6 * (Fintype.card V : ℝ) ^ 7 →
          ∃ H' : UniformHypergraph 3 V, H'.edges ⊆ H.edges ∧
            (#(H.edges \ H'.edges) : ℝ) < μ * p * (Fintype.card V : ℝ) ^ 3 ∧
            ¬ c7Minus.Embeds H' := by
  let μ₀ : ℝ := min μ (1 / 2)
  have hμ₀_pos : 0 < μ₀ := lt_min hμ (by norm_num)
  have hμ₀_le_μ : μ₀ ≤ μ := min_le_left _ _
  have hμ₀_half : μ₀ ≤ 1 / 2 := min_le_right _ _
  let C : ℝ := 8 / μ₀
  let d : ℝ := μ₀ / 8
  let ρ : ℝ := μ₀ / (8 * C)
  have hC_ge16 : 16 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ hμ₀_pos]
    linarith only [hμ₀_half]
  have hC_ge1 : 1 ≤ C := by linarith only [hC_ge16]
  have hC_pos : 0 < C := by linarith only [hC_ge16]
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith only [hμ₀_half]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨cDR₀, hcDR₀_pos, hconsp_rem⟩ := c7Minus_conspiracy_removal hρ_pos
  let cDR : ℝ := min cDR₀ 1
  have hcDR_pos : 0 < cDR := lt_min hcDR₀_pos one_pos
  have hcDR_le0 : cDR ≤ cDR₀ := min_le_left _ _
  have hcDR_le1 : cDR ≤ 1 := min_le_right _ _
  let τ : ℝ := μ₀ / 65
  let δ : ℝ := d ^ 6 * cDR ^ 3 / 2 ^ 27
  let ℓ₀ : ℕ := 1
  let t₀ : ℕ := max ⌈24 / μ₀⌉₊ ⌈16 / cDR⌉₊
  let ε : ℕ → ℝ := fun ℓ ↦ d ^ 4 * cDR ^ 2 / (2 ^ 21 * (ℓ : ℝ) ^ 2)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_65 : τ ≤ 1 / 65 := by dsimp only [τ]; linarith only [hμ₀_half]
  have hτ_4 : τ ≤ 1 / 4 := by linarith only [hτ_65]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have ht₀_pos : 1 ≤ t₀ := by
    have h24 : 1 ≤ ⌈24 / μ₀⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact h24.trans (le_max_left _ _)
  have hℓ₀_pos : 1 ≤ ℓ₀ := le_rfl
  have hε_spec : ∀ x : ℕ, 1 ≤ x → 0 < ε x ∧ ε x ≤ 1 := by
    intro x hx
    have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hnum : d ^ 4 * cDR ^ 2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hd_pos.le hd_le1) (pow_le_one₀ hcDR_pos.le hcDR_le1)
        (pow_nonneg hcDR_pos.le 2) zero_le_one).trans_eq (one_mul 1)
    have hden : (1 : ℝ) ≤ 2 ^ 21 * (x : ℝ) ^ 2 := by nlinarith only [hxR]
    refine ⟨by dsimp only [ε]; positivity, ?_⟩
    dsimp only [ε]
    exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
  obtain ⟨T₀, L₀, n₀_reg, hT₀, hL₀, hn₀_reg, hreg⟩ :=
    sparse_hypergraph_regularity hτ_pos hδ_pos ε hε_spec ht₀_pos hℓ₀_pos
  let n₀ : ℕ := max n₀_reg (max ((32 * L₀ * T₀) ^ 2) ⌈(32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀) ^ 2⌉₊)
  let c_SR : ℝ := d ^ 10 * cDR ^ 4 / (2 ^ 32 * (L₀ : ℝ) ^ 3 * (T₀ : ℝ) ^ 5)
  have hc_SR_pos : 0 < c_SR := by
    have hL₀R : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr hL₀
    have hT₀R : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr hT₀
    dsimp only [c_SR]
    positivity
  refine ⟨c_SR, n₀, hc_SR_pos, hn₀_reg.trans (le_max_left _ _), ?_⟩
  intro V _ _ hn_ge p H hfree hcopy_le
  classical
  set n := Fintype.card V
  have hn_reg : n₀_reg ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos_nat : 1 ≤ n := hn₀_reg.trans hn_reg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_n3 : p * (n : ℝ) ^ 3 = (n : ℝ) ^ ((5 : ℝ) / 2) := rpow_neg_half_mul_pow_three hn_pos
  have hp6_n7 : p ^ 6 * (n : ℝ) ^ 7 = (n : ℝ) ^ 4 := rpow_neg_half_pow_six_mul_pow_seven hn_pos
  have hedges_ub : (#H.edges : ℝ) ≤ p * (n : ℝ) ^ 3 :=
    (card_edges_le_rpow_of_k122_free hfree).trans_eq hp_n3.symm
  obtain ⟨t, ℓ, P, ht₀_t, ht_T₀, hℓ₀_ℓ, hℓ_L₀, hP_eq, hirreg_le⟩ :=
    hreg hn_reg H hfree hedges_ub
  have ht1 : 1 ≤ t := ht₀_pos.trans ht₀_t
  have hℓ1 : 1 ≤ ℓ := hℓ₀_pos.trans hℓ₀_ℓ
  have hε_ℓ : ε ℓ ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹ := by
    have hnum : d ^ 4 * cDR ^ 2 ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hd_pos.le hd_le1) (pow_le_one₀ hcDR_pos.le hcDR_le1)
        (pow_nonneg hcDR_pos.le 2) zero_le_one).trans_eq (one_mul 1)
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    dsimp only [ε]
    rw [inv_eq_one_div]
    exact div_le_div₀ zero_le_one hnum (by positivity) (by nlinarith only [sq_nonneg (ℓ : ℝ)])
  have hn_sq_lt : (32 * ℓ * t) ^ 2 ≤ n := by
    have h1 : 32 * ℓ * t ≤ 32 * L₀ * T₀ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 32 hℓ_L₀) ht_T₀
    have h2 : (32 * ℓ * t) ^ 2 ≤ (32 * L₀ * T₀) ^ 2 := Nat.pow_le_pow_left h1 2
    exact h2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge)
  let E_A := H.edges.filter fun e ↦ ¬ Disjoint e P.V₀
  let E_B := H.edges.filter fun e ↦ ∃ i : Fin t, 2 ≤ #(e ∩ P.part i)
  let C_quints := (triadQuintuples t ℓ).filter fun q ↦
    triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ d * p
  let E_C := C_quints.biUnion fun q ↦
    supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  let E_D := (crowdedQuintuples H P C p).biUnion fun q ↦
    supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  let E_E := (irregularTriads H P δ p \ crowdedQuintuples H P C p).biUnion fun q ↦
    supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  let Q_keep := reducedQuintuples H P δ d p \ crowdedQuintuples H P C p
  have hQ_keep_sys : IsQuintupleSystem Q_keep :=
    (isQuintupleSystem_reducedQuintuples H P δ d p).mono sdiff_subset
  have hQ_keep_consp : (#(conspiracies Q_keep) : ℝ) ≤ cDR * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 := by
    by_contra! hgt
    have hconsp_ge : cDR * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 ≤
        (#(conspiracies (reducedQuintuples H P δ d p)) : ℝ) := by
      have hsub_c : conspiracies Q_keep ⊆ conspiracies (reducedQuintuples H P δ d p) :=
        conspiracies_mono sdiff_subset
      have hcard_c : (#(conspiracies Q_keep) : ℝ) ≤
          (#(conspiracies (reducedQuintuples H P δ d p)) : ℝ) := by
        exact_mod_cast card_le_card hsub_c
      exact hgt.le.trans hcard_c
    have ht_16 : 16 / cDR ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ht₀_t)
    let lam : ℝ := d ^ 10 * cDR ^ 4 / (2 ^ 31 * (ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5)
    have hcount := sparse_counting_c7Minus hd_pos hd_le1 hcDR_pos hcDR_le1 hτ_pos hτ_65 hδ_pos
      le_rfl (hε_spec ℓ hℓ1).1 le_rfl (rfl : lam = _) ht1 hℓ1 ht_16 le_rfl hfree hP_eq hconsp_ge
    have h2cSR : 2 * c_SR ≤ lam := by
      have hℓ_le : (ℓ : ℝ) ^ 3 ≤ (L₀ : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hℓ_L₀) 3
      have ht_le : (t : ℝ) ^ 5 ≤ (T₀ : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ht_T₀) 5
      have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hden :
          2 ^ 31 * (ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5 ≤ 2 ^ 31 * (L₀ : ℝ) ^ 3 * (T₀ : ℝ) ^ 5 := by
        have hlt35 : (ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5 ≤ (L₀ : ℝ) ^ 3 * (T₀ : ℝ) ^ 5 :=
          mul_le_mul hℓ_le ht_le (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hlt35 (by positivity : (0 : ℝ) ≤ 2 ^ 31)
        simpa only [mul_assoc] using hmul
      have h2eq : 2 * c_SR = d ^ 10 * cDR ^ 4 / (2 ^ 31 * (L₀ : ℝ) ^ 3 * (T₀ : ℝ) ^ 5) := by
        dsimp only [c_SR]; ring
      rw [h2eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hcopy_lt : (copyCount c7Minus H : ℝ) ≤ c_SR * (n : ℝ) ^ 4 := by
      rwa [mul_assoc, hp6_n7] at hcopy_le
    have hn4_pos : 0 < c_SR * (n : ℝ) ^ 4 := mul_pos hc_SR_pos (pow_pos hn_pos 4)
    have h2mul : 2 * (c_SR * (n : ℝ) ^ 4) ≤ lam * (n : ℝ) ^ 4 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2cSR (by positivity)
    linarith only [hcount, hcopy_lt, hn4_pos, h2mul]
  have hQ_keep_consp₀ : (#(conspiracies Q_keep) : ℝ) ≤ cDR₀ * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 :=
    hQ_keep_consp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcDR_le0 (by positivity)) (by positivity))
  obtain ⟨Q', hQ'_sub, hQ'_card, hQ'_free⟩ := hconsp_rem t ℓ Q_keep hQ_keep_sys hQ_keep_consp₀
  let E_F := Q'.biUnion fun q ↦
    supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  let E_del := E_A ∪ E_B ∪ E_C ∪ E_D ∪ E_E ∪ E_F
  let H' : UniformHypergraph 3 V :=
    ⟨H.edges \ E_del, fun e he ↦ H.edge_card e (sdiff_subset he)⟩
  refine ⟨H', sdiff_subset, ?_, ?_⟩
  · have hA_ub : (#E_A : ℝ) ≤ τ * (n : ℝ) ^ ((5 : ℝ) / 2) :=
      card_edges_V0_le hn_pos_nat hfree hP_eq.isPairPartition
    have hB_ub : (#E_B : ℝ) ≤ ((t : ℝ)⁻¹ + p) * (n : ℝ) ^ ((5 : ℝ) / 2) :=
      card_edges_part_two_or_more_le hn_pos_nat ht1 hfree hP_eq.isPairPartition
    have hC_ub : (#E_C : ℝ) ≤ d * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      exact (card_biUnion_low_density_triads_le hd_pos.le hp_pos.le H
        hP_eq.isPairPartition).trans_eq (by rw [mul_assoc, hp_n3])
    have hD_ub : (#E_D : ℝ) ≤ (μ₀ / 4) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hD := card_biUnion_crowdedQuintuples_le hC_ge1 ht1 hℓ1 hε_ℓ hτ_4 hn_sq_lt rfl hfree hP_eq
      have h2C : (2 : ℝ) / C = μ₀ / 4 := by
        dsimp only [C]
        field_simp [hμ₀_pos.ne']
        norm_num
      rwa [h2C, mul_assoc, hp_n3] at hD
    have hE_ub : (#E_E : ℝ) ≤ 2 * C * δ * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hE_sys : IsQuintupleSystem (irregularTriads H P δ p \ crowdedQuintuples H P C p) := by
        rw [isQuintupleSystem_iff]
        intro q hq
        rcases mem_irregularTriads_iff.mp (mem_sdiff.mp hq).1 with ⟨h1, h2, h3, _⟩
        exact ⟨h1, h2, h3⟩
      have hE_nc : ∀ q ∈ irregularTriads H P δ p \ crowdedQuintuples H P C p,
          q ∉ crowdedQuintuples H P C p := fun _ hq ↦ (mem_sdiff.mp hq).2
      have hE_card : (#(irregularTriads H P δ p \ crowdedQuintuples H P C p) : ℝ) ≤
          δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
        have hs : (#(irregularTriads H P δ p \ crowdedQuintuples H P C p) : ℝ) ≤
            (#(irregularTriads H P δ p) : ℝ) := by
          exact_mod_cast card_le_card sdiff_subset
        exact hs.trans hirreg_le
      exact (card_biUnion_triads_not_crowded_le ht1 hℓ1 hε_ℓ hC_pos.le hp_pos.le
        hP_eq hE_sys hE_nc hE_card).trans_eq (by rw [mul_assoc, mul_assoc, hp_n3]; ring)
    have hF_ub : (#E_F : ℝ) ≤ (μ₀ / 4) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hF_sys : IsQuintupleSystem Q' := hQ_keep_sys.mono hQ'_sub
      have hF_nc : ∀ q ∈ Q', q ∉ crowdedQuintuples H P C p :=
        fun q hq ↦ (mem_sdiff.mp (hQ'_sub hq)).2
      have hF := card_biUnion_triads_not_crowded_le ht1 hℓ1 hε_ℓ hC_pos.le hp_pos.le
        hP_eq hF_sys hF_nc hQ'_card
      have h2Cρ : 2 * C * ρ = μ₀ / 4 := by
        dsimp only [ρ]
        field_simp [hC_pos.ne']
        norm_num
      rwa [h2Cρ, mul_assoc, hp_n3] at hF
    have ht_inv_ub : (t : ℝ)⁻¹ ≤ μ₀ / 24 := by
      have hceil : 24 / μ₀ ≤ (t : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ht₀_t)
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      rw [inv_eq_one_div, div_le_iff₀ htR]
      have h1 : 24 ≤ (t : ℝ) * μ₀ := (div_le_iff₀ hμ₀_pos).mp hceil
      linarith only [h1]
    have hp_ub : p ≤ μ₀ / 32 := by
      have hceil_nat : ⌈(32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀) ^ 2⌉₊ ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
      have hceil : (32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀) ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
      have hsqrt_ge : 32 / μ₀ ≤ Real.sqrt (n : ℝ) := by
        have h32 : 32 / μ₀ ≤ 32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀ := by
          have h32_nat : 32 ≤ 32 * L₀ * T₀ := by
            rw [Nat.mul_assoc]
            exact Nat.le_mul_of_pos_right 32 (Nat.mul_pos hL₀ hT₀)
          have h32_le : (32 : ℝ) ≤ 32 * (L₀ : ℝ) * (T₀ : ℝ) := by exact_mod_cast h32_nat
          exact div_le_div_of_nonneg_right h32_le hμ₀_pos.le
        have hsq : 32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀ ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * (L₀ : ℝ) * (T₀ : ℝ) / μ₀)]
          exact Real.sqrt_le_sqrt hceil
        exact h32.trans hsq
      have hp_eq : p = (Real.sqrt (n : ℝ))⁻¹ := rpow_neg_half_eq_inv_sqrt hn_pos.le
      rw [hp_eq, inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have h1 : 32 ≤ Real.sqrt (n : ℝ) * μ₀ := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_ge hμ₀_pos.le
        rwa [div_mul_cancel₀ _ hμ₀_pos.ne'] at hmul
      have hmul_eq : μ₀ / 32 * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * μ₀ / 32 := by ring
      linarith only [h1, hmul_eq]
    have h2Cδ_lt : 2 * C * δ < μ₀ / 4 := by
      have hcDR3 : cDR ^ 3 ≤ 1 := pow_le_one₀ hcDR_pos.le hcDR_le1
      have hμ₀4 : μ₀ ^ 4 ≤ 1 := pow_le_one₀ hμ₀_pos.le (by linarith only [hμ₀_half])
      have hprod : μ₀ ^ 4 * cDR ^ 3 ≤ 1 :=
        (mul_le_mul hμ₀4 hcDR3 (pow_nonneg hcDR_pos.le 3) zero_le_one).trans_eq (one_mul 1)
      have h2Cδ_eq : 2 * C * δ = μ₀ * (μ₀ ^ 4 * cDR ^ 3) / 2 ^ 41 := by
        dsimp only [C, δ, d]
        field_simp [hμ₀_pos.ne']
        ring
      rw [h2Cδ_eq]
      have h1 : μ₀ * (μ₀ ^ 4 * cDR ^ 3) ≤ μ₀ :=
        (mul_le_mul_of_nonneg_left hprod hμ₀_pos.le).trans_eq (mul_one μ₀)
      have hdiv : μ₀ * (μ₀ ^ 4 * cDR ^ 3) / 2 ^ 41 ≤ μ₀ / 2 ^ 41 :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith only [hdiv, hμ₀_pos]
    have hABC_lt : (#E_A : ℝ) + (#E_B : ℝ) + (#E_C : ℝ) < (μ₀ / 4) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hn52_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      have hcoeff_lt : τ + (t : ℝ)⁻¹ + p + d < μ₀ / 4 := by
        dsimp only [τ, d]
        linarith only [hμ₀_pos, ht_inv_ub, hp_ub]
      have hmul := mul_lt_mul_of_pos_right hcoeff_lt hn52_pos
      have hsum_eq : (τ + (t : ℝ)⁻¹ + p + d) * (n : ℝ) ^ ((5 : ℝ) / 2) =
          τ * (n : ℝ) ^ ((5 : ℝ) / 2) + ((t : ℝ)⁻¹ + p) * (n : ℝ) ^ ((5 : ℝ) / 2) +
            d * (n : ℝ) ^ ((5 : ℝ) / 2) := by ring
      linarith only [hA_ub, hB_ub, hC_ub, hmul, hsum_eq]
    have hsdiff_sub : H.edges \ H'.edges ⊆ E_del := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heH, heH'⟩
      by_contra hnot
      exact heH' (mem_sdiff.mpr ⟨heH, hnot⟩)
    have hcard_del_le : (#(H.edges \ H'.edges) : ℝ) ≤
        (#E_A : ℝ) + (#E_B : ℝ) + (#E_C : ℝ) + (#E_D : ℝ) + (#E_E : ℝ) + (#E_F : ℝ) := by
      have h1 := card_le_card hsdiff_sub
      have h2 := card_union_le (E_A ∪ E_B ∪ E_C ∪ E_D ∪ E_E) E_F
      have h3 := card_union_le (E_A ∪ E_B ∪ E_C ∪ E_D) E_E
      have h4 := card_union_le (E_A ∪ E_B ∪ E_C) E_D
      have h5 := card_union_le (E_A ∪ E_B) E_C
      have h6 := card_union_le E_A E_B
      exact_mod_cast h1.trans (h2.trans (by omega))
    have hE_lt : (#E_E : ℝ) < (μ₀ / 4) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have hn52_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      exact hE_ub.trans_lt (mul_lt_mul_of_pos_right h2Cδ_lt hn52_pos)
    have hμ₀_bound : μ₀ * (n : ℝ) ^ ((5 : ℝ) / 2) ≤ μ * p * (n : ℝ) ^ 3 := by
      rw [mul_assoc, hp_n3]
      exact mul_le_mul_of_nonneg_right hμ₀_le_μ (Real.rpow_nonneg hn_pos.le _)
    have h4_eq : 4 * (μ₀ / 4 * (n : ℝ) ^ ((5 : ℝ) / 2)) = μ₀ * (n : ℝ) ^ ((5 : ℝ) / 2) := by ring
    linarith only [hcard_del_le, hABC_lt, hD_ub, hE_lt, hF_ub, hμ₀_bound, h4_eq]
  · refine not_embeds_c7Minus_of_avoiding_deletions hP_eq sdiff_subset hQ'_free
      (fun e he ↦ by
        have h := (mem_sdiff.mp he).2
        by_contra hnot
        exact h (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_filter.mpr ⟨sdiff_subset he, hnot⟩)))))))
      (fun e he i ↦ by
        have h := (mem_sdiff.mp he).2
        by_contra! hge
        exact h (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨sdiff_subset he, i, hge⟩)))))))
      (fun e he q hq hdens hsupp ↦ (mem_sdiff.mp he).2 (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hq, hdens⟩, hsupp⟩))))))
      (fun e he q hq hsupp ↦ (mem_sdiff.mp he).2 (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨q, hq, hsupp⟩)))))
      (fun e he q hq hsupp ↦ (mem_sdiff.mp he).2 (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨q, hq, hsupp⟩))))
      (fun e he q hq hsupp ↦ (mem_sdiff.mp he).2 (mem_union_right _
        (mem_biUnion.mpr ⟨q, hq, hsupp⟩)))

/-! ### 3. Joint Non-Vacuity and Non-Triviality Witnesses -/

section NonVacuity

private def cycleGraph5On (n : ℕ) (hn : 5 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := ∃ a b : Fin 5,
    Fin.castLE hn a = u ∧ Fin.castLE hn b = v ∧ (SimpleGraph.cycleGraph 5).Adj a b
  symm := ⟨fun _ _ ⟨a, b, ha, hb, hadj⟩ ↦ ⟨b, a, hb, ha, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, ha, hb, hadj⟩ ↦ by
    have hval := congrArg Fin.val (ha.trans hb.symm)
    exact hadj.ne (Fin.ext hval)⟩

private instance instDecidableRelCycleGraph5OnAdj (n : ℕ) (hn : 5 ≤ n) :
    DecidableRel (cycleGraph5On n hn).Adj :=
  fun _ _ ↦ Fintype.decidableExistsFintype

private lemma cycleGraph5_adj_pair {a b d : Fin 5}
    (hab : (SimpleGraph.cycleGraph 5).Adj a b) (had : (SimpleGraph.cycleGraph 5).Adj a d)
    (hbd : b ≠ d) : (b = a - 1 ∧ d = a + 1) ∨ (b = a + 1 ∧ d = a - 1) := by
  revert hbd had hab d b a
  decide

private lemma cycleGraph5_common_nb {x y : Fin 5}
    (h1 : (SimpleGraph.cycleGraph 5).Adj (x - 1) y)
    (h2 : (SimpleGraph.cycleGraph 5).Adj (x + 1) y) : y = x := by
  revert h2 h1 y x
  decide

private lemma cycleGraph_four_free_cycleGraph_five :
    (SimpleGraph.cycleGraph 4).Free (SimpleGraph.cycleGraph 5) := by
  rintro ⟨f⟩
  have h01 : (SimpleGraph.cycleGraph 5).Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 : (SimpleGraph.cycleGraph 5).Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 : (SimpleGraph.cycleGraph 5).Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 : (SimpleGraph.cycleGraph 5).Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  rcases cycleGraph5_adj_pair h01 h30.symm h13 with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · rw [hb] at h12
    rw [hd] at h23
    exact h02 (cycleGraph5_common_nb h12 h23.symm).symm
  · rw [hb] at h12
    rw [hd] at h23
    exact h02 (cycleGraph5_common_nb h23.symm h12).symm

private lemma cycleGraph_four_free_cycleGraph5On (n : ℕ) (hn : 5 ≤ n) :
    (SimpleGraph.cycleGraph 4).Free (cycleGraph5On n hn) := by
  rintro ⟨f⟩
  have hcast_inj : Function.Injective (Fin.castLE hn) := fun _ _ h ↦ by
    have hval := congrArg Fin.val h
    exact Fin.ext hval
  have hex : ∀ k : Fin 4, ∃ a : Fin 5, Fin.castLE hn a = f k := by
    have hadj4_all : ∀ k : Fin 4, (SimpleGraph.cycleGraph 4).Adj k (k + 1) := by decide
    intro k
    rcases f.toHom.map_adj (hadj4_all k) with ⟨a, _, ha, _, _⟩
    exact ⟨a, ha⟩
  choose g hg using hex
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦
    f.injective (by
      rw [SimpleGraph.Copy.toHom_apply, SimpleGraph.Copy.toHom_apply, ← hg k₁, ← hg k₂, h])
  have hg_hom : ∀ {u v : Fin 4}, (SimpleGraph.cycleGraph 4).Adj u v →
      (SimpleGraph.cycleGraph 5).Adj (g u) (g v) := by
    intro u v huv
    rcases f.toHom.map_adj huv with ⟨a, b, ha, hb, hadj⟩
    rw [← hcast_inj (ha.trans (hg u).symm), ← hcast_inj (hb.trans (hg v).symm)]
    exact hadj
  exact cycleGraph_four_free_cycleGraph_five ⟨⟨⟨g, hg_hom⟩, hg_inj⟩⟩

private lemma copyCount_cycleGraph5On (n : ℕ) (hn : 5 ≤ n) :
    (cycleGraph5On n hn).copyCount (SimpleGraph.cycleGraph 5) = 1 := by
  classical
  let G := cycleGraph5On n hn
  have hcast_inj : Function.Injective (Fin.castLE hn) := fun _ _ h ↦ by
    have hval := congrArg Fin.val h
    exact Fin.ext hval
  have hle1 : G.copyCount (SimpleGraph.cycleGraph 5) ≤ 1 := by
    rw [SimpleGraph.copyCount_eq_card_image_copyToSubgraph]
    refine card_le_one.mpr ?_
    intro S₁ hS₁ S₂ hS₂
    rcases mem_image.mp hS₁ with ⟨f₁, _, rfl⟩
    rcases mem_image.mp hS₂ with ⟨f₂, _, rfl⟩
    have hverts : ∀ f : (SimpleGraph.cycleGraph 5).Copy G,
        f.toSubgraph.verts = Set.range (Fin.castLE hn) := by
      intro f
      have hf_inj : Function.Injective (⇑f) := fun x y h ↦ f.injective h
      have himg_sub : Finset.univ.image (⇑f) ⊆ Finset.univ.image (Fin.castLE hn) := by
        have hadj5_all : ∀ a : Fin 5, (SimpleGraph.cycleGraph 5).Adj a (a + 1) := by decide
        intro v hv
        rcases mem_image.mp hv with ⟨a, _, rfl⟩
        rcases f.toHom.map_adj (hadj5_all a) with ⟨a', _, ha', _, _⟩
        exact mem_image.mpr ⟨a', mem_univ _, ha'⟩
      have himg_eq : Finset.univ.image (⇑f) = Finset.univ.image (Fin.castLE hn) :=
        eq_of_subset_of_card_le himg_sub (by
          rw [card_image_of_injective _ hcast_inj, card_image_of_injective _ hf_inj])
      ext v
      have hv := congrArg (v ∈ ·) himg_eq
      simp only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.verts_top, Set.image_univ,
        Set.mem_range, mem_image, mem_univ, true_and] at hv ⊢
      exact eq_iff_iff.mp hv
    have hadj_iff : ∀ (f : (SimpleGraph.cycleGraph 5).Copy G) (u v : Fin n),
        f.toSubgraph.Adj u v ↔ G.Adj u v := by
      intro f u v
      have hf_inj : Function.Injective (⇑f) := fun x y h ↦ f.injective h
      let E5 := (SimpleGraph.cycleGraph 5).edgeFinset
      have hEf_sub : E5.image (Sym2.map ⇑f) ⊆ G.edgeFinset := by
        intro e he
        rcases mem_image.mp he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact f.toHom.map_adj he0
      have hEG_eq : G.edgeFinset = E5.image (Sym2.map (Fin.castLE hn)) := by
        ext e
        induction e using Sym2.ind with | _ u' v' =>
        simp only [E5, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_image]
        constructor
        · rintro ⟨a, b, rfl, rfl, hadj⟩
          exact ⟨s(a, b), hadj, rfl⟩
        · rintro ⟨e0, he0, heEq⟩
          induction e0 using Sym2.ind with | _ a b =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heEq
          rcases heEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, rfl, rfl, he0⟩
          · exact ⟨b, a, rfl, rfl, he0.symm⟩
      have hEf_eq : E5.image (Sym2.map ⇑f) = G.edgeFinset :=
        eq_of_subset_of_card_le hEf_sub (by
          rw [hEG_eq, card_image_of_injective _ (Sym2.map.injective hcast_inj),
            card_image_of_injective _ (Sym2.map.injective hf_inj)])
      have hpair_eq := eq_iff_iff.mp (congrArg (s(u, v) ∈ ·) hEf_eq)
      rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.edgeSet_map,
        SimpleGraph.Subgraph.edgeSet_top, ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset,
        ← hpair_eq]
      simp only [E5, mem_image, SimpleGraph.mem_edgeFinset, Set.mem_image,
        SimpleGraph.Copy.coe_toHom]
    exact SimpleGraph.Subgraph.ext ((hverts f₁).trans (hverts f₂).symm) (by
      ext u v
      exact (hadj_iff f₁ u v).trans (hadj_iff f₂ u v).symm)
  have hge1 : 1 ≤ G.copyCount (SimpleGraph.cycleGraph 5) :=
    SimpleGraph.copyCount_pos.mpr ⟨⟨⟨Fin.castLE hn, fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩, hcast_inj⟩⟩
  exact Nat.le_antisymm hle1 hge1

/-- Joint non-vacuity and non-trivial deletion witness for `sparse_removal_c7Minus` at
$\mu = 1 / 2$: embedding a single copy of $\mathcal{C}_7^-$ into `ULift.{u} (Fin n)` yields a
$K_{1,2,2}$-free hypergraph with `copyCount c7Minus H = 1 ≤ c_SR * p ^ 6 * n ^ 7` from which
applying `sparse_removal_c7Minus` deletes at least one hyperedge. -/
theorem sparse_removal_c7Minus_nonvacuous.{u} :
    ∃ (c_SR : ℝ) (n₀ : ℕ), 0 < c_SR ∧ 1 ≤ n₀ ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V],
        n₀ ≤ Fintype.card V →
        let p : ℝ := (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)
        ∀ (H : UniformHypergraph 3 V),
          ¬ k122.Embeds H →
          (copyCount c7Minus H : ℝ) ≤ c_SR * p ^ 6 * (Fintype.card V : ℝ) ^ 7 →
          ∃ H' : UniformHypergraph 3 V, H'.edges ⊆ H.edges ∧
            (#(H.edges \ H'.edges) : ℝ) < (1 / 2 : ℝ) * p * (Fintype.card V : ℝ) ^ 3 ∧
            ¬ c7Minus.Embeds H') ∧
      ∃ (n : ℕ) (H H' : UniformHypergraph 3 (ULift.{u} (Fin n))),
        n₀ ≤ n ∧
        ¬ k122.Embeds H ∧
        copyCount c7Minus H = 1 ∧
        (copyCount c7Minus H : ℝ) ≤
          c_SR * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 6 * (n : ℝ) ^ 7 ∧
        H'.edges ⊆ H.edges ∧
        0 < #(H.edges \ H'.edges) ∧
        (#(H.edges \ H'.edges) : ℝ) <
          (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ 3 ∧
        ¬ c7Minus.Embeds H' := by
  obtain ⟨c_SR, n₀, hc_pos, hn₀, hrem⟩ := sparse_removal_c7Minus.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  let n : ℕ := max 7 (max n₀ (⌈1 / c_SR⌉₊ + 1))
  have hn7 : 7 ≤ n := le_max_left _ _
  have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_ceil : ⌈1 / c_SR⌉₊ + 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  let ι : ZMod 7 → ULift.{u} (Fin n) :=
    fun k ↦ ULift.up ⟨k.val, lt_of_lt_of_le (ZMod.val_lt k) hn7⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    ZMod.val_injective 7 (congrArg (fun w ↦ w.down.val) h)
  let H_single : UniformHypergraph 3 (ULift.{u} (Fin n)) :=
    { edges := c7Minus.edges.image fun e ↦ e.image ι
      edge_card := fun _ he ↦ by
        rcases mem_image.mp he with ⟨e, he_mem, rfl⟩
        rw [card_image_of_injective e hι_inj]
        exact c7Minus.edge_card e he_mem }
  have hc7_cov : ∀ k : ZMod 7, ∃ e ∈ c7Minus.edges, k ∈ e := fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      exact ⟨tightCycleEdge 7 1, mem_c7Minus_edges_iff.mpr ⟨1, by decide, rfl⟩,
        mem_tightCycleEdge_iff.mpr (Or.inl (by decide))⟩
    · exact ⟨tightCycleEdge 7 k, mem_c7Minus_edges_iff.mpr ⟨k, hk, rfl⟩,
        mem_tightCycleEdge_iff.mpr (Or.inr (Or.inl rfl))⟩
  have hdeg_c7 : ∀ k : ZMod 7, c7Minus.degree k ≤ 3 := fun k ↦ by
    rw [UniformHypergraph.degree_def]
    have hsub : c7Minus.incEdges k ⊆
        ({k - 1, k, k + 1} : Finset (ZMod 7)).image (tightCycleEdge 7) := by
      intro e he
      rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨he_c7, hke⟩
      rcases mem_c7Minus_edges_iff.mp he_c7 with ⟨i, _, rfl⟩
      rw [mem_tightCycleEdge_iff] at hke
      refine mem_image.mpr ⟨i, ?_, rfl⟩
      rcases hke with rfl | rfl | rfl <;> rw [mem_insert, mem_insert, mem_singleton]
      · right; right; ring
      · right; left; rfl
      · left; ring
    exact (card_le_card hsub).trans (card_image_le.trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans_eq (by rw [card_singleton])))))
  have hk122_deg0 : k122.degree 0 = 4 := by
    rw [UniformHypergraph.degree_def]
    have heq : k122.incEdges 0 = k122.edges := by
      ext e
      rw [UniformHypergraph.mem_incEdges_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rw [k122_def] at h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    rw [heq, card_k122_edges]
  have hfree_k122 : ¬ k122.Embeds H_single := by
    rw [UniformHypergraph.embeds_iff]
    rintro ⟨f, hf_emb⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
    have hdeg_le : k122.degree 0 ≤ H_single.degree (f 0) := by
      rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]
      refine card_le_card_of_injOn (fun e ↦ e.image f) (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ hEq ↦ Finset.image_injective hf_inj hEq)
      rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heK, h0e⟩
      exact UniformHypergraph.mem_incEdges_iff.mpr ⟨hf_hom.image_mem heK, mem_image_of_mem f h0e⟩
    have hdeg_H : H_single.degree (f 0) ≤ 3 := by
      by_cases hrange : ∃ k : ZMod 7, ι k = f 0
      · rcases hrange with ⟨k, hk⟩
        have hsub : H_single.incEdges (f 0) ⊆ (c7Minus.incEdges k).image (Finset.image ι) := by
          intro e' he'
          rcases UniformHypergraph.mem_incEdges_iff.mp he' with ⟨he'H, hmem⟩
          rcases mem_image.mp he'H with ⟨e, he_c7, rfl⟩
          rw [← hk, mem_image] at hmem
          rcases hmem with ⟨k', hk'e, hk'⟩
          rw [hι_inj hk'] at hk'e
          exact mem_image_of_mem _ (UniformHypergraph.mem_incEdges_iff.mpr ⟨he_c7, hk'e⟩)
        have hc7 := hdeg_c7 k
        rw [UniformHypergraph.degree_def] at hc7 ⊢
        exact (card_le_card hsub).trans (card_image_le.trans hc7)
      · have hemp : H_single.incEdges (f 0) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e' he'
          rcases UniformHypergraph.mem_incEdges_iff.mp he' with ⟨he'H, hmem⟩
          rcases mem_image.mp he'H with ⟨e, _, rfl⟩
          rcases mem_image.mp hmem with ⟨k, _, hk⟩
          exact hrange ⟨k, hk⟩
        rw [UniformHypergraph.degree_def, hemp, card_empty]
        decide
    omega
  have hc7_emb : c7Minus.Embeds H_single :=
    UniformHypergraph.embeds_iff.mpr ⟨ι, UniformHypergraph.isEmbed_iff.mpr
      ⟨hι_inj, UniformHypergraph.isHom_iff.mpr fun e he ↦ mem_image_of_mem _ he⟩⟩
  have hcopy_eq1 : copyCount c7Minus H_single = 1 := by
    have hge1 : 1 ≤ copyCount c7Minus H_single := copyCount_pos_iff.mpr hc7_emb
    have hle1 : copyCount c7Minus H_single ≤ 1 := by
      classical
      rw [copyCount_def]
      refine card_le_one.mpr ?_
      have hpair_eq : ∀ f : ZMod 7 ↪ ULift.{u} (Fin n), c7Minus.IsHom H_single f →
          (Finset.univ.image ⇑f, c7Minus.edges.image fun e ↦ e.image ⇑f) =
            (Finset.univ.image ι, H_single.edges) := by
        intro f hf_hom
        have hV_sub : Finset.univ.image ⇑f ⊆ Finset.univ.image ι := by
          intro v hv
          rcases mem_image.mp hv with ⟨k, _, rfl⟩
          rcases hc7_cov k with ⟨e, he_c7, hke⟩
          have he_img : e.image f ∈ H_single.edges := hf_hom.image_mem he_c7
          rcases mem_image.mp he_img with ⟨e', _, he'_eq⟩
          have hf_mem : f k ∈ e'.image ι := he'_eq ▸ mem_image_of_mem f hke
          rcases mem_image.mp hf_mem with ⟨k', _, hk'⟩
          exact mem_image.mpr ⟨k', mem_univ _, hk'⟩
        have hV_eq : Finset.univ.image ⇑f = Finset.univ.image ι :=
          eq_of_subset_of_card_le hV_sub (by
            rw [card_image_of_injective _ hι_inj, card_image_of_injective _ f.injective])
        have hE_sub : c7Minus.edges.image (fun e ↦ e.image ⇑f) ⊆ H_single.edges := by
          intro e' he'
          rcases mem_image.mp he' with ⟨e, he_c7, rfl⟩
          exact hf_hom.image_mem he_c7
        have hE_eq : c7Minus.edges.image (fun e ↦ e.image ⇑f) = H_single.edges :=
          eq_of_subset_of_card_le hE_sub (by
            dsimp only [H_single]
            rw [card_image_of_injective _ (Finset.image_injective hι_inj),
              card_image_of_injective _ (Finset.image_injective f.injective)])
        exact Prod.ext hV_eq hE_eq
      intro x hx y hy
      rcases mem_image.mp hx with ⟨f₁, hf₁, rfl⟩
      rcases mem_image.mp hy with ⟨f₂, hf₂, rfl⟩
      rw [hpair_eq f₁ (mem_filter.mp hf₁).2, hpair_eq f₂ (mem_filter.mp hf₂).2]
    exact Nat.le_antisymm hle1 hge1
  have hcopy_ub : (copyCount c7Minus H_single : ℝ) ≤
      c_SR * ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 6 * (n : ℝ) ^ 7 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow4 : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 6 * (n : ℝ) ^ 7 = (n : ℝ) ^ 4 :=
      rpow_neg_half_pow_six_mul_pow_seven hn_pos
    have hc_n : 1 ≤ c_SR * (n : ℝ) := by
      have hceil : 1 / c_SR ≤ (⌈1 / c_SR⌉₊ : ℝ) := Nat.le_ceil _
      have hle_n : (⌈1 / c_SR⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / c_SR⌉₊ ≤ n)
      exact (div_le_iff₀ hc_pos).mp (hceil.trans hle_n) |>.trans_eq (mul_comm _ _)
    have hn_le_n4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have h1 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by decide)
      simpa using h1
    have h1_le : (1 : ℝ) ≤ c_SR * (n : ℝ) ^ 4 :=
      hc_n.trans (mul_le_mul_of_nonneg_left hn_le_n4 hc_pos.le)
    rw [hcopy_eq1, Nat.cast_one, mul_assoc, hpow4]
    exact h1_le
  have hn_card : n₀ ≤ Fintype.card (ULift.{u} (Fin n)) := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using hn_n₀
  obtain ⟨H', hH'_sub, hH'_del, hH'_free⟩ := hrem hn_card H_single hfree_k122 (by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using hcopy_ub)
  have hdel_pos : 0 < #(H_single.edges \ H'.edges) := by
    rw [card_pos]
    by_contra! hemp
    have hsub_back : H_single.edges ⊆ H'.edges := sdiff_eq_empty_iff_subset.mp hemp
    apply hH'_free
    exact UniformHypergraph.embeds_iff.mpr ⟨ι, UniformHypergraph.isEmbed_iff.mpr
      ⟨hι_inj, UniformHypergraph.isHom_iff.mpr fun e he ↦ hsub_back (mem_image_of_mem _ he)⟩⟩
  refine ⟨c_SR, n₀, hc_pos, hn₀, @hrem, n, H_single, H', hn_n₀, hfree_k122, hcopy_eq1,
    hcopy_ub, hH'_sub, hdel_pos, ?_, hH'_free⟩
  simpa only [Fintype.card_ulift, Fintype.card_fin] using hH'_del

private def subgraphMapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : G₁ ≃g G₂) (S : G₁.Subgraph) : S.coe ≃g (S.map iso.toHom).coe where
  toFun v := ⟨iso v.1, ⟨v.1, v.2, rfl⟩⟩
  invFun v := ⟨iso.symm v.1, by
    rcases v.2 with ⟨x, hx, hxq⟩
    have hx' : iso.symm (iso x) = iso.symm v.1 := congrArg iso.symm hxq
    rw [iso.symm_apply_apply] at hx'
    exact hx' ▸ hx⟩
  left_inv v := Subtype.ext (iso.symm_apply_apply v.1)
  right_inv v := Subtype.ext (iso.apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.map_adj, Relation.Map]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rwa [← iso.injective ha, ← iso.injective hb]
    · exact fun huv ↦ ⟨u.1, v.1, huv, rfl, rfl⟩

private lemma copyCount_congr_right {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {H : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : G₁ ≃g G₂) :
    G₁.copyCount H = G₂.copyCount H := by
  classical
  rw [SimpleGraph.copyCount, SimpleGraph.copyCount]
  refine card_bij (fun S _ ↦ S.map iso.toHom) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_)
    (fun T hT ↦ ?_)
  · rcases (mem_filter.mp hS).2 with ⟨e⟩
    exact mem_filter.mpr ⟨mem_univ _, ⟨(subgraphMapIso iso S).comp e⟩⟩
  · refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext x
      constructor <;> intro hx
      · have hmem : iso x ∈ (S₂.map iso.toHom).verts := by
          rw [← hEq]
          exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨x', hx', hx_eq⟩
        rwa [← iso.injective hx_eq]
      · have hmem : iso x ∈ (S₁.map iso.toHom).verts := by
          rw [hEq]
          exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨x', hx', hx_eq⟩
        rwa [← iso.injective hx_eq]
    · ext x y
      constructor <;> intro hxy
      · have hmem : (S₂.map iso.toHom).Adj (iso x) (iso y) := by
          rw [← hEq]
          exact ⟨x, y, hxy, rfl, rfl⟩
        rcases hmem with ⟨a, b, hab, ha, hb⟩
        rwa [← iso.injective ha, ← iso.injective hb]
      · have hmem : (S₁.map iso.toHom).Adj (iso x) (iso y) := by
          rw [hEq]
          exact ⟨x, y, hxy, rfl, rfl⟩
        rcases hmem with ⟨a, b, hab, ha, hb⟩
        rwa [← iso.injective ha, ← iso.injective hb]
  · refine ⟨T.map iso.symm.toHom, ?_, ?_⟩
    · rcases (mem_filter.mp hT).2 with ⟨e⟩
      exact mem_filter.mpr ⟨mem_univ _, ⟨(subgraphMapIso iso.symm T).comp e⟩⟩
    · refine SimpleGraph.Subgraph.ext ?_ ?_
      · ext x
        simp only [SimpleGraph.Subgraph.map_verts, Set.mem_image]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by
            have hx : a = x := (iso.apply_symm_apply a).symm.trans h
            rwa [← hx],
          fun hx ↦ ⟨iso.symm x, ⟨x, hx, rfl⟩, iso.apply_symm_apply x⟩⟩
      · ext x y
        simp only [SimpleGraph.Subgraph.map_adj, Relation.Map]
        exact ⟨fun ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, ha, hb⟩ ↦ by
            have hax : a = x := (iso.apply_symm_apply a).symm.trans ha
            have hby : b = y := (iso.apply_symm_apply b).symm.trans hb
            rwa [← hax, ← hby],
          fun hxy ↦ ⟨iso.symm x, iso.symm y, ⟨x, y, hxy, rfl, rfl⟩,
            iso.apply_symm_apply x, iso.apply_symm_apply y⟩⟩

/-- Joint non-vacuity and non-trivial deletion witness for `c4_free_c5_sparse_removal` at
$\mu = 1 / 2$: embedding a single `cycleGraph 5` into `ULift.{u} (Fin n)` yields a $C_4$-free
graph with `copyCount (cycleGraph 5) = 1 < c * n ^ (5 / 2)` from which applying
`c4_free_c5_sparse_removal` deletes at least one edge. -/
theorem c4_free_c5_sparse_removal_nonvacuous.{u} :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 1 ≤ n₀ ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (SimpleGraph.cycleGraph 4).Free G →
        (G.copyCount (SimpleGraph.cycleGraph 5) : ℝ) <
          c * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), G' ≤ G ∧
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) <
            (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ∧
          (SimpleGraph.cycleGraph 5).Free G') ∧
      ∃ (n : ℕ) (G : SimpleGraph (ULift.{u} (Fin n))) (_ : DecidableRel G.Adj)
        (G' : SimpleGraph (ULift.{u} (Fin n))) (_ : DecidableRel G'.Adj),
        n₀ ≤ n ∧
        (SimpleGraph.cycleGraph 4).Free G ∧
        G.copyCount (SimpleGraph.cycleGraph 5) = 1 ∧
        (G.copyCount (SimpleGraph.cycleGraph 5) : ℝ) <
          c * (n : ℝ) ^ ((5 : ℝ) / 2) ∧
        G' ≤ G ∧
        0 < #(G.edgeFinset \ G'.edgeFinset) ∧
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) <
          (1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
        (SimpleGraph.cycleGraph 5).Free G' := by
  obtain ⟨c, n₀, hc_pos, hn₀, hrem⟩ :=
    c4_free_c5_sparse_removal.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  let n : ℕ := max 5 (max n₀ (⌈1 / c⌉₊ + 1))
  have hn5 : 5 ≤ n := le_max_left _ _
  have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_ceil : ⌈1 / c⌉₊ + 1 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  let G_base := cycleGraph5On n hn5
  let G_single : SimpleGraph (ULift.{u} (Fin n)) := G_base.comap ULift.down
  let instG_single : DecidableRel G_single.Adj :=
    fun x y ↦ inferInstanceAs (Decidable (G_base.Adj x.down y.down))
  let iso : G_single ≃g G_base :=
    SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) G_base
  have hfree_c4 : (SimpleGraph.cycleGraph 4).Free G_single :=
    (SimpleGraph.free_congr_right iso).mpr (cycleGraph_four_free_cycleGraph5On n hn5)
  have hcopy_eq1 : G_single.copyCount (SimpleGraph.cycleGraph 5) = 1 :=
    (copyCount_congr_right iso).trans (copyCount_cycleGraph5On n hn5)
  have hcopy_lt : (G_single.copyCount (SimpleGraph.cycleGraph 5) : ℝ) <
      c * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hceil : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have hlt_n : (⌈1 / c⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / c⌉₊ < n)
    have h1_lt : 1 < c * (n : ℝ) := by
      have := (div_lt_iff₀ hc_pos).mp (hceil.trans_lt hlt_n)
      linarith only [this]
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
      simpa only [Real.rpow_one] using h
    have hmul := mul_le_mul_of_nonneg_left hn_le_rpow hc_pos.le
    rw [hcopy_eq1, Nat.cast_one]
    exact h1_lt.trans_le hmul
  have hn_card : n₀ ≤ Fintype.card (ULift.{u} (Fin n)) := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using hn_n₀
  obtain ⟨G', instG', hG'_le, hG'_del, hG'_free⟩ :=
    @hrem (ULift.{u} (Fin n)) _ _ G_single instG_single hn_card hfree_c4 (by
      simpa only [Fintype.card_ulift, Fintype.card_fin] using hcopy_lt)
  let _ := instG_single
  let _ := instG'
  have hdel_pos : 0 < #(G_single.edgeFinset \ G'.edgeFinset) := by
    rw [card_pos]
    by_contra! hemp
    have hsub : G_single.edgeFinset ⊆ G'.edgeFinset := sdiff_eq_empty_iff_subset.mp hemp
    have hle_G' : G_single ≤ G' := fun u v huv ↦ by
      have hmem : s(u, v) ∈ G_single.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr huv
      exact SimpleGraph.mem_edgeFinset.mp (hsub hmem)
    apply hG'_free
    exact ⟨(SimpleGraph.Copy.ofLE G_single G' hle_G').comp
      (iso.symm.toCopy.comp ⟨⟨Fin.castLE hn5, fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩,
        Fin.castLE_injective hn5⟩)⟩
  refine ⟨c, n₀, hc_pos, hn₀, @hrem, n, G_single, instG_single, G', instG', hn_n₀,
    hfree_c4, hcopy_eq1, hcopy_lt, hG'_le, hdel_pos, ?_, hG'_free⟩
  simpa only [Fintype.card_ulift, Fintype.card_fin] using hG'_del

end NonVacuity

end Papers.arxiv_2608_24740
