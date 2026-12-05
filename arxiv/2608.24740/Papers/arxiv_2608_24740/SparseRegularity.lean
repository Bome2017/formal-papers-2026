module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_24740.Defs
public import Papers.arxiv_2608_24740.SparseRegularityStep1
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_24740.BipartiteRegularity
import Papers.arxiv_2608_24740.SlicingStep
import Papers.arxiv_2608_24740.SparseRegularityIndexIncrement

/-!
# Sparse Hypergraph Regularity Lemma (`arXiv:2608.24740v1`)

This module formalizes Proposition 2.3 (`sparse_hypergraph_regularity`, sparse hypergraph regularity
lemma for $K_{1,2,2}$-free `3`-uniform hypergraphs) from Section 2 and Section 6 of
Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`), building on `SparseRegularityStep1` and
`SparseRegularityIndexIncrement` under standard Lean axioms.

## Main declarations

- **Sparse hypergraph regularity lemma**: `sparse_hypergraph_regularity`.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 551–564, Proposition 2.3 `\label{prop:regularity}`):
  `sparse_hypergraph_regularity`.
- Section 6 (`sparse-removal.tex`, lines 1664–1730, proof of Proposition 2.3 assuming Lemma 6.2):
  `sparse_hypergraph_regularity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Sparse Hypergraph Regularity Lemma (Proposition 2.3) -/

section SparseRegularity

private lemma exists_initial_equitable_partition {V : Type*} [Fintype V]
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) {t ℓ : ℕ} (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ)
    (hN : t * completeSlicingBound ε ℓ ≤ Fintype.card V ∧
      (t : ℝ) ≤ τ * (Fintype.card V : ℝ)) :
    ∃ P : VertexPairPartition V t ℓ, IsEquitablePartition τ ε P := by
  classical
  set n := Fintype.card V
  set m := n / t
  have hm_ge : completeSlicingBound ε ℓ ≤ m :=
    (Nat.le_div_iff_mul_le ht).mpr (by simpa [mul_comm] using hN.1)
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let fIdx : Fin t → Fin m ↪ Fin n := fun i ↦
    ⟨fun j ↦ ⟨i.1 * m + j.1, by
      have h1 : i.1 * m + j.1 < (i.1 + 1) * m := by nlinarith [j.isLt]
      have h2 : (i.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m i.isLt
      exact lt_of_lt_of_le h1 (h2.trans (Nat.mul_div_le n t))⟩, fun j₁ j₂ hEq ↦ by
      ext; have := congrArg Fin.val hEq; dsimp only at this; omega⟩
  let part : Fin t → Finset V := fun i ↦ ((Finset.univ : Finset (Fin m)).map (fIdx i)).map eV
  let V₀ : Finset V := Finset.univ \ (Finset.univ : Finset (Fin t)).biUnion part
  have hpart_disj : Pairwise fun i j : Fin t ↦ Disjoint (part i) (part j) := by
    intro i j hij
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_map.mp hv₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_map.mp hv₂ with ⟨x₂, hx₂, hEq⟩
    rcases mem_map.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases mem_map.mp hx₂ with ⟨j₂, _, rfl⟩
    have hv_eq : i.1 * m + j₁.1 = j.1 * m + j₂.1 := by
      have h1 := congrArg Fin.val (eV.injective hEq)
      dsimp only [fIdx] at h1
      exact h1.symm
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · have : (i.1 + 1) * m ≤ j.1 * m := Nat.mul_le_mul_right m hlt
      nlinarith [j₁.isLt, j₂.isLt]
    · have : (j.1 + 1) * m ≤ i.1 * m := Nat.mul_le_mul_right m hgt
      nlinarith [j₁.isLt, j₂.isLt]
  have hpart_card : ∀ i : Fin t, #(part i) = m := fun i ↦ by
    rw [card_map, card_map, card_univ, Fintype.card_fin]
  have hdisj₀ : ∀ i : Fin t, Disjoint V₀ (part i) := fun i ↦ by
    rw [disjoint_left]; intro v hv0 hvi
    exact (mem_sdiff.mp hv0).2 (mem_biUnion.mpr ⟨i, mem_univ i, hvi⟩)
  have hcovV : ∀ v : V, v ∈ V₀ ∨ ∃ i : Fin t, v ∈ part i := fun v ↦ by
    by_cases h : ∃ i : Fin t, v ∈ part i
    · exact Or.inr h
    · exact Or.inl (mem_sdiff.mpr ⟨mem_univ v, fun hbi ↦ by
        rcases mem_biUnion.mp hbi with ⟨i, _, hi⟩; exact h ⟨i, hi⟩⟩)
  have hV₀_le : (#V₀ : ℝ) ≤ τ * (n : ℝ) := by
    have hcard_union : #((Finset.univ : Finset (Fin t)).biUnion part) = t * m := by
      rw [card_biUnion (fun i _ j _ hij ↦ hpart_disj hij)]
      simp only [hpart_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hV₀_eq : #V₀ = n - t * m := by
      have h1 := card_sdiff_of_subset (subset_univ ((Finset.univ : Finset (Fin t)).biUnion part))
      rwa [card_univ, hcard_union] at h1
    have hlt_t : n - t * m < t := by
      have heq := Nat.div_add_mod n t; have hmod := Nat.mod_lt n ht; dsimp only [m]; omega
    exact (Nat.cast_le.mpr (hV₀_eq ▸ hlt_t.le)).trans hN.2
  choose S hS_le hS_disj hS_cov hS_reg using fun i j (hlt : i < j) ↦
    complete_bipartite_slicing hε hℓ hm_ge (hpart_disj hlt.ne) (hpart_card i) (hpart_card j)
  let P : VertexPairPartition V t ℓ :=
    { V₀ := V₀, part := part, pairGraph := fun i j α ↦
        if hlt : i < j then S i j hlt α else if hgt : j < i then S j i hgt α else ⊥ }
  have hP_lt : ∀ {i j : Fin t} (hlt : i < j) (α : Fin ℓ), P.pairGraph i j α = S i j hlt α :=
    fun hlt α ↦ by simp only [P, hlt, ↓reduceDIte]
  have hP_sym : ∀ (i j : Fin t) (α : Fin ℓ), P.pairGraph i j α = P.pairGraph j i α := by
    intro i j α; rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hn : ¬ j < i := asymm hlt; simp only [P, hlt, hn, ↓reduceDIte]
    · rfl
    · have hn : ¬ i < j := asymm hgt; simp only [P, hgt, hn, ↓reduceDIte]
  have hP_pair : IsPairPartition τ P := by
    refine isPairPartition_iff.mpr ⟨hτ, ht, hℓ, hdisj₀, hpart_disj, hcovV, hV₀_le,
      fun i j ↦ (hpart_card i).trans (hpart_card j).symm, hP_sym, ?_, ?_, ?_⟩
    · intro i j hne α u v hadj; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hP_lt hlt α] at hadj; exact (bipartiteCrossGraph_adj.mp (hS_le i j hlt α hadj)).2
      · rw [hP_sym i j α, hP_lt hgt α] at hadj
        exact (bipartiteCrossGraph_adj.mp (hS_le j i hgt α hadj)).2.symm
    · intro i j hne α₁ α₂ hα; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hP_lt hlt α₁, hP_lt hlt α₂]; exact hS_disj i j hlt hα
      · rw [hP_sym i j α₁, hP_sym i j α₂, hP_lt hgt α₁, hP_lt hgt α₂]; exact hS_disj j i hgt hα
    · intro i j hne x hx y hy; rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨α, hα⟩ := hS_cov i j hlt x hx y hy; exact ⟨α, by rwa [hP_lt hlt α]⟩
      · obtain ⟨α, hα⟩ := hS_cov j i hgt y hy x hx
        exact ⟨α, by rw [hP_sym i j α, hP_lt hgt α]; exact hα.symm⟩
  refine ⟨P, isEquitablePartition_iff.mpr ⟨hP_pair, hε, fun i j hne α ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hP_lt hlt α]; exact hS_reg i j hlt α
  · rw [hP_sym i j α, hP_lt hgt α]; exact (hS_reg j i hgt α).symm

private lemma regularityTreeBounds_exists (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (ε : ℕ → ℝ) (hε : ∀ x : ℕ, 1 ≤ x → 0 < ε x ∧ ε x ≤ (8 * (x : ℝ) ^ 2)⁻¹)
    (τ_max : ℝ) (hτ_max : τ_max ≤ 1 / 4) :
    ∀ (rem t ℓ : ℕ) (τ_curr : ℝ),
      1 ≤ t → 2 ≤ ℓ → 0 < τ_curr → τ_curr + δ * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ τ_max →
      ∃ T L N : ℕ, t ≤ T ∧ ℓ ≤ L ∧ 1 ≤ N ∧
        (∀ (k : ℕ) (n : ℕ),
          k ≤ rem → N ≤ n →
          let p : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 2)
          let D : ℝ := 48 / δ ^ 2
          ∀ (H : UniformHypergraph 3 (Fin n)),
            ¬ k122.Embeds H →
            (#H.edges : ℝ) ≤ p * (n : ℝ) ^ 3 →
            ∀ (P : VertexPairPartition (Fin n) t ℓ),
              IsEquitablePartition τ_curr (ε ℓ) P →
              ∃ (t' ℓ' : ℕ) (τ' : ℝ) (P' : VertexPairPartition (Fin n) t' ℓ'),
                t ≤ t' ∧ t' ≤ T ∧ ℓ ≤ ℓ' ∧ ℓ' ≤ L ∧
                τ_curr ≤ τ' ∧ τ' + δ * (2 : ℝ) ^ (1 - (ℓ' : ℤ)) ≤ τ_max ∧
                IsEquitablePartition τ' (ε ℓ') P' ∧
                ((#(irregularTriads H P' δ p) : ℝ) ≤ δ * (ℓ' : ℝ) ^ 2 * (t' : ℝ) ^ 3 ∨
                  partitionIndex D p H P +
                      (k : ℝ) * (δ ^ 4 / 48 - 20 * D / Real.sqrt (ℓ : ℝ)) ≤
                    partitionIndex D p H P')) := by
  intro rem
  induction rem with
  | zero =>
    intro t ℓ τ_curr _ _ _ hτ_inv
    exact ⟨t, ℓ, 1, le_rfl, le_rfl, le_rfl, fun k n hk _ H _ _ P hP ↦
      ⟨t, ℓ, τ_curr, P, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, hτ_inv, hP,
        Or.inr (by simp [Nat.eq_zero_of_le_zero hk])⟩⟩
  | succ rem ih =>
    intro t ℓ τ_curr ht hℓ2 hτ_pos hτ_inv
    have hℓ1 : 1 ≤ ℓ := by omega
    have h_pow_inv : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have h_pow_lt : δ / (2 : ℝ) ^ ℓ ≤ δ * (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by
      rw [div_eq_mul_inv, ← h_pow_inv]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hδ0.le
    have hτδ : τ_curr + δ / (2 : ℝ) ^ ℓ ≤ 1 / 4 := by linarith
    obtain ⟨T_node, L_node, N_node, _, _, hN_pos, hstep⟩ :=
      index_increment hτ_pos hδ0 hδ1 ε hε ht hℓ1 hτδ
    let τ_next : ℝ := τ_curr + δ / (2 : ℝ) ^ ℓ
    have hτ_next_pos : 0 < τ_next := by dsimp [τ_next]; positivity
    have h_inv_of : ∀ (ℓ₁ : ℕ), ℓ < ℓ₁ → τ_next + δ * (2 : ℝ) ^ (1 - (ℓ₁ : ℤ)) ≤ τ_max := by
      intro ℓ₁ hℓ_lt
      have hle_exp : (2 : ℝ) ^ (1 - (ℓ₁ : ℤ)) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hhalf : (2 : ℝ) ^ (-(ℓ : ℤ)) + (2 : ℝ) ^ (-(ℓ : ℤ)) =
          (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by
        rw [show (1 - (ℓ : ℤ)) = 1 + (-(ℓ : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
        ring
      have h1 : δ * (2 : ℝ) ^ (1 - (ℓ₁ : ℤ)) ≤ δ * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
        mul_le_mul_of_nonneg_left hle_exp hδ0.le
      have h2 : δ * (2 : ℝ) ^ (-(ℓ : ℤ)) + δ * (2 : ℝ) ^ (-(ℓ : ℤ)) =
          δ * (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by
        rw [← mul_add, hhalf]
      dsimp only [τ_next]
      rw [div_eq_mul_inv, ← h_pow_inv]
      linarith
    let box := Finset.Icc t T_node ×ˢ Finset.Ioc ℓ L_node
    have hch : ∀ x ∈ box, ∃ T' L' N' : ℕ, x.1 ≤ T' ∧ x.2 ≤ L' ∧ 1 ≤ N' ∧
        (∀ (k n : ℕ),
          k ≤ rem → N' ≤ n →
          let p : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 2)
          let D : ℝ := 48 / δ ^ 2
          ∀ (H : UniformHypergraph 3 (Fin n)),
            ¬ k122.Embeds H →
            (#H.edges : ℝ) ≤ p * (n : ℝ) ^ 3 →
            ∀ (P : VertexPairPartition (Fin n) x.1 x.2),
              IsEquitablePartition τ_next (ε x.2) P →
              ∃ (t' ℓ' : ℕ) (τ' : ℝ) (P' : VertexPairPartition (Fin n) t' ℓ'),
                x.1 ≤ t' ∧ t' ≤ T' ∧ x.2 ≤ ℓ' ∧ ℓ' ≤ L' ∧
                τ_next ≤ τ' ∧ τ' + δ * (2 : ℝ) ^ (1 - (ℓ' : ℤ)) ≤ τ_max ∧
                IsEquitablePartition τ' (ε ℓ') P' ∧
                ((#(irregularTriads H P' δ p) : ℝ) ≤ δ * (ℓ' : ℝ) ^ 2 * (t' : ℝ) ^ 3 ∨
                  partitionIndex D p H P +
                      (k : ℝ) * (δ ^ 4 / 48 - 20 * D / Real.sqrt (x.2 : ℝ)) ≤
                    partitionIndex D p H P')) := by
      intro x hx
      have hmem := mem_product.mp hx
      exact ih x.1 x.2 τ_next (ht.trans (mem_Icc.mp hmem.1).1)
        (by have := (mem_Ioc.mp hmem.2).1; omega) hτ_next_pos (h_inv_of x.2 (mem_Ioc.mp hmem.2).1)
    choose! Tc Lc Nc hTc_lo hLc_lo hNc_pos hch_prop using hch
    let T := max (max t T_node) (box.sup Tc)
    let L := max (max ℓ L_node) (box.sup Lc)
    let N := max N_node (box.sup Nc)
    refine ⟨T, L, N, (le_max_left t T_node).trans (le_max_left _ _),
      (le_max_left ℓ L_node).trans (le_max_left _ _), hN_pos.trans (le_max_left _ _), ?_⟩
    intro k n hk hN p D H hfree hedges P hP
    cases k with
    | zero =>
      exact ⟨t, ℓ, τ_curr, P, le_rfl, (le_max_left t T_node).trans (le_max_left _ _),
        le_rfl, (le_max_left ℓ L_node).trans (le_max_left _ _), le_rfl, hτ_inv, hP,
        Or.inr (by simp)⟩
    | succ k' =>
      have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
      by_cases hirreg : (#(irregularTriads H P δ p) : ℝ) ≤ δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3
      · exact ⟨t, ℓ, τ_curr, P, le_rfl, (le_max_left t T_node).trans (le_max_left _ _),
          le_rfl, (le_max_left ℓ L_node).trans (le_max_left _ _), le_rfl, hτ_inv, hP,
          Or.inl hirreg⟩
      · have hirreg_ge : δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (#(irregularTriads H P δ p) : ℝ) :=
          le_of_not_ge hirreg
        have hN_node : N_node ≤ Fintype.card (Fin n) := by
          rw [hcard_n]; exact (le_max_left _ _).trans hN
        have hirreg' : δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤
            (#(irregularTriads H P δ
              ((Fintype.card (Fin n) : ℝ) ^ (-(1 : ℝ) / 2))) : ℝ) := by
          simpa only [hcard_n] using hirreg_ge
        obtain ⟨t₁, ℓ₁, P₁, ht₁_lo, ht₁_hi, hℓ₁_lo, hℓ₁_hi, hP₁_eq, hP₁_ind⟩ :=
          hstep hN_node H hfree hP hirreg'
        have hx_mem : (t₁, ℓ₁) ∈ box :=
          mem_product.mpr ⟨mem_Icc.mpr ⟨ht₁_lo, ht₁_hi⟩, mem_Ioc.mpr ⟨hℓ₁_lo, hℓ₁_hi⟩⟩
        have hchN : Nc (t₁, ℓ₁) ≤ n := ((le_sup (f := Nc) hx_mem).trans (le_max_right _ _)).trans hN
        have hchT : Tc (t₁, ℓ₁) ≤ T := (le_sup (f := Tc) hx_mem).trans (le_max_right _ _)
        have hchL : Lc (t₁, ℓ₁) ≤ L := (le_sup (f := Lc) hx_mem).trans (le_max_right _ _)
        obtain ⟨t', ℓ', τ', P', ht'_lo, ht'_hi, hℓ'_lo, hℓ'_hi, hτ'_lo, hτ'_inv, hP', hres⟩ :=
          hch_prop (t₁, ℓ₁) hx_mem k' n (Nat.le_of_succ_le_succ hk) hchN H hfree hedges P₁ hP₁_eq
        refine ⟨t', ℓ', τ', P', ht₁_lo.trans ht'_lo, ht'_hi.trans hchT,
          hℓ₁_lo.le.trans hℓ'_lo, hℓ'_hi.trans hchL,
          le_trans (le_add_of_nonneg_right (by positivity)) hτ'_lo, hτ'_inv, hP', ?_⟩
        rcases hres with hterm | hind
        · exact Or.inl hterm
        · refine Or.inr ?_
          have hsqrt_le_1 : Real.sqrt (ℓ : ℝ) ≤
              Real.sqrt ((ℓ * 2 ^ (2 * t * ℓ) : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
          have hsqrt_le_2 : Real.sqrt (ℓ : ℝ) ≤ Real.sqrt (ℓ₁ : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr hℓ₁_lo.le)
          have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ1)
          have hinv_1 : 20 * D / Real.sqrt ((ℓ * 2 ^ (2 * t * ℓ) : ℕ) : ℝ) ≤
              20 * D / Real.sqrt (ℓ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_1
          have hinv_2 : 20 * D / Real.sqrt (ℓ₁ : ℝ) ≤ 20 * D / Real.sqrt (ℓ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_2
          have hmul_k : (k' : ℝ) * (δ ^ 4 / 48 - 20 * D / Real.sqrt (ℓ : ℝ)) ≤
              (k' : ℝ) * (δ ^ 4 / 48 - 20 * D / Real.sqrt (ℓ₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          simp only [hcard_n] at hP₁_ind
          dsimp only [p, D] at hP₁_ind hind ⊢
          linarith

private noncomputable def mapTriad {V W : Type*} (e : V ≃ W) (P_tr : TriadGraph V) :
    TriadGraph W :=
  ⟨P_tr.X.map e.toEmbedding, P_tr.Y.map e.toEmbedding, P_tr.Z.map e.toEmbedding,
    P_tr.leftGraph.comap e.symm, P_tr.rightGraph.comap e.symm⟩

private noncomputable def mapPartition {V W : Type*} {t ℓ : ℕ}
    (e : V ≃ W) (P : VertexPairPartition V t ℓ) : VertexPairPartition W t ℓ where
  V₀ := P.V₀.map e.toEmbedding
  part i := (P.part i).map e.toEmbedding
  pairGraph i j α := (P.pairGraph i j α).comap e.symm

private lemma map_bipEdgeCount {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (A B : Finset V) :
    bipEdgeCount (G.comap e.symm) (A.map e.toEmbedding) (B.map e.toEmbedding) =
      bipEdgeCount G A B := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def]
  refine card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨w₁, w₂⟩ hp
    rcases mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases mem_product.mp hprod with ⟨hw1, hw2⟩
    rcases mem_map.mp hw1 with ⟨x, hx, rfl⟩
    rcases mem_map.mp hw2 with ⟨y, hy, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨by simpa using hx, by simpa using hy⟩,
      by simpa using hadj⟩
  · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (e.symm.injective h1) (e.symm.injective h2)
  · rintro ⟨x, y⟩ hp
    rcases mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases mem_product.mp hprod with ⟨hx, hy⟩
    exact ⟨(e x, e y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_map_of_mem _ hx,
      mem_map_of_mem _ hy⟩, by simpa using hadj⟩,
      Prod.ext (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

private lemma isBipartiteRegular_comap {V W : Type*} (e : V ≃ W) {G : SimpleGraph V}
    {X Y : Finset V} {ε d : ℝ} (h : IsBipartiteRegular G X Y ε d) :
    IsBipartiteRegular (G.comap e.symm) (X.map e.toEmbedding) (Y.map e.toEmbedding) ε d := by
  rw [isBipartiteRegular_iff] at h ⊢
  intro X' hX' Y' hY'
  let X₀ := X'.map e.symm.toEmbedding
  let Y₀ := Y'.map e.symm.toEmbedding
  have hX₀ : X₀ ⊆ X := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨w, hw, rfl⟩
    rcases mem_map.mp (hX' hw) with ⟨x, hx, hEq⟩
    exact (e.symm_apply_apply x ▸ (congrArg e.symm hEq).symm) ▸ hx
  have hY₀ : Y₀ ⊆ Y := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨w, hw, rfl⟩
    rcases mem_map.mp (hY' hw) with ⟨y, hy, hEq⟩
    exact (e.symm_apply_apply y ▸ (congrArg e.symm hEq).symm) ▸ hy
  have hX'eq : X₀.map e.toEmbedding = X' := by
    ext w; simp only [X₀, mem_map, Equiv.toEmbedding_apply]; constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
    · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  have hY'eq : Y₀.map e.toEmbedding = Y' := by
    ext w; simp only [Y₀, mem_map, Equiv.toEmbedding_apply]; constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
    · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  rw [← hX'eq, ← hY'eq, map_bipEdgeCount, card_map, card_map]
  simpa only [← hX'eq, ← hY'eq, card_map] using h X₀ hX₀ Y₀ hY₀

private lemma isEquitablePartition_mapPartition {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {t ℓ : ℕ} {τ ε : ℝ} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P) :
    IsEquitablePartition τ ε (mapPartition e P) := by
  rcases isEquitablePartition_iff.mp hP with ⟨hp, hε, hreg⟩
  rcases isPairPartition_iff.mp hp with
    ⟨hτ, ht, hℓ, hdisj₀, hdisj, hcov, hV₀, hcard, hsym, hcross, hpdisj, hpcov⟩
  have hcard_eq : Fintype.card V = Fintype.card W := Fintype.card_congr e
  refine isEquitablePartition_iff.mpr ⟨isPairPartition_iff.mpr ⟨hτ, ht, hℓ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hε, fun i j hij α ↦ isBipartiteRegular_comap e (hreg i j hij α)⟩
  · intro i; exact Finset.disjoint_map e.toEmbedding |>.mpr (hdisj₀ i)
  · intro i j hij; exact Finset.disjoint_map e.toEmbedding |>.mpr (hdisj hij)
  · intro w; rcases hcov (e.symm w) with hw0 | ⟨i, hwi⟩
    · exact Or.inl (mem_map.mpr ⟨e.symm w, hw0, e.apply_symm_apply w⟩)
    · exact Or.inr ⟨i, mem_map.mpr ⟨e.symm w, hwi, e.apply_symm_apply w⟩⟩
  · simp only [mapPartition, card_map, ← hcard_eq]; exact hV₀
  · intro i j; simp only [mapPartition, card_map]; exact hcard i j
  · intro i j α; simp only [mapPartition, hsym i j α]
  · intro i j hij α w₁ w₂ hadj
    rcases hcross i j hij α (e.symm w₁) (e.symm w₂) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mem_map.mpr ⟨_, h1, e.apply_symm_apply w₁⟩,
        mem_map.mpr ⟨_, h2, e.apply_symm_apply w₂⟩⟩
    · exact Or.inr ⟨mem_map.mpr ⟨_, h1, e.apply_symm_apply w₁⟩,
        mem_map.mpr ⟨_, h2, e.apply_symm_apply w₂⟩⟩
  · intro i j hij α β hne; rw [SimpleGraph.disjoint_left]; intro w₁ w₂ h1 h2
    exact (hpdisj i j hij hne).le_bot ⟨h1, h2⟩
  · intro i j hij w₁ hw₁ w₂ hw₂
    rcases mem_map.mp hw₁ with ⟨x, hx, rfl⟩; rcases mem_map.mp hw₂ with ⟨y, hy, rfl⟩
    obtain ⟨α, hα⟩ := hpcov i j hij x hx y hy
    exact ⟨α, by simpa [mapPartition] using hα⟩

private lemma triadDensity_mapTriad {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (H : UniformHypergraph 3 V) (P_tr : TriadGraph V) :
    #(triadPaths (mapTriad e P_tr)) = #(triadPaths P_tr) ∧
      triadDensity (H.mapEquiv e) (mapTriad e P_tr) = triadDensity H P_tr := by
  have hpaths : #(triadPaths (mapTriad e P_tr)) = #(triadPaths P_tr) := by
    refine card_bij (fun tr _ ↦ (e.symm tr.1, e.symm tr.2.1, e.symm tr.2.2)) ?_ ?_ ?_
    · rintro ⟨w₁, w₂, w₃⟩ htr
      rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, hL, hR⟩
      rcases mem_map.mp hx with ⟨x, hx', rfl⟩; rcases mem_map.mp hy with ⟨y, hy', rfl⟩
      rcases mem_map.mp hz with ⟨z, hz', rfl⟩
      exact mem_triadPaths_iff.mpr ⟨by simpa using hx', by simpa using hy', by simpa using hz',
        by simpa [mapTriad] using hL, by simpa [mapTriad] using hR⟩
    · rintro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact Prod.ext (e.symm.injective h1) (Prod.ext (e.symm.injective h2) (e.symm.injective h3))
    · rintro ⟨x, y, z⟩ htr
      rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, hL, hR⟩
      refine ⟨(e x, e y, e z), mem_triadPaths_iff.mpr ⟨mem_map_of_mem _ hx,
        mem_map_of_mem _ hy, mem_map_of_mem _ hz, by simpa [mapTriad] using hL,
        by simpa [mapTriad] using hR⟩,
        Prod.ext (e.symm_apply_apply x)
          (Prod.ext (e.symm_apply_apply y) (e.symm_apply_apply z))⟩
  have hedges :
      supportedEdgeCount (H.mapEquiv e) (mapTriad e P_tr) = supportedEdgeCount H P_tr := by
    rw [supportedEdgeCount_def, supportedEdgeCount_def]
    refine card_bij (fun f _ ↦ f.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro f hf
      rcases mem_supportedEdges_iff.mp hf with ⟨hfH, w₁, w₂, w₃, htr, hset⟩
      rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, hL, hR⟩
      rcases mem_map.mp hx with ⟨x, hx', hx_eq⟩; rcases mem_map.mp hy with ⟨y, hy', hy_eq⟩
      rcases mem_map.mp hz with ⟨z, hz', hz_eq⟩
      have hx_s : e.symm w₁ = x := e.injective (by simpa using hx_eq.symm)
      have hy_s : e.symm w₂ = y := e.injective (by simpa using hy_eq.symm)
      have hz_s : e.symm w₃ = z := e.injective (by simpa using hz_eq.symm)
      refine mem_supportedEdges_iff.mpr
        ⟨TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff.mp hfH,
        e.symm w₁, e.symm w₂, e.symm w₃,
        mem_triadPaths_iff.mpr ⟨hx_s ▸ hx', hy_s ▸ hy', hz_s ▸ hz', hL, hR⟩, ?_⟩
      rw [← hset, map_insert, map_insert, map_singleton]; rfl
    · intro f₁ _ f₂ _ hEq; exact Finset.map_injective e.symm.toEmbedding hEq
    · intro E hE
      rcases mem_supportedEdges_iff.mp hE with ⟨hEH, x, y, z, htr, hset⟩
      rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, hL, hR⟩
      refine ⟨E.map e.toEmbedding, mem_supportedEdges_iff.mpr
        ⟨TauCeti.UniformHypergraph.map_mem_mapEquiv_edges_iff.mpr hEH, e x, e y, e z,
        mem_triadPaths_iff.mpr ⟨mem_map_of_mem _ hx, mem_map_of_mem _ hy, mem_map_of_mem _ hz,
          by simpa [mapTriad] using hL, by simpa [mapTriad] using hR⟩, ?_⟩, ?_⟩
      · rw [← hset, map_insert, map_insert, map_singleton]; rfl
      · ext v; simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩; rw [← hwv, ← huw, e.symm_apply_apply]; exact hu
        · intro hv; exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
  exact ⟨hpaths, by rw [triadDensity_def, triadDensity_def, hedges, hpaths]⟩

private lemma isTriadSelfRegular_mapTriad_imp {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (H : UniformHypergraph 3 V) (P_tr : TriadGraph V) (δ p : ℝ)
    (h : IsTriadSelfRegular H δ p P_tr) :
    IsTriadSelfRegular (H.mapEquiv e) δ p (mapTriad e P_tr) := by
  have hm := triadDensity_mapTriad e H P_tr
  rw [isTriadSelfRegular_iff, isTriadRegular_iff] at h ⊢
  intro Q' hsub hpaths
  rcases TriadGraph.isSubtriad_iff.mp hsub with ⟨hX, hY, hZ, hL, hR⟩
  let Q := mapTriad e.symm Q'
  have hQsub : Q.IsSubtriad P_tr := by
    refine TriadGraph.isSubtriad_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext v; simp only [Q, mapTriad, hX, mem_map, Equiv.coe_toEmbedding]; constructor
      · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩; rw [← hwv, ← huw, e.symm_apply_apply]; exact hu
      · intro hv; exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
    · ext v; simp only [Q, mapTriad, hY, mem_map, Equiv.coe_toEmbedding]; constructor
      · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩; rw [← hwv, ← huw, e.symm_apply_apply]; exact hu
      · intro hv; exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
    · ext v; simp only [Q, mapTriad, hZ, mem_map, Equiv.coe_toEmbedding]; constructor
      · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩; rw [← hwv, ← huw, e.symm_apply_apply]; exact hu
      · intro hv; exact ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩
    · intro u hu v hv hadj
      have h' : (mapTriad e P_tr).leftGraph.Adj (e u) (e v) :=
        hL (e u) (mem_map_of_mem _ hu) (e v) (mem_map_of_mem _ hv)
          (by simpa [Q, mapTriad] using hadj)
      simpa [mapTriad] using h'
    · intro u hu v hv hadj
      have h' : (mapTriad e P_tr).rightGraph.Adj (e u) (e v) :=
        hR (e u) (mem_map_of_mem _ hu) (e v) (mem_map_of_mem _ hv)
          (by simpa [Q, mapTriad] using hadj)
      simpa [mapTriad] using h'
  have hQm := triadDensity_mapTriad e.symm (H.mapEquiv e) Q'
  have hH_back : (H.mapEquiv e).mapEquiv e.symm = H := by
    rw [TauCeti.UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm,
      TauCeti.UniformHypergraph.mapEquiv_id]
  rw [hH_back] at hQm
  have hres := h Q hQsub (by
    have h1 : #(triadPaths P_tr) = #(triadPaths (mapTriad e P_tr)) := hm.1.symm
    have h2 : #(triadPaths Q') = #(triadPaths Q) := hQm.1.symm
    rwa [h1, ← h2])
  simpa only [Q, hQm.2, hm.2] using hres

private lemma isTriadSelfRegular_mapTriad_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (H : UniformHypergraph 3 V) (P_tr : TriadGraph V) (δ p : ℝ) :
    IsTriadSelfRegular (H.mapEquiv e) δ p (mapTriad e P_tr) ↔
      IsTriadSelfRegular H δ p P_tr := by
  refine ⟨fun h ↦ ?_, isTriadSelfRegular_mapTriad_imp e H P_tr δ p⟩
  have h' := isTriadSelfRegular_mapTriad_imp e.symm (H.mapEquiv e) (mapTriad e P_tr) δ p h
  have hH_back : (H.mapEquiv e).mapEquiv e.symm = H := by
    rw [TauCeti.UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm,
      TauCeti.UniformHypergraph.mapEquiv_id]
  have hP_back : mapTriad e.symm (mapTriad e P_tr) = P_tr := by
    have hX : (P_tr.X.map e.toEmbedding).map e.symm.toEmbedding = P_tr.X := by
      ext v; simp
    have hY : (P_tr.Y.map e.toEmbedding).map e.symm.toEmbedding = P_tr.Y := by
      ext v; simp
    have hZ : (P_tr.Z.map e.toEmbedding).map e.symm.toEmbedding = P_tr.Z := by
      ext v; simp
    have hL : (P_tr.leftGraph.comap e.symm).comap e = P_tr.leftGraph := by
      ext u v; simp
    have hR : (P_tr.rightGraph.comap e.symm).comap e = P_tr.rightGraph := by
      ext u v; simp
    change ⟨(P_tr.X.map e.toEmbedding).map e.symm.toEmbedding,
      (P_tr.Y.map e.toEmbedding).map e.symm.toEmbedding,
      (P_tr.Z.map e.toEmbedding).map e.symm.toEmbedding,
      (P_tr.leftGraph.comap e.symm).comap e.symm.symm,
      (P_tr.rightGraph.comap e.symm).comap e.symm.symm⟩ = P_tr
    simp [hX, hY, hZ]
  rwa [hH_back, hP_back] at h'

private lemma mapPartition_triadOf {V W : Type*} {t ℓ : ℕ} (e : V ≃ W)
    (P : VertexPairPartition V t ℓ) (i j k : Fin t) (α β : Fin ℓ) :
    (mapPartition e P).triadOf i j k α β = mapTriad e (P.triadOf i j k α β) := by
  rw [VertexPairPartition.triadOf_def, VertexPairPartition.triadOf_def]; rfl

/-- Proposition 2.3 (`\label{prop:regularity}`, sparse hypergraph regularity lemma): for all
`τ, δ > 0`, `ε : ℕ → (0, 1]`, and `1 ≤ t₀, ℓ₀`, there exist positive integers `T₀, L₀, n₀` such
that every `K_{1,2,2}`-free `3`-uniform hypergraph `H` on `n ≥ n₀` vertices with at most `p * n ^ 3`
hyperedges (`p = n ^ (-1 / 2)`) admits for some `t ∈ [t₀, T₀]` and `ℓ ∈ [ℓ₀, L₀]` a
`(τ, t, ℓ, ε ℓ)`-equitable partition `P` with at most `δ * ℓ ^ 2 * t ^ 3` irregular triads. -/
theorem sparse_hypergraph_regularity {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ x : ℕ, 1 ≤ x → 0 < ε x ∧ ε x ≤ 1)
    {t₀ ℓ₀ : ℕ} (ht₀ : 1 ≤ t₀) (hℓ₀ : 1 ≤ ℓ₀) :
    ∃ T₀ L₀ n₀ : ℕ, 1 ≤ T₀ ∧ 1 ≤ L₀ ∧ 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V],
        n₀ ≤ Fintype.card V →
        let p : ℝ := (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)
        ∀ (H : UniformHypergraph 3 V),
          ¬ k122.Embeds H →
          (#H.edges : ℝ) ≤ p * (Fintype.card V : ℝ) ^ 3 →
          ∃ (t ℓ : ℕ) (P : VertexPairPartition V t ℓ),
            t₀ ≤ t ∧ t ≤ T₀ ∧ ℓ₀ ≤ ℓ ∧ ℓ ≤ L₀ ∧
            IsEquitablePartition τ (ε ℓ) P ∧
            (#(irregularTriads H P δ p) : ℝ) ≤ δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
  classical
  let τ' : ℝ := min τ (1 / 4)
  let δ' : ℝ := min δ (min (τ' / 2) (1 / 4))
  let ε' : ℕ → ℝ := fun x ↦ min (ε x) (8 * (x : ℝ) ^ 2)⁻¹
  have hτ'0 : 0 < τ' := lt_min hτ (by norm_num)
  have hτ'1 : τ' ≤ 1 / 4 := min_le_right _ _
  have hδ'0 : 0 < δ' := lt_min hδ (lt_min (by linarith) (by norm_num))
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_τ' : δ' ≤ τ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'1 : δ' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hε' : ∀ x : ℕ, 1 ≤ x → 0 < ε' x ∧ ε' x ≤ (8 * (x : ℝ) ^ 2)⁻¹ := fun x hx ↦
    ⟨lt_min (hε x hx).1 (by positivity), min_le_right _ _⟩
  let D' : ℝ := 48 / δ' ^ 2
  have hD'0 : 0 ≤ D' := by positivity
  let M_ℓ : ℕ := ⌈(20 * D' / (δ' ^ 4 / 96)) ^ 2⌉₊
  let ℓ₀' : ℕ := max (max 2 ℓ₀) M_ℓ
  have hℓ₀'_2 : 2 ≤ ℓ₀' := (le_max_left 2 ℓ₀).trans (le_max_left _ _)
  have hℓ₀'_ℓ₀ : ℓ₀ ≤ ℓ₀' := (le_max_right 2 ℓ₀).trans (le_max_left _ _)
  have hℓ₀'_1 : 1 ≤ ℓ₀' := hℓ₀.trans hℓ₀'_ℓ₀
  have hℓ₀'_M : M_ℓ ≤ ℓ₀' := le_max_right _ _
  have hgap : 20 * D' / Real.sqrt (ℓ₀' : ℝ) ≤ δ' ^ 4 / 96 := by
    have hM_le : (20 * D' / (δ' ^ 4 / 96)) ^ 2 ≤ (ℓ₀' : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hℓ₀'_M)
    have hsq : 20 * D' / (δ' ^ 4 / 96) ≤ Real.sqrt (ℓ₀' : ℝ) := by
      have hnn : 0 ≤ 20 * D' / (δ' ^ 4 / 96) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hM_le
    have hsqrt_pos : 0 < Real.sqrt (ℓ₀' : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ₀'_1)
    rw [div_le_iff₀ hsqrt_pos]
    rw [div_le_iff₀ (by positivity)] at hsq
    linarith
  have hstep_lb : δ' ^ 4 / 96 ≤ δ' ^ 4 / 48 - 20 * D' / Real.sqrt (ℓ₀' : ℝ) := by
    dsimp only [D'] at hgap ⊢; linarith
  let K : ℕ := ⌈4 * D' / (δ' ^ 4 / 96)⌉₊ + 1
  have hK_gt : 4 * D' < (K : ℝ) * (δ' ^ 4 / 96) := by
    have hceil : 4 * D' / (δ' ^ 4 / 96) ≤ (⌈4 * D' / (δ' ^ 4 / 96)⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : 4 * D' / (δ' ^ 4 / 96) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
    exact (div_lt_iff₀ (by positivity)).mp hlt
  have hτ_init_pos : 0 < τ' / 2 := by positivity
  have hτ_init_inv : τ' / 2 + δ' * (2 : ℝ) ^ (1 - (ℓ₀' : ℤ)) ≤ τ' := by
    have h2_le : (2 : ℝ) ^ (1 - (ℓ₀' : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hhalf : (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) := by norm_num
    have hmul : δ' * (2 : ℝ) ^ (1 - (ℓ₀' : ℤ)) ≤ δ' * (1 / 2) := by
      rw [← hhalf]; exact mul_le_mul_of_nonneg_left h2_le hδ'0.le
    linarith
  obtain ⟨T_tr, L_tr, N_tr, ht₀_T, hℓ₀_L, hN_tr_pos, htree⟩ :=
    regularityTreeBounds_exists δ' hδ'0 hδ'1 ε' hε' τ' hτ'1 K t₀ ℓ₀' (τ' / 2)
      ht₀ hℓ₀'_2 hτ_init_pos hτ_init_inv
  let n_init1 : ℕ := t₀ * completeSlicingBound (ε' ℓ₀') ℓ₀'
  let n_init2 : ℕ := ⌈(t₀ : ℝ) / (τ' / 2)⌉₊
  let n₀ : ℕ := max N_tr (max n_init1 n_init2)
  refine ⟨T_tr, L_tr, n₀, ht₀.trans ht₀_T, hℓ₀'_1.trans hℓ₀_L,
    hN_tr_pos.trans (le_max_left _ _), ?_⟩
  intro V _ _ hn p H hfree hedges
  set n := Fintype.card V
  have hn_tree : N_tr ≤ n := (le_max_left _ _).trans hn
  have hn_init1 : t₀ * completeSlicingBound (ε' ℓ₀') ℓ₀' ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact ((le_max_left n_init1 n_init2).trans (le_max_right _ _)).trans hn
  have hn_init2 : (t₀ : ℝ) ≤ (τ' / 2) * (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    have hceil : (t₀ : ℝ) / (τ' / 2) ≤ (n_init2 : ℝ) := Nat.le_ceil _
    have hn2_le : (n_init2 : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (((le_max_right n_init1 n_init2).trans (le_max_right _ _)).trans hn)
    rw [mul_comm]
    exact (div_le_iff₀ hτ_init_pos).mp (hceil.trans hn2_le)
  let e : V ≃ Fin n := Fintype.equivFin V
  let H_fin := H.mapEquiv e
  have hfree_fin : ¬ k122.Embeds H_fin := by
    intro hEmb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hEmb with ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
    refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨e.symm ∘ f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨e.symm.injective.comp hf_inj, TauCeti.UniformHypergraph.isHom_iff.mpr ?_⟩⟩)
    intro E hE
    have hmem := hf_hom.image_mem hE
    have hmap : E.image (e.symm ∘ f) = (E.image f).map e.symm.toEmbedding := by
      ext v; simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, huw⟩,
        fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ ↦ ⟨u, hu, huw ▸ hwv⟩⟩
    rw [hmap]
    exact TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff.mp hmem
  have hedges_fin : (#H_fin.edges : ℝ) ≤ p * (n : ℝ) ^ 3 := by
    rwa [TauCeti.UniformHypergraph.card_edges_mapEquiv]
  obtain ⟨P₀, hP₀⟩ := exists_initial_equitable_partition hτ_init_pos (hε' ℓ₀' hℓ₀'_1).1
    ht₀ hℓ₀'_1 ⟨hn_init1, hn_init2⟩
  obtain ⟨t, ℓ, τ_fin, P_fin, ht_lo, ht_hi, hℓ_lo, hℓ_hi, _, hτ_inv, hP_eq, hres⟩ :=
    htree K n le_rfl hn_tree H_fin hfree_fin hedges_fin P₀ hP₀
  have hτ_fin_le : τ_fin ≤ τ := by
    have hpos_pow : 0 ≤ δ' * (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by positivity
    have hτ'_le : τ' ≤ τ := min_le_left _ _
    linarith
  let P := mapPartition e.symm P_fin
  have hP_fin_eq : IsEquitablePartition τ (ε ℓ) P :=
    (isEquitablePartition_mapPartition e.symm hP_eq).mono hτ_fin_le (min_le_left _ _)
  have hp_pos : 0 < p := by
    have hn_pos : 0 < n := lt_of_lt_of_le hN_tr_pos hn_tree
    dsimp only [p]; positivity
  have hirreg_fin : (#(irregularTriads H_fin P_fin δ p) : ℝ) ≤ δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
    rcases hres with hok | hind
    · have hsub_irreg : irregularTriads H_fin P_fin δ p ⊆ irregularTriads H_fin P_fin δ' p := by
        intro q hq
        rcases mem_irregularTriads_iff.mp hq with ⟨h1, h2, h3, hnot⟩
        refine mem_irregularTriads_iff.mpr ⟨h1, h2, h3, fun hreg' ↦ hnot ?_⟩
        rw [isTriadSelfRegular_iff, isTriadRegular_iff] at hreg' ⊢
        intro Q_sub hsub hpaths
        have hpaths' :
            δ' * (#(triadPaths (P_fin.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
              (#(triadPaths Q_sub) : ℝ) :=
          (mul_le_mul_of_nonneg_right hδ'_le_δ (Nat.cast_nonneg _)).trans hpaths
        exact (hreg' Q_sub hsub hpaths').trans (mul_le_mul_of_nonneg_right hδ'_le_δ hp_pos.le)
      have hcard_le :
          (#(irregularTriads H_fin P_fin δ p) : ℝ) ≤
            (#(irregularTriads H_fin P_fin δ' p) : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub_irreg)
      have hrhs_le : δ' * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _))
          (pow_nonneg (Nat.cast_nonneg _) 3)
      exact hcard_le.trans (hok.trans hrhs_le)
    · exfalso
      have hP₀_nn : 0 ≤ partitionIndex D' p H_fin P₀ :=
        partitionIndex_nonneg hD'0 hp_pos.le H_fin P₀
      have hP_up : partitionIndex D' p H_fin P_fin ≤ 4 * D' := by
        have hhed' : (#H_fin.edges : ℝ) ≤ p * (Fintype.card (Fin n) : ℝ) ^ 3 := by
          simpa only [Fintype.card_fin] using hedges_fin
        exact partitionIndex_le_four_mul hD'0 hp_pos hP_eq.isPairPartition hhed'
      have hK_mul : (K : ℝ) * (δ' ^ 4 / 96) ≤
          (K : ℝ) * (δ' ^ 4 / 48 - 20 * D' / Real.sqrt (ℓ₀' : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_lb (Nat.cast_nonneg _)
      dsimp only [D', p] at hP₀_nn hP_up hK_mul hK_gt hind
      linarith
  have hirreg_V :
      (#(irregularTriads H P δ p) : ℝ) = (#(irregularTriads H_fin P_fin δ p) : ℝ) := by
    congr 2
    ext q
    simp only [mem_irregularTriads_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hH_back : H_fin.mapEquiv e.symm = H := by
      dsimp only [H_fin]
      rw [TauCeti.UniformHypergraph.mapEquiv_trans, Equiv.self_trans_symm,
        TauCeti.UniformHypergraph.mapEquiv_id]
    have h_iff := isTriadSelfRegular_mapTriad_iff e.symm H_fin
      (P_fin.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) δ p
    rw [hH_back, ← mapPartition_triadOf] at h_iff
    exact not_congr h_iff
  exact ⟨t, ℓ, P, ht_lo, ht_hi, hℓ₀'_ℓ₀.trans hℓ_lo, hℓ_hi, hP_fin_eq,
    hirreg_V ▸ hirreg_fin⟩

end SparseRegularity

end Papers.arxiv_2608_24740
