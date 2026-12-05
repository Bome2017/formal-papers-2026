module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.IndependentBlowup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4 (Part 2): Complete Multipartite Graphs

This module formalizes Theorem 6.10 (`thm:multipartite-cp`: `thm_multipartite_cp`) of Huanyi Zhou,
*Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix
open scoped RealInnerProductSpace

/-- Balance discrepancy `δ(s_1, ..., s_k) = min_{S ⊆ [k]} |N - 2 ∑_{i ∈ S} s_i|` of part sizes. -/
@[expose] noncomputable def multipartiteDelta {k : ℕ} (s : Fin k → ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin k) ↦
    |(∑ i : Fin k, (s i : ℝ)) - 2 * ∑ i ∈ S, (s i : ℝ)|

/-- Largest part size `b = max_{i} s_i` of a multipartite graph (`0` if `k = 0`). -/
@[expose] def multipartiteMaxPart {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  Finset.univ.sup s

private theorem multipartite_maxCut_eq {k : ℕ} [Fact (2 ≤ k)] {s : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hN2 : 2 ≤ ∑ i : Fin k, s i) :
    have : Fact (2 ≤ ∑ i : Fin k, s i) := ⟨hN2⟩
    graphMaxCut (completeMultipartiteGraph s) =
      (((∑ i : Fin k, s i : ℕ) : ℝ) ^ 2 - (multipartiteDelta s) ^ 2) / 4 := by
  have hk2 : 2 ≤ k := Fact.out
  set N := ∑ i : Fin k, s i
  set δ := multipartiteDelta s
  set G := completeMultipartiteGraph s
  have : Fact (2 ≤ N) := ⟨hN2⟩
  have hN_cast : (N : ℝ) = ∑ i : Fin k, (s i : ℝ) := by dsimp [N]; rw [Nat.cast_sum]
  have hδ_def : δ = Finset.univ.inf' Finset.univ_nonempty
      fun S : Finset (Fin k) ↦ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)| := by
    simp only [δ, multipartiteDelta, hN_cast]
  have hbp : ∀ (i : Fin k) (a : Fin (s i)), blowupPart s (blowupEquiv s ⟨i, a⟩) = i :=
    fun i a ↦ blowupPart_blowupEquiv s i a
  have hcut_formula : ∀ C : Finset (Fin N),
      let x : Fin k → ℝ := fun i ↦
        ((Finset.univ.filter fun a : Fin (s i) ↦ blowupEquiv s ⟨i, a⟩ ∈ C).card : ℝ)
      cutWeight (graphWeightMatrix G) C =
        (∑ i : Fin k, x i) * ((N : ℝ) - ∑ i : Fin k, x i) -
          ∑ i : Fin k, x i * ((s i : ℝ) - x i) := by
    intro C x
    classical
    have h1 : 2 * cutWeight (graphWeightMatrix G) C =
        ∑ u : Fin N, ∑ v : Fin N,
          (if blowupPart s u ≠ blowupPart s v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C))
           then (1 : ℝ) else 0) := by
      have hsym_pred : ∀ u v : Fin N,
          (blowupPart s u ≠ blowupPart s v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C))) ↔
          (blowupPart s v ≠ blowupPart s u ∧ ((v ∈ C ∧ u ∉ C) ∨ (v ∉ C ∧ u ∈ C))) := by
        intro u v; tauto
      let M_mat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v ↦
        if blowupPart s u ≠ blowupPart s v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C)) then 1 else 0
      have hMsym : M_mat.IsSymm := by
        ext u v
        simp only [Matrix.transpose_apply, M_mat, Matrix.of_apply]
        by_cases h : blowupPart s v ≠ blowupPart s u ∧
          ((v ∈ C ∧ u ∉ C) ∨ (v ∉ C ∧ u ∈ C))
        · rw [ifPos h, ifPos ((hsym_pred u v).mpr h)]
        · rw [ifNeg h, ifNeg (mt (hsym_pred u v).mp h)]
      have hMdiag : ∀ u, M_mat u u = 0 := fun u ↦ by simp [M_mat]
      have hq := quadForm_allOnes_sub_two hMsym hMdiag (fun _ ↦ 1)
      have hJ : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (allOnesMatrix N *ᵥ fun _ ↦ 1) = (N : ℝ) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, sq]
      have hJP : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
          ((allOnesMatrix N - (2 : ℝ) • M_mat) *ᵥ fun _ ↦ 1) =
          (N : ℝ) ^ 2 - 2 * ∑ u : Fin N, ∑ v : Fin N, M_mat u v := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hJ]
        simp [dotProduct, Matrix.mulVec]
      have hup_eq : ∑ p ∈ upperPairs N, (1 : ℝ) * 1 * M_mat p.1 p.2 =
          cutWeight (graphWeightMatrix G) C := by
        rw [cutWeight_eq_sum]
        dsimp [M_mat]
        rw [← Finset.sum_filter_add_sum_filter_not (upperPairs N)
          (fun p ↦ (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C))]
        have hrest : ∑ p ∈ (upperPairs N).filter
            (fun p ↦ ¬ ((p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C))),
            (1 : ℝ) * 1 * (if blowupPart s p.1 ≠ blowupPart s p.2 ∧
              ((p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C)) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hn := (Finset.mem_filter.mp hp).2
            simp [hn]
        rw [hrest, add_zero]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hc := (Finset.mem_filter.mp hp).2
        rw [graphWeightMatrix_apply]
        dsimp only [G]
        simp only [completeMultipartiteGraph_adj]
        by_cases hne : blowupPart s p.1 ≠ blowupPart s p.2
        · simp [hne, hc]
        · simp [hne]
      rw [hJP, show (∑ _ : Fin N, (1 : ℝ)) ^ 2 = (N : ℝ) ^ 2 by simp, hup_eq] at hq
      dsimp [M_mat] at hq
      linarith
    have hsigma : ∑ u : Fin N, ∑ v : Fin N,
        (if blowupPart s u ≠ blowupPart s v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C))
         then (1 : ℝ) else 0) =
        2 * ((∑ i : Fin k, x i) * ((N : ℝ) - ∑ i : Fin k, x i) -
          ∑ i : Fin k, x i * ((s i : ℝ) - x i)) := by
      rw [← (blowupEquiv s).sum_comp]
      conv_lhs =>
        arg 2; ext u
        rw [← (blowupEquiv s).sum_comp]
      simp only [Fintype.sum_sigma, blowupPart_blowupEquiv]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      have hinner : ∀ i j : Fin k,
          (∑ a : Fin (s i), ∑ b : Fin (s j),
            (if i ≠ j ∧ ((blowupEquiv s ⟨i, a⟩ ∈ C ∧ blowupEquiv s ⟨j, b⟩ ∉ C) ∨
              (blowupEquiv s ⟨i, a⟩ ∉ C ∧ blowupEquiv s ⟨j, b⟩ ∈ C)) then (1 : ℝ) else 0)) =
          if i = j then 0 else x i * ((s j : ℝ) - x j) + ((s i : ℝ) - x i) * x j := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, Ne, not_false_eq_true, true_and, ↓reduceIte]
          have hsplit_ab : ∀ (a : Fin (s i)) (b : Fin (s j)),
              (if (blowupEquiv s ⟨i, a⟩ ∈ C ∧ blowupEquiv s ⟨j, b⟩ ∉ C) ∨
                  (blowupEquiv s ⟨i, a⟩ ∉ C ∧ blowupEquiv s ⟨j, b⟩ ∈ C) then (1 : ℝ) else 0) =
              (if blowupEquiv s ⟨i, a⟩ ∈ C then (1 : ℝ) else 0) *
                (if blowupEquiv s ⟨j, b⟩ ∉ C then 1 else 0) +
              (if blowupEquiv s ⟨i, a⟩ ∉ C then (1 : ℝ) else 0) *
                (if blowupEquiv s ⟨j, b⟩ ∈ C then 1 else 0) := by
            intro a b
            by_cases ha : blowupEquiv s ⟨i, a⟩ ∈ C <;> by_cases hb : blowupEquiv s ⟨j, b⟩ ∈ C <;>
              simp [ha, hb]
          simp_rw [hsplit_ab, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          have hc_in : ∀ r : Fin k,
              (∑ a : Fin (s r), if blowupEquiv s ⟨r, a⟩ ∈ C then (1 : ℝ) else 0) = x r := fun r ↦ by
            simp [x, Finset.sum_boole]
          have hc_out : ∀ r : Fin k,
              (∑ a : Fin (s r), if blowupEquiv s ⟨r, a⟩ ∉ C then (1 : ℝ) else 0) =
                (s r : ℝ) - x r := fun r ↦ by
            have hadd :
                (∑ a : Fin (s r), if blowupEquiv s ⟨r, a⟩ ∈ C then (1 : ℝ) else 0) +
                  (∑ a : Fin (s r), if blowupEquiv s ⟨r, a⟩ ∉ C then (1 : ℝ) else 0) =
                  (s r : ℝ) := by
              rw [← Finset.sum_add_distrib]
              have h1 : ∀ a : Fin (s r),
                  (if blowupEquiv s ⟨r, a⟩ ∈ C then (1 : ℝ) else 0) +
                    (if blowupEquiv s ⟨r, a⟩ ∉ C then (1 : ℝ) else 0) = 1 :=
                fun a ↦ by by_cases h : blowupEquiv s ⟨r, a⟩ ∈ C <;> simp [h]
              simp_rw [h1]; simp
            rw [hc_in r] at hadd; linarith
          rw [hc_in i, hc_out j, hc_out i, hc_in j]
      simp_rw [hinner]
      have hite_zero : ∀ i j : Fin k,
          (if i = j then (0 : ℝ) else x i * ((s j : ℝ) - x j) + ((s i : ℝ) - x i) * x j) =
          (x i * ((s j : ℝ) - x j) + ((s i : ℝ) - x i) * x j) -
            (if i = j then 2 * (x i * ((s i : ℝ) - x i)) else 0) := by
        intro i j
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hite_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hdiag_sum : ∀ i : Fin k,
          (∑ j : Fin k, if i = j then 2 * (x i * ((s i : ℝ) - x i)) else 0) =
            2 * (x i * ((s i : ℝ) - x i)) := fun i ↦ by simp
      simp_rw [hdiag_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum_s : ∑ j : Fin k, ((s j : ℝ) - x j) = (N : ℝ) - ∑ j : Fin k, x j := by
        rw [Finset.sum_sub_distrib, ← hN_cast]
      rw [hsum_s]; ring
    linarith
  have hpart_cut : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      let u := ∑ i ∈ S, (s i : ℝ)
      ((N : ℝ) ^ 2 - ((N : ℝ) - 2 * u) ^ 2) / 4 ≤ graphMaxCut G := by
    intro S ⟨i₀, hi₀⟩ hS_ne u
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, j₀ ∉ S := by
      by_contra hall; push Not at hall
      exact hS_ne (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hall x⟩)
    let C_S : Finset (Fin N) := Finset.univ.filter fun v ↦ blowupPart s v ∈ S
    have hCS_mem : C_S ∈ properCuts N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨blowupEquiv s ⟨i₀, ⟨0, hs i₀⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hbp]; exact hi₀⟩⟩, ?_⟩
      intro huniv
      have hj : blowupEquiv s ⟨j₀, ⟨0, hs j₀⟩⟩ ∈ C_S := huniv ▸ Finset.mem_univ _
      have hj' := (Finset.mem_filter.mp hj).2
      rw [hbp] at hj'
      exact hj₀ hj'
    have hcut_CS : cutWeight (graphWeightMatrix G) C_S =
        ((N : ℝ) ^ 2 - ((N : ℝ) - 2 * u) ^ 2) / 4 := by
      rw [hcut_formula C_S]
      have hx_CS : ∀ i : Fin k,
          ((Finset.univ.filter fun a : Fin (s i) ↦ blowupEquiv s ⟨i, a⟩ ∈ C_S).card : ℝ) =
            if i ∈ S then (s i : ℝ) else 0 := fun i ↦ by
        have hmem : ∀ a : Fin (s i), blowupEquiv s ⟨i, a⟩ ∈ C_S ↔ i ∈ S := fun a ↦
          ⟨fun h ↦ by have h2 := (Finset.mem_filter.mp h).2; rwa [hbp] at h2,
            fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hbp]⟩⟩
        simp_rw [hmem]
        by_cases hi : i ∈ S <;> simp [hi]
      simp_rw [hx_CS]
      have hsum_x : (∑ i : Fin k, if i ∈ S then (s i : ℝ) else 0) = u := by
        dsimp [u]; rw [← Finset.sum_filter]; congr 1; ext i; simp
      have hzero_diag : ∑ i : Fin k,
          (if i ∈ S then (s i : ℝ) else 0) * ((s i : ℝ) - if i ∈ S then (s i : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> ring
      rw [hsum_x, hzero_diag]; ring
    rw [← hcut_CS]
    exact Finset.le_sup' (cutWeight (graphWeightMatrix G)) hCS_mem
  obtain ⟨S_min, _, hS_min_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun S : Finset (Fin k) ↦ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)|)
  have hδ_eq : δ = |(N : ℝ) - 2 * ∑ i ∈ S_min, (s i : ℝ)| := by rw [hδ_def]; exact hS_min_eq
  have hδ_lt_N : δ < (N : ℝ) := by
    have hle0 : δ ≤ |(N : ℝ) - 2 * ∑ i ∈ ({⟨0, by omega⟩} : Finset (Fin k)), (s i : ℝ)| := by
      rw [hδ_def]; exact Finset.inf'_le _ (Finset.mem_univ _)
    rw [Finset.sum_singleton] at hle0
    have hs0_pos : (1 : ℝ) ≤ (s ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hs ⟨0, by omega⟩
    have hs0_lt : (s ⟨0, by omega⟩ : ℝ) < (N : ℝ) := by
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
      have hsub := Finset.sum_le_sum_of_subset
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k))) (f := s)
      rw [Finset.sum_pair h01] at hsub
      have hs1 := hs ⟨1, by omega⟩
      have : s ⟨0, by omega⟩ < N := by dsimp [N]; omega
      exact_mod_cast this
    have habs : |(N : ℝ) - 2 * (s ⟨0, by omega⟩ : ℝ)| < (N : ℝ) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hle0.trans_lt habs
  have hS_min_ne : S_min.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)] at hδ_eq
    linarith
  have hS_min_proper : S_min ≠ Finset.univ := by
    intro huniv
    rw [huniv] at hδ_eq
    rw [← hN_cast, show (N : ℝ) - 2 * (N : ℝ) = -(N : ℝ) by ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg N)] at hδ_eq
    linarith
  refine le_antisymm ?_ ?_
  · rw [graphMaxCut_eq_maxCut, maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun C _ ↦ ?_
    rw [hcut_formula C]
    set x₀ : Fin k → ℝ := fun i ↦
      ((Finset.univ.filter fun a : Fin (s i) ↦ blowupEquiv s ⟨i, a⟩ ∈ C).card : ℝ)
    let obj (x : Fin k → ℝ) : ℝ :=
      (∑ i : Fin k, x i) * ((N : ℝ) - ∑ i : Fin k, x i) -
        ∑ i : Fin k, x i * ((s i : ℝ) - x i)
    have hround : ∀ (U : Finset (Fin k)) (x : Fin k → ℝ),
        (∀ i, 0 ≤ x i ∧ x i ≤ (s i : ℝ)) →
        (∀ i ∉ U, x i = 0 ∨ x i = (s i : ℝ)) →
        ∃ S : Finset (Fin k), obj x ≤
          ((N : ℝ) ^ 2 - ((N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)) ^ 2) / 4 := by
      intro U
      classical
      induction U using Finset.induction_on with
      | empty =>
        intro x _ hbd
        let S : Finset (Fin k) := Finset.univ.filter fun i ↦ x i = (s i : ℝ)
        refine ⟨S, le_of_eq ?_⟩
        have hx_S : ∀ i : Fin k, x i = if i ∈ S then (s i : ℝ) else 0 := fun i ↦ by
          rcases hbd i (Finset.notMem_empty i) with h0 | hs_eq
          · have hnot : i ∉ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [h0]
              have : (1 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs i
              linarith
            rw [ifNeg hnot, h0]
          · have hin : i ∈ S := by simp [S, hs_eq]
            rw [ifPos hin, hs_eq]
        dsimp [obj]
        have hsum_x : ∑ i : Fin k, x i = ∑ i ∈ S, (s i : ℝ) := by
          conv_lhs => arg 2; ext i; rw [hx_S i]
          rw [← Finset.sum_filter]; congr 1; ext i; simp
        have hdiag_0 : ∑ i : Fin k, x i * ((s i : ℝ) - x i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rcases hbd i (Finset.notMem_empty i) with h0 | hs_eq <;>
              [rw [h0]; rw [hs_eq]] <;> ring
        rw [hsum_x, hdiag_0]; ring
      | insert r U hr ih =>
        intro x hbox hbd
        let x_set (v : ℝ) : Fin k → ℝ := Function.update x r v
        have hobj_aff : ∀ v : ℝ,
            obj (x_set v) - obj x =
              (v - x r) * ((N : ℝ) - (s r : ℝ) - 2 * ∑ j ∈ Finset.univ.erase r, x j) := by
          intro v
          dsimp [obj, x_set]
          have hsum_v : ∑ i : Fin k, Function.update x r v i =
              v + ∑ j ∈ Finset.univ.erase r, x j := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
            congr 1; exact Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hj) v x
          have hsum_x : ∑ i : Fin k, x i = x r + ∑ j ∈ Finset.univ.erase r, x j :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
          have hdiag_v : ∑ i : Fin k,
              Function.update x r v i * ((s i : ℝ) - Function.update x r v i) =
              v * ((s r : ℝ) - v) + ∑ j ∈ Finset.univ.erase r, x j * ((s j : ℝ) - x j) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
            congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hdiag_x : ∑ i : Fin k, x i * ((s i : ℝ) - x i) =
              x r * ((s r : ℝ) - x r) + ∑ j ∈ Finset.univ.erase r, x j * ((s j : ℝ) - x j) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)).symm
          rw [hsum_v, hsum_x, hdiag_v, hdiag_x]; ring
        set slope := (N : ℝ) - (s r : ℝ) - 2 * ∑ j ∈ Finset.univ.erase r, x j
        obtain ⟨hxr0, hxrs⟩ := hbox r
        by_cases hsl : 0 ≤ slope
        · have hge : obj x ≤ obj (x_set (s r : ℝ)) := by
            have := hobj_aff (s r : ℝ)
            nlinarith
          obtain ⟨S, hS⟩ := ih (x_set (s r : ℝ))
            (fun i ↦ by
              by_cases hir : i = r
              · subst hir; simp [x_set]
              · simp [x_set, hir, hbox i])
            (fun i hiU ↦ by
              by_cases hir : i = r
              · subst hir; simp [x_set]
              · rw [show x_set (s r : ℝ) i = x i from Function.update_of_ne hir _ _]
                exact hbd i (by simp [hir, hiU]))
          exact ⟨S, hge.trans hS⟩
        · have hge : obj x ≤ obj (x_set 0) := by
            have := hobj_aff 0
            nlinarith
          obtain ⟨S, hS⟩ := ih (x_set 0)
            (fun i ↦ by
              by_cases hir : i = r
              · subst hir; simp [x_set]
              · simp [x_set, hir, hbox i])
            (fun i hiU ↦ by
              by_cases hir : i = r
              · subst hir; simp [x_set]
              · rw [show x_set 0 i = x i from Function.update_of_ne hir _ _]
                exact hbd i (by simp [hir, hiU]))
          exact ⟨S, hge.trans hS⟩
    obtain ⟨S, hS_le⟩ := hround Finset.univ x₀
      (fun i ↦ ⟨Nat.cast_nonneg _, by
        dsimp [x₀]
        exact_mod_cast
          (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin _)⟩)
      (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    refine hS_le.trans ?_
    have hδ_le_S : δ ≤ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)| := by
      rw [hδ_def]; exact Finset.inf'_le _ (Finset.mem_univ S)
    have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; exact abs_nonneg _
    have hsq_le : δ ^ 2 ≤ ((N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)) ^ 2 := by
      rw [← sq_abs ((N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ))]
      exact pow_le_pow_left₀ hδ_nn hδ_le_S 2
    linarith
  · have hsq_δ : δ ^ 2 = ((N : ℝ) - 2 * ∑ i ∈ S_min, (s i : ℝ)) ^ 2 := by
      rw [hδ_eq, sq_abs]
    rw [hsq_δ]
    exact hpart_cut S_min hS_min_ne hS_min_proper

private theorem multipartite_uCp_ge_nSq_div_four {k : ℕ} [Fact (2 ≤ k)] {s : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hN2 : 2 ≤ ∑ i : Fin k, s i)
    (i_max : Fin k) (hb_ge_all : ∀ i : Fin k, s i ≤ s i_max)
    (hdom : ¬ (((∑ i : Fin k, s i : ℕ) : ℝ) / 2 ≤ (s i_max : ℝ))) :
    have : Fact (2 ≤ ∑ i : Fin k, s i) := ⟨hN2⟩
    (((∑ i : Fin k, s i : ℕ) : ℝ) ^ 2 / 4) ≤ uCpGraph (completeMultipartiteGraph s) := by
  have hk2 : 2 ≤ k := Fact.out
  set N := ∑ i : Fin k, s i
  set b := s i_max
  set G := completeMultipartiteGraph s
  have : Fact (2 ≤ N) := ⟨hN2⟩
  have hWG := isWeightMatrix_graphWeightMatrix G
  have hN_cast : (N : ℝ) = ∑ i : Fin k, (s i : ℝ) := by dsimp [N]; rw [Nat.cast_sum]
  have hb_lt_half : (b : ℝ) < (N : ℝ) / 2 := not_le.mp hdom
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hs i_max
  set M_rem : ℝ := (N : ℝ) - (b : ℝ)
  have hM_gt_b : (b : ℝ) < M_rem := by dsimp [M_rem]; linarith
  let m_rem := Fintype.card {i : Fin k // i ≠ i_max}
  have hm_pos : 1 ≤ m_rem := by
    have : m_rem = k - 1 := by simp [m_rem]
    omega
  let idxRem : Fin m_rem ≃ {i : Fin k // i ≠ i_max} := (Fintype.equivFin _).symm
  let L : Fin m_rem → ℝ := fun j ↦ (s (idxRem j).1 : ℝ)
  have hL_pos : ∀ j, 0 < L j := fun j ↦ by dsimp [L]; exact_mod_cast hs _
  have hL_le_b : ∀ j, L j ≤ (b : ℝ) := fun j ↦ by
    dsimp [L, b]; exact_mod_cast hb_ge_all _
  have hsum_L : ∑ j : Fin m_rem, L j = M_rem := by
    have h1 : ∑ j : Fin m_rem, L j = ∑ i ∈ Finset.univ.erase i_max, (s i : ℝ) := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i_max)]
      let eRem : {i : Fin k // i ≠ i_max} ≃ {x : Fin k // x ∈ Finset.univ.erase i_max} :=
        { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.sum_equiv (idxRem.trans eRem) L (fun x ↦ (s x.1 : ℝ)) (fun _ ↦ rfl)
    have htot : (s i_max : ℝ) + ∑ i ∈ Finset.univ.erase i_max, (s i : ℝ) = (N : ℝ) := by
      rw [Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ (s i : ℝ))
        (Finset.mem_univ i_max), ← hN_cast]
    rw [← h1] at htot
    dsimp [M_rem, b]; linarith
  let P_pref (r : ℕ) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin m_rem ↦ j.1 < r), L j
  have hP_zero : P_pref 0 = 0 := by simp [P_pref]
  have hP_all : P_pref m_rem = M_rem := by
    have hall : Finset.univ.filter (fun j : Fin m_rem ↦ j.1 < m_rem) = Finset.univ := by
      ext j; simp
    dsimp [P_pref]; rw [hall, hsum_L]
  have hP_step : ∀ j : Fin m_rem, P_pref (j.1 + 1) = P_pref j.1 + L j := fun j ↦ by
    dsimp [P_pref]
    have hsplit : Finset.univ.filter (fun q : Fin m_rem ↦ q.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun q : Fin m_rem ↦ q.1 < j.1)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ eq_or_lt_of_le (Nat.lt_succ_iff.mp h) |>.imp Fin.ext id,
        by
          rintro (rfl | hlt)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt hlt⟩
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  let ang (j : Fin m_rem) (t : ℝ) : ℝ :=
    Real.pi * min 1 (max 0 ((t - P_pref j.1) / L j))
  let vecJ (j : Fin m_rem) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (ang j t), Real.sin (ang j t)]
  let F_curve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    ∑ j : Fin m_rem, L j • vecJ j t
  have hcont_F : Continuous F_curve := by
    refine continuous_finset_sum _ fun j _ ↦ Continuous.const_smul ?_ (L j)
    have hcont_ang : Continuous (ang j) :=
      continuous_const.mul <| continuous_const.min <|
        continuous_const.max ((continuous_id.sub continuous_const).div_const _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
    fin_cases c
    · exact Real.continuous_cos.comp hcont_ang
    · exact Real.continuous_sin.comp hcont_ang
  have hP_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → P_pref a ≤ P_pref b := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hab⟩)
      (fun j _ _ ↦ (hL_pos j).le)
  have hF_at_pref : ∀ r : ℕ, r ≤ m_rem →
      ‖F_curve (P_pref r)‖ = |M_rem - 2 * P_pref r| := by
    intro r hr
    have hj_val : ∀ j : Fin m_rem,
        vecJ j (P_pref r) =
          WithLp.toLp 2 ![if j.1 < r then -1 else 1, 0] := by
      intro j
      by_cases hjr : j.1 < r
      · have hge : L j ≤ P_pref r - P_pref j.1 := by
          have h1 := hP_mono (Nat.succ_le_of_lt hjr)
          rw [hP_step j] at h1; linarith
        have hdiv_ge1 : 1 ≤ (P_pref r - P_pref j.1) / L j :=
          (one_le_div (hL_pos j)).mpr hge
        have hang : ang j (P_pref r) = Real.pi := by
          dsimp [ang]
          rw [max_eq_right (zero_le_one.trans hdiv_ge1), min_eq_left hdiv_ge1, mul_one]
        ext c; fin_cases c <;> simp [vecJ, hang, hjr]
      · have hle : P_pref r ≤ P_pref j.1 := hP_mono (not_lt.mp hjr)
        have hdiv_le0 : (P_pref r - P_pref j.1) / L j ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (hL_pos j).le
        have hang : ang j (P_pref r) = 0 := by
          dsimp [ang]
          rw [max_eq_left hdiv_le0, min_eq_right zero_le_one, mul_zero]
        ext c; fin_cases c <;> simp [vecJ, hang, hjr]
    have hF_coord0 : F_curve (P_pref r) 0 = M_rem - 2 * P_pref r := by
      change (∑ j : Fin m_rem, L j • vecJ j (P_pref r)).ofLp 0 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ j : Fin m_rem,
          (L j • vecJ j (P_pref r)).ofLp 0 = L j - 2 * (if j.1 < r then L j else 0) := fun j ↦ by
        rw [hj_val j, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change L j * (if j.1 < r then (-1 : ℝ) else 1) = _
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, hsum_L]
      rfl
    have hF_coord1 : F_curve (P_pref r) 1 = 0 := by
      change (∑ j : Fin m_rem, L j • vecJ j (P_pref r)).ofLp 1 = 0
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [hj_val]
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, hF_coord0, hF_coord1]
    simp only [Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hex_r0 : ∃ r₀ ≤ m_rem, |M_rem - 2 * P_pref r₀| ≤ (b : ℝ) := by
    let S_big := (Finset.range (m_rem + 1)).filter (fun r ↦ M_rem / 2 < P_pref r)
    have hm_mem : m_rem ∈ S_big := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hP_all]; linarith
    let r₁ := S_big.min' ⟨m_rem, hm_mem⟩
    have hr₁_mem : r₁ ∈ S_big := Finset.min'_mem S_big ⟨m_rem, hm_mem⟩
    obtain ⟨hr₁_lt, hr₁_gt⟩ := Finset.mem_filter.mp hr₁_mem
    have hr₁_pos : 1 ≤ r₁ := by
      by_contra h0
      have heq0 : r₁ = 0 := by omega
      rw [heq0, hP_zero] at hr₁_gt
      linarith
    let j₀ : Fin m_rem := ⟨r₁ - 1, by have := Finset.mem_range.mp hr₁_lt; omega⟩
    have hj₀_not : j₀.1 ∉ S_big := fun hmem ↦ by
      have hle := Finset.min'_le S_big j₀.1 hmem
      dsimp [j₀] at hle; omega
    have hj₀_le : P_pref j₀.1 ≤ M_rem / 2 := by
      by_contra hgt
      exact hj₀_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), not_le.mp hgt⟩)
    have hr₁_step : P_pref r₁ = P_pref j₀.1 + L j₀ := by
      have : j₀.1 + 1 = r₁ := by dsimp [j₀]; omega
      rw [← this, hP_step j₀]
    have hLj0_b := hL_le_b j₀
    by_cases hleft : M_rem - 2 * P_pref j₀.1 ≤ (b : ℝ)
    · exact ⟨j₀.1, by omega, by rw [abs_of_nonneg (by linarith)]; exact hleft⟩
    · refine ⟨r₁, by have := Finset.mem_range.mp hr₁_lt; omega, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      linarith
  obtain ⟨r₀, hr₀_le, hr₀_bnd⟩ := hex_r0
  have ht₀_nn : 0 ≤ P_pref r₀ := by rw [← hP_zero]; exact hP_mono (Nat.zero_le r₀)
  have hnorm0 : ‖F_curve 0‖ = M_rem := by
    rw [← hP_zero, hF_at_pref 0 (Nat.zero_le _), hP_zero, mul_zero, sub_zero,
      abs_of_nonneg (by linarith)]
  have hnorm_r0 : ‖F_curve (P_pref r₀)‖ ≤ (b : ℝ) := by
    rw [hF_at_pref r₀ hr₀_le]; exact hr₀_bnd
  obtain ⟨t_star, _, ht_norm⟩ :=
    intermediate_value_Icc' ht₀_nn hcont_F.norm.continuousOn
      ⟨hnorm_r0, hnorm0 ▸ hM_gt_b.le⟩
  dsimp only at ht_norm
  let u : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if hi : i = i_max then -((b : ℝ)⁻¹ • F_curve t_star)
    else vecJ (idxRem.symm ⟨i, hi⟩) t_star
  have hu_norm : ∀ i : Fin k, ‖u i‖ = 1 := fun i ↦ by
    dsimp [u]
    split_ifs with hi
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbR_pos, ht_norm,
        inv_mul_cancel₀ hbR_pos.ne']
    · set j := idxRem.symm ⟨i, hi⟩
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [vecJ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hu_sum : ∑ i : Fin k, (s i : ℝ) • u i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_max)]
    have himax : (s i_max : ℝ) • u i_max = -F_curve t_star := by
      dsimp [u]; rw [difPos rfl, smul_neg, smul_smul,
        mul_inv_cancel₀ hbR_pos.ne', one_smul]
    have hrem_sum : ∑ i ∈ Finset.univ.erase i_max, (s i : ℝ) • u i = F_curve t_star := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i_max)]
      dsimp [F_curve]
      let eSum : {x : Fin k // x ∈ Finset.univ.erase i_max} ≃ Fin m_rem :=
        { toFun := fun x ↦ idxRem.symm ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun j ↦ ⟨(idxRem j).1,
            Finset.mem_erase.mpr ⟨(idxRem j).2, Finset.mem_univ _⟩⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun j ↦ by simp }
      exact Fintype.sum_equiv eSum (fun x ↦ (s x.1 : ℝ) • u x.1)
        (fun j ↦ L j • vecJ j t_star) fun x ↦ by
          have hne : x.1 ≠ i_max := (Finset.mem_erase.mp x.2).1
          dsimp [eSum, u, L]; rw [difNeg hne]; simp
    rw [himax, hrem_sum, neg_add_cancel]
  let P : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun v w ↦ (1 - ⟪u (blowupPart s v), u (blowupPart s w)⟫) / 2
  have hPsym : P.IsSymm := by
    ext v w; dsimp [P]; rw [real_inner_comm]
  have hPdiag : ∀ v, P v v = 0 := fun v ↦ by
    dsimp [P]; rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, sub_self, zero_div]
  have hP_sdp : P ∈ sdpDualSet N := by
    refine ⟨hPsym, hPdiag, ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((allOnesMatrix_isSymm N).sub (hPsym.smul 2)) fun w ↦ ?_
    simp only [star_trivial]
    have hgram : w ⬝ᵥ ((allOnesMatrix N - (2 : ℝ) • P) *ᵥ w) =
        ‖∑ v : Fin N, w v • u (blowupPart s v)‖ ^ 2 := by
      have hentry : ∀ v₁ v₂ : Fin N,
          (allOnesMatrix N - (2 : ℝ) • P) v₁ v₂ =
            ⟪u (blowupPart s v₁), u (blowupPart s v₂)⟫ := fun v₁ v₂ ↦ by
        simp [P]; ring
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, hentry]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hgram]; exact sq_nonneg _
  have hsum_uN : ∑ v : Fin N, u (blowupPart s v) = 0 := by
    rw [← (blowupEquiv s).sum_comp]
    simp only [Fintype.sum_sigma, blowupPart_blowupEquiv, Finset.sum_const,
      Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    exact hu_sum
  have hP_obj : ∑ p ∈ upperPairs N, graphWeightMatrix G p.1 p.2 * P p.1 p.2 =
      (N : ℝ) ^ 2 / 4 := by
    have hsame0 : ∀ p ∈ upperPairs N,
        graphWeightMatrix G p.1 p.2 * P p.1 p.2 = P p.1 p.2 := fun p _ ↦ by
      classical
      rw [graphWeightMatrix_apply]
      dsimp only [G]
      simp only [completeMultipartiteGraph_adj]
      by_cases hne : blowupPart s p.1 ≠ blowupPart s p.2
      · rw [ifPos hne, one_mul]
      · push Not at hne
        rw [ifNeg (not_not.mpr hne), zero_mul]
        dsimp [P]; rw [hne, real_inner_self_eq_norm_sq, hu_norm, one_pow, sub_self, zero_div]
    rw [Finset.sum_congr rfl hsame0]
    have hquad1 := quadForm_allOnes_sub_two hPsym hPdiag (fun _ : Fin N ↦ (1 : ℝ))
    have hgram0 : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
        ((allOnesMatrix N - (2 : ℝ) • P) *ᵥ fun _ ↦ 1) = 0 := by
      have hentry : ∀ v₁ v₂ : Fin N,
          (allOnesMatrix N - (2 : ℝ) • P) v₁ v₂ =
            ⟪u (blowupPart s v₁), u (blowupPart s v₂)⟫ := fun v₁ v₂ ↦ by
        simp [P]; ring
      have h1 : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
          ((allOnesMatrix N - (2 : ℝ) • P) *ᵥ fun _ ↦ 1) =
          ⟪∑ v : Fin N, u (blowupPart s v), ∑ v : Fin N, u (blowupPart s v)⟫ := by
        rw [sum_inner]
        simp only [dotProduct, Matrix.mulVec, hentry, one_mul, mul_one]
        exact Finset.sum_congr rfl fun v₁ _ ↦ (inner_sum _ _ _).symm
      rw [h1, hsum_uN, inner_zero_left]
    have hsum1 : (∑ _ : Fin N, (1 : ℝ)) ^ 2 = (N : ℝ) ^ 2 := by simp
    have hp1 : ∑ p ∈ upperPairs N, (1 : ℝ) * 1 * P p.1 p.2 =
        ∑ p ∈ upperPairs N, P p.1 p.2 := by simp
    rw [hgram0, hsum1, hp1] at hquad1
    linarith
  rw [uCpGraph_eq_uCp]
  rw [← hP_obj]
  exact (prop_cp_duality hWG).2.1.2 ⟨P, sdpDualSet_subset_cpDualSet N hP_sdp, rfl⟩

/-- **Theorem 6.10 (`thm:multipartite-cp`)**: exact maximum-cut formula, completely positive value,
and graph-exponent bounds for complete multipartite graphs `K_{s_1, ..., s_k}` (`k ≥ 2`, `s_i ≥ 1`).
-/
theorem thm_multipartite_cp (F : Type*) [Field F] {k : ℕ} [Fact (2 ≤ k)]
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) :
    let N := ∑ i : Fin k, s i
    let b := multipartiteMaxPart s
    let δ := multipartiteDelta s
    let G := completeMultipartiteGraph s
    have : Fact (2 ≤ N) := ⟨by
      have hk2 : 2 ≤ k := Fact.out
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
      have hsub := Finset.sum_le_sum_of_subset
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k))) (f := s)
      rw [Finset.sum_pair h01] at hsub
      have := hs ⟨0, by omega⟩; have := hs ⟨1, by omega⟩; omega⟩
    graphMaxCut G = ((N : ℝ) ^ 2 - δ ^ 2) / 4 ∧
    graphMaxCut G ≤ graphExponent F G ∧
    graphExponent F G ≤ uCpGraph G ∧
    uCpGraph G = (if (N : ℝ) / 2 ≤
      (b : ℝ) then (b : ℝ) * ((N : ℝ) - (b : ℝ)) else (N : ℝ) ^ 2 / 4) ∧
    (((N : ℝ) / 2 ≤ (b : ℝ) ∨ δ = 0) → graphExponent F G = graphMaxCut G) := by
  have hk2 : 2 ≤ k := Fact.out
  intro N b δ G
  have hN2 : 2 ≤ N := by
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    have hsub := Finset.sum_le_sum_of_subset
      (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k))) (f := s)
    rw [Finset.sum_pair h01] at hsub
    have := hs ⟨0, by omega⟩; have := hs ⟨1, by omega⟩; omega
  have : Fact (2 ≤ N) := ⟨hN2⟩
  have hWG := isWeightMatrix_graphWeightMatrix G
  have hN_cast : (N : ℝ) = ∑ i : Fin k, (s i : ℝ) := by dsimp [N]; rw [Nat.cast_sum]
  have hδ_def : δ = Finset.univ.inf' Finset.univ_nonempty
      fun S : Finset (Fin k) ↦ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)| := by
    simp only [δ, multipartiteDelta, hN_cast]
  have hmaxcut_eq : graphMaxCut G = ((N : ℝ) ^ 2 - δ ^ 2) / 4 :=
    multipartite_maxCut_eq hs hN2
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i_max, _, hi_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  have hb_eq : b = s i_max := by
    dsimp [b, multipartiteMaxPart]
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi_max_eq]
  have hb_ge_all : ∀ i : Fin k, s i ≤ b := fun i ↦ by
    rw [hb_eq, ← hi_max_eq]
    exact Finset.le_sup' s (Finset.mem_univ i)
  have hb_pos : 1 ≤ b := (hs i_max).trans (hb_ge_all i_max)
  have hb_lt_N : b < N := by
    rw [hb_eq]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i_max := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = i_max
      · exact ⟨⟨1, by omega⟩, by intro h1; rw [← h0] at h1; simp at h1⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    have hsub := Finset.sum_le_sum_of_subset
      (Finset.subset_univ ({i_max, j} : Finset (Fin k))) (f := s)
    rw [Finset.sum_pair hj.symm] at hsub
    have := hs j
    dsimp [N]; omega
  have hchain := (thm_weighted_cp F).2.1 hWG
  have hcut_le_exp : graphMaxCut G ≤ graphExponent F G := hchain.1
  have hexp_le_uCp : graphExponent F G ≤ uCpGraph G := hchain.2.1.trans hchain.2.2.1
  have huCp_val : uCpGraph G =
      if (N : ℝ) / 2 ≤ (b : ℝ) then (b : ℝ) * ((N : ℝ) - (b : ℝ)) else (N : ℝ) ^ 2 / 4 := by
    by_cases hdom : (N : ℝ) / 2 ≤ (b : ℝ)
    · rw [ifPos hdom]
      have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      have hNb_pos : (0 : ℝ) < (N : ℝ) - (b : ℝ) := by
        have : (b : ℝ) < (N : ℝ) := by exact_mod_cast hb_lt_N
        linarith
      have hcut_ge : (b : ℝ) * ((N : ℝ) - (b : ℝ)) ≤ graphMaxCut G := by
        let S : Finset (Fin k) := {i_max}
        have hδ_le : δ ≤ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)| := by
          rw [hδ_def]; exact Finset.inf'_le _ (Finset.mem_univ S)
        rw [Finset.sum_singleton, ← hb_eq] at hδ_le
        have h1 : δ ≤ 2 * (b : ℝ) - (N : ℝ) := by
          have habs : |(N : ℝ) - 2 * (b : ℝ)| = 2 * (b : ℝ) - (N : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have hδ0 : 0 ≤ δ := by
          dsimp [δ, multipartiteDelta]
          exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ abs_nonneg _
        have hsq : δ ^ 2 ≤ (2 * (b : ℝ) - (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hδ0 h1 2
        rw [hmaxcut_eq]
        nlinarith
      have hcp_le : uCpGraph G ≤ (b : ℝ) * ((N : ℝ) - (b : ℝ)) := by
        let w : Fin N → ℝ := fun v ↦
          if blowupPart s v = i_max then Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
          else Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))
        have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by dsimp [w]; split_ifs <;> positivity
        have hw_cov : ∀ u v : Fin N, u < v → graphWeightMatrix G u v ≤ w u * w v := by
          intro u v _
          classical
          rw [graphWeightMatrix_apply]
          dsimp only [G]
          simp only [completeMultipartiteGraph_adj]
          by_cases hadj : blowupPart s u ≠ blowupPart s v
          · rw [ifPos hadj]
            dsimp [w]
            by_cases hu : blowupPart s u = i_max <;> by_cases hv : blowupPart s v = i_max
            · exact absurd (hu.trans hv.symm) hadj
            · simp only [hu, hv, ↓reduceIte]
              rw [← Real.sqrt_mul (by positivity),
                div_mul_div_cancel₀ hbR_pos.ne', div_self hNb_pos.ne', Real.sqrt_one]
            · simp only [hu, hv, ↓reduceIte]
              rw [← Real.sqrt_mul (by positivity),
                div_mul_div_cancel₀ hNb_pos.ne', div_self hbR_pos.ne', Real.sqrt_one]
            · simp only [hu, hv, ↓reduceIte]
              rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
              exact (one_le_div hNb_pos).mpr (by linarith)
          · rw [ifNeg hadj]; exact mul_nonneg (hw_nn u) (hw_nn v)
        have hsum_w : (∑ v : Fin N, w v) ^ 2 / 4 = (b : ℝ) * ((N : ℝ) - (b : ℝ)) := by
          rw [← (blowupEquiv s).sum_comp]
          simp only [Fintype.sum_sigma, w, blowupPart_blowupEquiv]
          have hpart_sum : ∀ i : Fin k,
              (∑ _ : Fin (s i),
                if i = i_max then Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
                else Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))) =
              (s i : ℝ) * (if i = i_max then Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
                else Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))) := fun i ↦ by
            simp
          simp_rw [hpart_sum]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_max)]
          have herase : ∑ i ∈ Finset.univ.erase i_max,
              (s i : ℝ) * (if i = i_max then Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
                else Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))) =
              ((N : ℝ) - (b : ℝ)) * Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ))) := by
            have hcongr : ∀ i ∈ Finset.univ.erase i_max,
                (s i : ℝ) * (if i = i_max then Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
                  else Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))) =
                (s i : ℝ) * Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ))) :=
              fun i hi ↦ by rw [ifNeg (Finset.ne_of_mem_erase hi)]
            rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
            have htot : (s i_max : ℝ) + ∑ i ∈ Finset.univ.erase i_max, (s i : ℝ) = (N : ℝ) := by
              rw [Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ (s i : ℝ))
                (Finset.mem_univ i_max), ← hN_cast]
            rw [← hb_eq] at htot
            congr 1; linarith
          rw [ifPos rfl, herase, ← hb_eq]
          set r1 := Real.sqrt (((N : ℝ) - (b : ℝ)) / (b : ℝ))
          set r2 := Real.sqrt ((b : ℝ) / ((N : ℝ) - (b : ℝ)))
          have hr1_sq : r1 ^ 2 = ((N : ℝ) - (b : ℝ)) / (b : ℝ) := Real.sq_sqrt (by positivity)
          have hr2_sq : r2 ^ 2 = (b : ℝ) / ((N : ℝ) - (b : ℝ)) := Real.sq_sqrt (by positivity)
          have hr12 : r1 * r2 = 1 := by
            dsimp [r1, r2]
            rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hbR_pos.ne',
              div_self hNb_pos.ne', Real.sqrt_one]
          have hexp : ((b : ℝ) * r1 + ((N : ℝ) - (b : ℝ)) * r2) ^ 2 =
              (b : ℝ) ^ 2 * r1 ^ 2 + ((N : ℝ) - (b : ℝ)) ^ 2 * r2 ^ 2 +
                2 * (b : ℝ) * ((N : ℝ) - (b : ℝ)) * (r1 * r2) := by ring
          rw [hexp, hr1_sq, hr2_sq, hr12]
          field_simp [hbR_pos.ne', hNb_pos.ne']; ring
        exact (uCp_le_of_rank_one_cover hWG hw_nn hw_cov).trans_eq hsum_w
      linarith
    · rw [ifNeg hdom]
      refine le_antisymm ?_ ?_
      · have hw_cov : ∀ u v : Fin N, u < v → graphWeightMatrix G u v ≤ (1 : ℝ) * 1 := by
          intro u v _
          classical rw [graphWeightMatrix_apply]; split_ifs <;> norm_num
        have hle := uCp_le_of_rank_one_cover hWG (b := fun _ ↦ 1) (fun _ ↦ zero_le_one) hw_cov
        have hsum1 : (∑ _ : Fin N, (1 : ℝ)) ^ 2 / 4 = (N : ℝ) ^ 2 / 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact hle.trans_eq hsum1
      · exact multipartite_uCp_ge_nSq_div_four hs hN2 i_max (fun i ↦ hb_eq ▸ hb_ge_all i)
          (hb_eq ▸ hdom)
  refine ⟨hmaxcut_eq, hcut_le_exp, hexp_le_uCp, huCp_val, fun hcond ↦ ?_⟩
  rcases hcond with hdom | hδ0
  · have hcut_ge : (b : ℝ) * ((N : ℝ) - (b : ℝ)) ≤ graphMaxCut G := by
      let S : Finset (Fin k) := {i_max}
      have hδ_le : δ ≤ |(N : ℝ) - 2 * ∑ i ∈ S, (s i : ℝ)| := by
        rw [hδ_def]; exact Finset.inf'_le _ (Finset.mem_univ S)
      rw [Finset.sum_singleton, ← hb_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at hδ_le
      have hδ_nn : 0 ≤ δ := Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ abs_nonneg _
      have hsq : δ ^ 2 ≤ (2 * (b : ℝ) - (N : ℝ)) ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
      rw [hmaxcut_eq]; nlinarith
    rw [huCp_val, ifPos hdom] at hexp_le_uCp
    linarith
  · rw [hmaxcut_eq, hδ0] at hcut_le_exp ⊢
    by_cases hdom : (N : ℝ) / 2 ≤ (b : ℝ)
    · rw [huCp_val, ifPos hdom] at hexp_le_uCp
      have : (b : ℝ) * ((N : ℝ) - (b : ℝ)) ≤ (N : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((N : ℝ) - 2 * (b : ℝ))]
      linarith
    · rw [huCp_val, ifNeg hdom] at hexp_le_uCp
      linarith

end Papers.arxiv_2610_34273
