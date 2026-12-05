module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Papers.arxiv_2601_04072.Branching
public import Papers.arxiv_2601_04072.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Appendix A: Optimality of the Turán Building Blocks `𝕋_5^3` and `𝕋_6^3`

This module proves the two base-case optimality theorems from Appendix A
(`Constructions/basis/5_2_3.tex` and `Constructions/basis/6_3_3.tex`):
`Θ(5, 2, 3) = θ_2(𝕋_5^3) = 7` and `Θ(6, 3, 3) = θ_3(𝕋_6^3) = 14`.

## Main results

- `numTransversals_two_le_seven_of_card_le_five`: every `2`-threshold monotone 3-CNF on at most
  `5` variables has at most `7` `2`-transversals.
- `turan53_isExtremal` (`basis:triangle53`): `𝕋_5^3` is `2`-extremal and `Θ(5, 2, 3) = 7`.
- `numTransversals_three_le_fourteen_of_card_le_six`: every `3`-threshold monotone 3-CNF on at most
  `6` variables has at most `14` `3`-transversals.
- `turan63_isExtremal` (`basis:necklace63`): `𝕋_6^3` is `3`-extremal and `Θ(6, 3, 3) = 14`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-- Any `2`-threshold monotone 3-CNF on at most `5` variables has at most `7` `2`-transversals
(`Constructions/basis/5_2_3.tex:7-42`). -/
theorem numTransversals_two_le_seven_of_card_le_five [DecidableEq α] {H : MonotoneCNF α}
    (hn : H.vars.card ≤ 5) (hk : H.IsKCNF 3) (ht : H.IsThreshold 2) :
    H.numTransversals 2 ≤ 7 := by
  by_cases h0 : ∅ ∈ H.clauses
  · rw [numTransversals_eq_zero_of_empty_mem h0]; omega
  -- Case 1: H contains a 1-clause `{x}`.
  by_cases h1 : ∃ x : α, {x} ∈ H.clauses
  · obtain ⟨x, hxC⟩ := h1
    have hxV : ({x} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset {x} hxC (mem_singleton_self x))
    have hall : H.transversals 2 =
        (H.transversals 2).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) := by
      ext γ
      simp only [mem_filter, singleton_subset_iff, disjoint_empty_left, and_true, iff_self_and]
      intro hγ
      obtain ⟨y, hyγ, hyx⟩ := (mem_transversals.mp hγ).1.hits hxC
      rwa [mem_singleton.mp hyx] at hyγ
    rw [numTransversals_eq_card_transversals, hall,
      card_transversals_filter_restrict hxV (disjoint_empty_right {x}) (by simp), card_singleton]
    have hle := numTransversals_le_pow_of_isThreshold (restrict_isKCNF hk {x} ∅)
      (by simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV)
    simpa using hle.trans (by decide : 3 ^ 1 ≤ 7)
  -- Case 2: H contains a 2-clause `{x, y}`.
  by_cases h2 : ∃ C ∈ H.clauses, C.card = 2
  · obtain ⟨C, hC, hC2⟩ := h2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hC2
    have hxV : ({x} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset _ hC (mem_insert_self x {y}))
    have hyV : ({y} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset _ hC (mem_insert_of_mem (mem_singleton_self y)))
    have hsplit : H.transversals 2 ⊆
        (H.transversals 2).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) ∪
        (H.transversals 2).filter (fun γ ↦ ({y} : Finset α) ⊆ γ ∧ Disjoint {x} γ) := by
      intro γ hγ
      rw [mem_union, mem_filter, mem_filter]
      by_cases hxγ : x ∈ γ
      · exact Or.inl ⟨hγ, singleton_subset_iff.mpr hxγ, disjoint_empty_left γ⟩
      · obtain ⟨z, hzγ, hzC⟩ := (mem_transversals.mp hγ).1.hits hC
        have hyγ : y ∈ γ := by
          rcases mem_insert.mp hzC with rfl | hzy
          · exact (hxγ hzγ).elim
          · rwa [mem_singleton.mp hzy] at hzγ
        exact Or.inr ⟨hγ, singleton_subset_iff.mpr hyγ, disjoint_singleton_left.mpr hxγ⟩
    have hle1 : ((H.transversals 2).filter
        (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ)).card ≤ 3 := by
      rw [card_transversals_filter_restrict hxV (disjoint_empty_right {x}) (by simp),
        card_singleton]
      have ht' : (H.restrict {x} ∅).IsThreshold 1 := by
        simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV
      simpa using numTransversals_le_pow_of_isThreshold (restrict_isKCNF hk {x} ∅) ht'
    have hle2 : ((H.transversals 2).filter
        (fun γ ↦ ({y} : Finset α) ⊆ γ ∧ Disjoint {x} γ)).card ≤ 3 := by
      rw [card_transversals_filter_restrict hyV (disjoint_singleton.mpr hxy.symm) (by simp),
        card_singleton]
      have ht' : (H.restrict {y} {x}).IsThreshold 1 := by
        simpa using restrict_isThreshold ht (T₁ := {y}) (T₀ := {x}) hyV
      simpa using numTransversals_le_pow_of_isThreshold (restrict_isKCNF hk {y} {x}) ht'
    rw [numTransversals_eq_card_transversals]
    have hu := (card_le_card hsplit).trans (card_union_le _ _)
    omega
  -- Case 3: H is 3-uniform.
  have huni : H.IsUniform 3 := by
    rw [isUniform_iff]
    intro C hC
    have hle3 := hk.card_le hC
    have hne0 : C.card ≠ 0 := fun hc0 ↦ h0 (card_eq_zero.mp hc0 ▸ hC)
    have hne1 : C.card ≠ 1 := fun hc1 ↦ by
      obtain ⟨x, rfl⟩ := card_eq_one.mp hc1; exact h1 ⟨x, hC⟩
    have hne2 : C.card ≠ 2 := fun hc2 ↦ h2 ⟨C, hC, hc2⟩
    omega
  -- If `H.clauses.card ≤ 2`, two 3-clauses on `≤ 5` vertices share a vertex, contradicting `t = 2`.
  have hm3 : 3 ≤ H.clauses.card := by
    by_contra hlt
    push Not at hlt
    have hle2 : H.clauses.card ≤ 2 := by omega
    by_cases hemp : H.clauses = ∅
    · have hTr : H.IsTransversal ∅ := by simp [isTransversal_iff, hemp]
      have := ht.le_card hTr; simp at this
    · obtain ⟨C₁, hC₁⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      by_cases h1c : H.clauses = {C₁}
      · obtain ⟨x, hx⟩ := card_pos.mp (by rw [huni.card_eq hC₁]; omega : 0 < C₁.card)
        have hTr : H.IsTransversal {x} := by
          rw [isTransversal_iff]
          refine ⟨singleton_subset_iff.mpr (H.clauses_subset C₁ hC₁ hx), fun C hC ↦ ?_⟩
          rw [h1c, mem_singleton] at hC; subst hC
          exact ⟨x, mem_singleton_self x, hx⟩
        have := ht.le_card hTr; simp at this
      · obtain ⟨C₂, hC₂, hne⟩ : ∃ C₂ ∈ H.clauses, C₂ ≠ C₁ := by
          by_contra hall; push Not at hall
          apply h1c; ext C; simp only [mem_singleton]
          exact ⟨fun h ↦ hall C h, fun h ↦ h ▸ hC₁⟩
        have h2c : H.clauses = {C₁, C₂} := by
          have hsub : {C₁, C₂} ⊆ H.clauses := by
            intro C hC; rcases mem_insert.mp hC with rfl | h'
            · exact hC₁
            · rwa [mem_singleton.mp h']
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)).symm
        have hinter : (C₁ ∩ C₂).Nonempty := by
          by_contra hdisj
          rw [Finset.not_nonempty_iff_eq_empty] at hdisj
          have hu := card_union_add_card_inter C₁ C₂
          rw [hdisj, card_empty, add_zero, huni.card_eq hC₁, huni.card_eq hC₂] at hu
          have hle :=
            card_le_card (union_subset (H.clauses_subset C₁ hC₁) (H.clauses_subset C₂ hC₂))
          omega
        obtain ⟨x, hx⟩ := hinter
        rw [mem_inter] at hx
        have hTr : H.IsTransversal {x} := by
          rw [isTransversal_iff]
          refine ⟨singleton_subset_iff.mpr (H.clauses_subset C₁ hC₁ hx.1), fun C hC ↦ ?_⟩
          rw [h2c, mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl
          · exact ⟨x, mem_singleton_self x, hx.1⟩
          · exact ⟨x, mem_singleton_self x, hx.2⟩
        have := ht.le_card hTr; simp at this
  by_cases hn4 : H.vars.card ≤ 4
  · have hch := H.numTransversals_le_choose 2
    have h4 : H.vars.card.choose 2 ≤ 6 := by
      have : H.vars.card = 0 ∨ H.vars.card = 1 ∨ H.vars.card = 2 ∨
          H.vars.card = 3 ∨ H.vars.card = 4 := by omega
      rcases this with h | h | h | h | h <;> rw [h] <;> decide
    omega
  · have hn5 : H.vars.card = 5 := by omega
    have hdisj : Disjoint (H.transversals 2) (H.clauses.image fun C ↦ H.vars \ C) := by
      rw [Finset.disjoint_left]
      intro T hT hCimg
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hCimg
      obtain ⟨x, hx1, hx2⟩ := (mem_transversals.mp hT).1.hits hC
      exact (mem_sdiff.mp hx1).2 hx2
    have hsub : H.transversals 2 ∪ H.clauses.image (fun C ↦ H.vars \ C) ⊆
        H.vars.powersetCard 2 := by
      refine union_subset (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      · obtain ⟨hTr, hc⟩ := mem_transversals.mp hT
        exact mem_powersetCard.mpr ⟨hTr.subset_vars, hc⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
        rw [mem_powersetCard]
        refine ⟨sdiff_subset, ?_⟩
        rw [card_sdiff_of_subset (H.clauses_subset C hC), hn5, huni.card_eq hC]
    have hinj : Set.InjOn (fun C ↦ H.vars \ C) H.clauses := by
      intro A hA B hB hAB
      have := congrArg (fun S ↦ H.vars \ S) hAB
      simpa only [Finset.sdiff_sdiff_eq_self (H.clauses_subset A hA),
        Finset.sdiff_sdiff_eq_self (H.clauses_subset B hB)] using this
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powersetCard, hn5,
      ← numTransversals_eq_card_transversals] at hle
    have h10 : Nat.choose 5 2 = 10 := by decide
    omega

/-- **Theorem `basis:triangle53` (`Constructions/basis/5_2_3.tex:3-5`)** & **Fact
(`Constructions/cons0a.tex:112-117`)**: `𝕋_5^3` is a `2`-extremal `3`-system on `5` vertices and
`Θ(5, 2, 3) = θ_2(𝕋_5^3) = 7`. -/
theorem turan53_isExtremal :
    turan53.IsExtremal 2 3 ∧ maxTransversals 5 2 3 = 7 := by
  have hprops := turan53_properties
  have hmax : maxTransversals 5 2 3 = 7 := by
    apply le_antisymm
    · obtain ⟨G, hGv, hGk, hGt, hGnum⟩ := exists_extremal_fin 5 2 3
      rw [← hGnum]
      exact numTransversals_two_le_seven_of_card_le_five (by simp [hGv]) hGk hGt
    · have hle := numTransversals_le_maxTransversals hprops.2.2.1.isKCNF hprops.2.2.2.1
      simpa [hprops.1, hprops.2.2.2.2.2] using hle
  refine ⟨?_, hmax⟩
  rw [isExtremal_iff]
  exact ⟨hprops.2.2.1.isKCNF, hprops.2.2.2.1, by simp [hprops.1, hprops.2.2.2.2.2, hmax]⟩

/-- Any `3`-threshold monotone 3-CNF on at most `6` variables has at most `14` `3`-transversals
(`Constructions/basis/6_3_3.tex:6-92`). -/
theorem numTransversals_three_le_fourteen_of_card_le_six [DecidableEq α] {H : MonotoneCNF α}
    (hn : H.vars.card ≤ 6) (hk : H.IsKCNF 3) (ht : H.IsThreshold 3) :
    H.numTransversals 3 ≤ 14 := by
  by_cases h0 : ∅ ∈ H.clauses
  · rw [numTransversals_eq_zero_of_empty_mem h0]; omega
  -- Case 1: H contains a 1-clause `{x}`.
  by_cases h1 : ∃ x : α, {x} ∈ H.clauses
  · obtain ⟨x, hxC⟩ := h1
    have hxV : ({x} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset {x} hxC (mem_singleton_self x))
    have hall : H.transversals 3 =
        (H.transversals 3).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) := by
      ext γ
      simp only [mem_filter, singleton_subset_iff, disjoint_empty_left, and_true, iff_self_and]
      intro hγ
      obtain ⟨y, hyγ, hyx⟩ := (mem_transversals.mp hγ).1.hits hxC
      rwa [mem_singleton.mp hyx] at hyγ
    rw [numTransversals_eq_card_transversals, hall,
      card_transversals_filter_restrict hxV (disjoint_empty_right {x}) (by simp), card_singleton,
      show 3 - 1 = 2 from rfl]
    have hvc : (H.restrict {x} ∅).vars.card ≤ 5 := by
      rw [restrict_vars, union_empty, card_sdiff_of_subset hxV, card_singleton]
      have : 1 ≤ H.vars.card := card_pos.mpr ⟨x, hxV (mem_singleton_self x)⟩
      omega
    have ht' : (H.restrict {x} ∅).IsThreshold 2 := by
      simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV
    have hle := numTransversals_two_le_seven_of_card_le_five hvc (restrict_isKCNF hk {x} ∅) ht'
    omega
  -- Case 2: H contains a 2-clause `{x, y}`.
  by_cases h2 : ∃ C ∈ H.clauses, C.card = 2
  · obtain ⟨C, hC, hC2⟩ := h2
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hC2
    have hxV : ({x} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset _ hC (mem_insert_self x {y}))
    have hyV : ({y} : Finset α) ⊆ H.vars :=
      singleton_subset_iff.mpr (H.clauses_subset _ hC (mem_insert_of_mem (mem_singleton_self y)))
    have hsplit : H.transversals 3 ⊆
        (H.transversals 3).filter (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) ∪
        (H.transversals 3).filter (fun γ ↦ ({y} : Finset α) ⊆ γ ∧ Disjoint {x} γ) := by
      intro γ hγ
      rw [mem_union, mem_filter, mem_filter]
      by_cases hxγ : x ∈ γ
      · exact Or.inl ⟨hγ, singleton_subset_iff.mpr hxγ, disjoint_empty_left γ⟩
      · obtain ⟨z, hzγ, hzC⟩ := (mem_transversals.mp hγ).1.hits hC
        have hyγ : y ∈ γ := by
          rcases mem_insert.mp hzC with rfl | hzy
          · exact (hxγ hzγ).elim
          · rwa [mem_singleton.mp hzy] at hzγ
        exact Or.inr ⟨hγ, singleton_subset_iff.mpr hyγ, disjoint_singleton_left.mpr hxγ⟩
    have hle1 : ((H.transversals 3).filter
        (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ)).card ≤ 7 := by
      rw [card_transversals_filter_restrict hxV (disjoint_empty_right {x}) (by simp),
        card_singleton]
      have hvc : (H.restrict {x} ∅).vars.card ≤ 5 := by
        rw [restrict_vars, union_empty, card_sdiff_of_subset hxV, card_singleton]
        have : 1 ≤ H.vars.card := card_pos.mpr ⟨x, hxV (mem_singleton_self x)⟩
        omega
      have ht' : (H.restrict {x} ∅).IsThreshold 2 := by
        simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxV
      exact numTransversals_two_le_seven_of_card_le_five hvc (restrict_isKCNF hk {x} ∅) ht'
    have hle2 : ((H.transversals 3).filter
        (fun γ ↦ ({y} : Finset α) ⊆ γ ∧ Disjoint {x} γ)).card ≤ 6 := by
      rw [card_transversals_filter_restrict hyV (disjoint_singleton.mpr hxy.symm) (by simp),
        card_singleton, show 3 - 1 = 2 from rfl]
      have hsub : ({y} : Finset α) ∪ {x} ⊆ H.vars := union_subset hyV hxV
      have hvc : (H.restrict {y} {x}).vars.card ≤ 4 := by
        rw [restrict_vars, card_sdiff_of_subset hsub, card_union_of_disjoint
          (disjoint_singleton.mpr hxy.symm), card_singleton, card_singleton]
        have : 2 ≤ H.vars.card := by
          have := card_le_card hsub
          rw [card_union_of_disjoint (disjoint_singleton.mpr hxy.symm), card_singleton,
            card_singleton] at this
          exact this
        omega
      have hch := (H.restrict {y} {x}).numTransversals_le_choose 2
      have h4 : (H.restrict {y} {x}).vars.card.choose 2 ≤ 6 := by
        have : (H.restrict {y} {x}).vars.card = 0 ∨ (H.restrict {y} {x}).vars.card = 1 ∨
            (H.restrict {y} {x}).vars.card = 2 ∨ (H.restrict {y} {x}).vars.card = 3 ∨
            (H.restrict {y} {x}).vars.card = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] <;> decide
      omega
    rw [numTransversals_eq_card_transversals]
    have hu := (card_le_card hsplit).trans (card_union_le _ _)
    omega
  -- Case 3: H is 3-uniform.
  have huni : H.IsUniform 3 := by
    rw [isUniform_iff]
    intro C hC
    have hle3 := hk.card_le hC
    have hne0 : C.card ≠ 0 := fun hc0 ↦ h0 (card_eq_zero.mp hc0 ▸ hC)
    have hne1 : C.card ≠ 1 := fun hc1 ↦ by
      obtain ⟨x, rfl⟩ := card_eq_one.mp hc1; exact h1 ⟨x, hC⟩
    have hne2 : C.card ≠ 2 := fun hc2 ↦ h2 ⟨C, hC, hc2⟩
    omega
  by_cases hn5 : H.vars.card ≤ 5
  · have hch := H.numTransversals_le_choose 3
    have h5 : H.vars.card.choose 3 ≤ 10 := by
      have : H.vars.card = 0 ∨ H.vars.card = 1 ∨ H.vars.card = 2 ∨
          H.vars.card = 3 ∨ H.vars.card = 4 ∨ H.vars.card = 5 := by omega
      rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
    omega
  · have hn6 : H.vars.card = 6 := by omega
    have hm6 : 6 ≤ H.clauses.card := by
      by_contra hlt
      push Not at hlt
      have hm5 : H.clauses.card ≤ 5 := by omega
      have hsum_deg : ∑ x ∈ H.vars, H.deg x = 3 * H.clauses.card := by
        simp only [deg_eq, card_filter]
        rw [sum_comm]
        calc ∑ C ∈ H.clauses, ∑ x ∈ H.vars, (if x ∈ C then 1 else 0)
            = ∑ C ∈ H.clauses, C.card := by
              refine sum_congr rfl fun C hC ↦ ?_
              rw [← card_filter]
              congr 1
              ext x; simp only [mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.clauses_subset C hC h, h⟩⟩
          _ = ∑ _C ∈ H.clauses, 3 := sum_congr rfl fun C hC ↦ huni.card_eq hC
          _ = 3 * H.clauses.card := by rw [sum_const, smul_eq_mul, mul_comm]
      by_cases hm0 : H.clauses.card = 0
      · have hemp : H.clauses = ∅ := card_eq_zero.mp hm0
        have := ht.le_card (T := ∅) (by simp [isTransversal_iff, hemp])
        simp at this
      have hneV : H.vars.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hxV, hxmax⟩ := exists_max_image H.vars H.deg hneV
      let R := H.clauses.filter (fun C ↦ x ∉ C)
      have hRcard : R.card + H.deg x = H.clauses.card := by
        rw [deg_eq, add_comm]
        exact card_filter_add_card_filter_not (s := H.clauses) (fun C ↦ x ∈ C)
      have hno_hit : ∀ y ∈ H.vars, ∃ C ∈ R, y ∉ C := by
        intro y hyV
        by_contra hall
        push Not at hall
        have hTr : H.IsTransversal {x, y} := by
          rw [isTransversal_iff]
          refine ⟨insert_subset hxV (singleton_subset_iff.mpr hyV), fun C hC ↦ ?_⟩
          by_cases hxC : x ∈ C
          · exact ⟨x, mem_insert_self x {y}, hxC⟩
          · exact ⟨y, mem_insert_of_mem (mem_singleton_self y),
              hall C (mem_filter.mpr ⟨hC, hxC⟩)⟩
        have hle := ht.le_card hTr
        have h2 : ({x, y} : Finset α).card ≤ 2 := card_le_two
        omega
      have hR3 : 3 ≤ R.card := by
        by_contra hRlt
        push Not at hRlt
        by_cases hR0 : R = ∅
        · obtain ⟨C, hC, -⟩ := hno_hit x hxV; simp [hR0] at hC
        · obtain ⟨C₁, hC₁⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
          have hC₁F : C₁ ∈ H.clauses := (mem_filter.mp hC₁).1
          by_cases hR1 : R = {C₁}
          · obtain ⟨y, hy⟩ := card_pos.mp (by rw [huni.card_eq hC₁F]; omega : 0 < C₁.card)
            obtain ⟨C, hC, hyC⟩ := hno_hit y (H.clauses_subset C₁ hC₁F hy)
            rw [hR1, mem_singleton] at hC
            exact hyC (hC ▸ hy)
          · obtain ⟨C₂, hC₂, hne⟩ : ∃ C₂ ∈ R, C₂ ≠ C₁ := by
              by_contra hall; push Not at hall
              apply hR1; ext C; simp only [mem_singleton]
              exact ⟨fun h ↦ hall C h, fun h ↦ h ▸ hC₁⟩
            have hC₂F : C₂ ∈ H.clauses := (mem_filter.mp hC₂).1
            have hR2 : R = {C₁, C₂} := by
              have hsub : {C₁, C₂} ⊆ R := by
                intro C hC; rcases mem_insert.mp hC with rfl | h'
                · exact hC₁
                · rwa [mem_singleton.mp h']
              exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)).symm
            have hsub5 : C₁ ∪ C₂ ⊆ H.vars.erase x := by
              refine union_subset ?_ ?_
              · intro z hz; exact mem_erase.mpr
                  ⟨fun hzx ↦ (mem_filter.mp hC₁).2 (hzx ▸ hz), H.clauses_subset C₁ hC₁F hz⟩
              · intro z hz; exact mem_erase.mpr
                  ⟨fun hzx ↦ (mem_filter.mp hC₂).2 (hzx ▸ hz), H.clauses_subset C₂ hC₂F hz⟩
            have hinter : (C₁ ∩ C₂).Nonempty := by
              by_contra hdisj
              rw [Finset.not_nonempty_iff_eq_empty] at hdisj
              have hu := card_union_add_card_inter C₁ C₂
              rw [hdisj, card_empty, add_zero, huni.card_eq hC₁F, huni.card_eq hC₂F] at hu
              have hle := card_le_card hsub5
              rw [card_erase_of_mem hxV, hn6] at hle
              omega
            obtain ⟨y, hy⟩ := hinter
            rw [mem_inter] at hy
            obtain ⟨C, hC, hyC⟩ := hno_hit y (H.clauses_subset C₁ hC₁F hy.1)
            rw [hR2, mem_insert, mem_singleton] at hC
            rcases hC with rfl | rfl
            · exact hyC hy.1
            · exact hyC hy.2
      have hdeg_le2 : H.deg x ≤ 2 := by omega
      have hsum_le12 : 3 * H.clauses.card ≤ 12 := by
        rw [← hsum_deg]
        calc ∑ y ∈ H.vars, H.deg y ≤ ∑ _y ∈ H.vars, 2 :=
              sum_le_sum fun y hy ↦ (hxmax y hy).trans hdeg_le2
          _ = H.vars.card * 2 := by rw [sum_const, smul_eq_mul]
          _ = 12 := by rw [hn6]
      have hdeg_le1 : H.deg x ≤ 1 := by omega
      have hsum_le6 : 3 * H.clauses.card ≤ 6 := by
        rw [← hsum_deg]
        calc ∑ y ∈ H.vars, H.deg y ≤ ∑ _y ∈ H.vars, 1 :=
              sum_le_sum fun y hy ↦ (hxmax y hy).trans hdeg_le1
          _ = H.vars.card * 1 := by rw [sum_const, smul_eq_mul]
          _ = 6 := by rw [hn6, mul_one]
      omega
    have hdisj : Disjoint (H.transversals 3) (H.clauses.image fun C ↦ H.vars \ C) := by
      rw [Finset.disjoint_left]
      intro T hT hCimg
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hCimg
      obtain ⟨x, hx1, hx2⟩ := (mem_transversals.mp hT).1.hits hC
      exact (mem_sdiff.mp hx1).2 hx2
    have hsub : H.transversals 3 ∪ H.clauses.image (fun C ↦ H.vars \ C) ⊆
        H.vars.powersetCard 3 := by
      refine union_subset (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      · obtain ⟨hTr, hc⟩ := mem_transversals.mp hT
        exact mem_powersetCard.mpr ⟨hTr.subset_vars, hc⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
        rw [mem_powersetCard]
        refine ⟨sdiff_subset, ?_⟩
        rw [card_sdiff_of_subset (H.clauses_subset C hC), hn6, huni.card_eq hC]
    have hinj : Set.InjOn (fun C ↦ H.vars \ C) H.clauses := by
      intro A hA B hB hAB
      have := congrArg (fun S ↦ H.vars \ S) hAB
      simpa only [Finset.sdiff_sdiff_eq_self (H.clauses_subset A hA),
        Finset.sdiff_sdiff_eq_self (H.clauses_subset B hB)] using this
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powersetCard, hn6,
      ← numTransversals_eq_card_transversals] at hle
    have h20 : Nat.choose 6 3 = 20 := by decide
    omega

/-- **Theorem `basis:necklace63` (`Constructions/basis/6_3_3.tex:2-4`)** & **Fact
(`Constructions/cons0a.tex:112-117`)**: `𝕋_6^3` is a `3`-extremal `3`-system on `6` vertices and
`Θ(6, 3, 3) = θ_3(𝕋_6^3) = 14`. -/
theorem turan63_isExtremal :
    turan63.IsExtremal 3 3 ∧ maxTransversals 6 3 3 = 14 := by
  have hprops := turan63_properties
  have hmax : maxTransversals 6 3 3 = 14 := by
    apply le_antisymm
    · obtain ⟨G, hGv, hGk, hGt, hGnum⟩ := exists_extremal_fin 6 3 3
      rw [← hGnum]
      exact numTransversals_three_le_fourteen_of_card_le_six (by simp [hGv]) hGk hGt
    · have hle := numTransversals_le_maxTransversals hprops.2.2.1.isKCNF hprops.2.2.2.1
      simpa [hprops.1, hprops.2.2.2.2.2] using hle
  refine ⟨?_, hmax⟩
  rw [isExtremal_iff]
  exact ⟨hprops.2.2.1.isKCNF, hprops.2.2.2.1, by simp [hprops.1, hprops.2.2.2.2.2, hmax]⟩

end Papers.arxiv_2601_04072
